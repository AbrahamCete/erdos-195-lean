import Erdos195.BranchPay

/-!
# States and returns

A state belongs to one grid. A return supplies two full nets in
a descendant, with the first bit fixed but the other bits arbitrary.
The time cut is the same in all these definitions.
-/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {A L H T j i x a : ℤ} {k d n t : ℕ} {v : Grid M k}

def Band (v : Grid M k) (n : ℕ) (L T : ℤ) : Pile :=
  fun x => v.q x < n ∧ L ≤ v.u x ∧ v.u x ≤ T

def Stock (v : Grid M k) (n : ℕ) (L H : ℤ) (d : ℕ) : Prop :=
  ∃ T : ℤ, 1 ≤ L ∧ L ≤ T ∧ 128*T+L ≤ H ∧ Floor v n T ∧
    Cover (Band v n L T) d ∧ Cover (High v n H) d

def Return (v : Grid M k) (n : ℕ) (j L H : ℤ) (t d : ℕ) : Prop :=
  ∃ r T : ℤ, r%2=j ∧ L ≤ T ∧ 128*T+L ≤ H ∧
    Cover (slice (Band v n L T) t r) d ∧ Cover (slice (High v n H) t r) d

theorem Band.down : Band (v.down j) n L T x ↔ Band v n L T (2*x+j) := by
  simp only [Band,down_u,down_q]

theorem Stock.down (s : Stock v n L H (d+1)) (j : ℤ) :
    Stock (v.down j) n L H d := by
  obtain ⟨T,hl,ht,hg,hf,hs,hh⟩ := s
  refine ⟨T,hl,ht,hg,hf.down j,?_,high_down hh j⟩
  have hc := (hs.weaken (show 1+d ≤ d+1 by omega)).slice j
  exact hc.mono fun x hx => Band.down.mpr (by simpa only [slice,pow_one,add_comm] using hx)

theorem Stock.trim {e : ℕ} (s : Stock v n L H d) (he : e ≤ d) : Stock v n L H e := by
  obtain ⟨T,hl,ht,hg,hf,hs,hh⟩ := s
  exact ⟨T,hl,ht,hg,hf,hs.weaken he,hh.weaken he⟩

theorem Stock.pos (h : Stock v n L H d) : 1 ≤ H := by
  obtain ⟨_,_,_,_,_⟩ := h;omega

theorem Stock.spend (h : Stock v n L H d) {m : ℕ} (hp : 128*fee M m ≤ H) :
    ∃ T, 1 ≤ T ∧ 128*T ≤ H ∧ fee M m ≤ T ∧ Bank v n T d ∧ Cover (High v n H) d := by
  obtain ⟨T,hl,ht,hg,hf,hs,hh⟩ := h
  have hb : Bank v n T d :=
    ⟨hf,hs.mono fun _ hx => ⟨hx.1,hl.trans hx.2.1,hx.2.2⟩⟩
  exact ⟨max T (fee M m),by omega,by omega,by omega,hb.more (le_max_left _ _),hh⟩

theorem returned (hj : 0 ≤ j ∧ j < 2) (ht : L ≤ T) (he : 128*T+L ≤ H)
    (hs : Cover (Band (v.down j) n L T) d) (hh : Cover (High (v.down j) n H) d) :
    Return v n j L H 1 d :=
  ⟨j,T,by omega,ht,he,
   hs.mono fun _ hx => by simpa only [slice,pow_one,add_comm] using Band.down.mp hx,
   hh.mono fun _ hx => by simpa only [slice,pow_one,add_comm] using High.down.mp hx⟩

theorem Stock.send (s : Stock (v.down j) n L H d) (hj : 0 ≤ j ∧ j < 2) :
    Return v n j L H 1 d := by
  obtain ⟨T,_,ht,hg,_,hs,hh⟩ := s
  exact returned hj ht hg hs hh

/-- Prepending a fast digit. Only the outer digit remains specified. -/
theorem Return.up (s : Return (v.down j) n i L H t d) (hj : 0 ≤ j ∧ j < 2)
    (hA : A ≤ L) : Return v n j A H (t+1) d := by
  obtain ⟨r,T,_,ht,hg,hs,hh⟩ := s
  have h (z : ℤ) : 2*r+j+2^(t+1)*z=2*(r+2^t*z)+j := by rw [pow_succ];ring
  refine ⟨2*r+j,T,by omega,by omega,by omega,?_,?_⟩
  · apply hs.mono
    intro z hz
    unfold slice at hz ⊢
    rw [h]
    have := Band.down.mp hz
    exact ⟨this.1,hA.trans this.2.1,this.2.2⟩
  · apply hh.mono
    intro z hz
    unfold slice at hz ⊢
    rw [h]
    exact High.down.mp hz

end Erdos195.Branch.Grid
