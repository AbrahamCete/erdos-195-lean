import Erdos195.RillMass

/-! # Growing two short rows while losing only a small fraction of lanes -/

namespace Erdos195.Rill
open Outward

structure Rates (Q R S : ℕ) : Prop where
  room : 32 ≤ R
  extra : R^2 ≤ Q
  eq : Q*Q=S*(R*R)

variable {p : Ranking} {Q R S T a L k : ℕ}

theorem Rates.big (h : Rates Q R S) : 1 < Q := by
  nlinarith [h.room,h.extra]

theorem Rates.slack (h : Rates Q R S) (hk : 4 ≤ k) : 32*Q*R^k ≤ Q^k := by
  have hr := h.room
  have he := h.extra
  induction k, hk using Nat.le_induction with
  | base =>
    have h₁ : 32 ≤ Q := by nlinarith
    have h₂ : R^4 ≤ Q^2 := by rw [show 4=2*2 by decide,pow_mul];gcongr
    calc
      _ ≤ Q*Q*Q^2 := by gcongr
      _ = Q^4 := by ring
  | succ k _ ih =>
    rw [pow_succ,pow_succ,←mul_assoc]
    exact Nat.mul_le_mul ih (by nlinarith)

theorem Rates.front (h : Rates Q R S) (hk : 4 ≤ k)
    (hs : ∀ i ≤ k, Step p T (Q^i) (R^i)) (hz : mass p T 0 (Q^4) = 0) :
    16*mass p T 0 (Q^k)+32*Q*R^k ≤ Q^k := by
  have hh : 2*R ≤ Q := by nlinarith [h.room,h.extra]
  induction k, hk using Nat.le_induction with
  | base => rw [hz];simpa using h.slack (le_refl 4)
  | succ k _ ih =>
    have ht := ih (fun i hi => hs i (by omega))
    have hj := (hs k (by omega)).front 0 Q
    rw [pow_succ',pow_succ']
    linarith [Nat.mul_le_mul_left Q ht,
      Nat.mul_le_mul_right (Q*R^k) hh]

theorem Rates.back (h : Rates Q R S) (hk : 4 ≤ k) (hl : Q^k ≤ L)
    (hs : ∀ i ≤ k, Step p T (Q^i) (R^i)) (hz : mass p T (L-Q^4) (Q^4) = Q^4) :
    15*Q^k+32*Q*R^k ≤ 16*mass p T (L-Q^k) (Q^k) := by
  have hh : 2*R ≤ Q := by nlinarith [h.room,h.extra]
  have hq := h.big
  induction k, hk using Nat.le_induction with
  | base => rw [hz];linarith [h.slack (le_refl 4)]
  | succ k _ ih =>
    have ht := ih ((Nat.pow_le_pow_right (by omega) (by omega : k ≤ k+1)).trans hl)
      (fun i hi => hs i (by omega))
    rw [pow_succ'] at hl
    have hj := (hs k (by omega)).back (L-Q*Q^k) Q
    rw [Nat.sub_add_cancel hl] at hj
    rw [pow_succ',pow_succ']
    linarith [Nat.mul_le_mul_left Q ht,Nat.mul_le_mul_right (Q*R^k) hh]


private theorem fit {n : ℕ} (h : Rates Q R S) (hl : Q^4 ≤ L)
    (hu : L ≤ S^n) (hn : 4 ≤ n) :
    ∃ k, 4 ≤ k ∧ k ≤ n ∧ Q^k ≤ L ∧ 32*(L/Q^k)*R^k ≤ Q^k := by
  have hq := h.big
  by_cases hv : Q^n ≤ L
  · refine ⟨n,hn,le_rfl,hv,?_⟩
    have hr : 32 ≤ R^n :=
      h.room.trans (by
        have := h.room
        simpa using Nat.pow_le_pow_right (n := R) (by omega) (by omega : 1 ≤ n))
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < Q) n)
    calc
      _ = Q^n*(L/Q^n)*(32*R^n) := by ring
      _ ≤ S^n*(R^n*R^n) := Nat.mul_le_mul ((Nat.mul_div_le _ _).trans hu) (by gcongr)
      _ = Q^n*Q^n := by rw [← mul_pow,← mul_pow,← h.eq,mul_pow]
  have hk : ∃ k, L < Q^k := ⟨n,by omega⟩
  let k := Nat.find hk
  have hx : L < Q^k := Nat.find_spec hk
  have ht : 4 < k := by
    by_contra! h
    exact hx.not_ge ((Nat.pow_le_pow_right (by omega) h).trans hl)
  have he : k ≤ n := Nat.find_min' hk (by omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hj' : j < Nat.find hk := show j < k by omega
  rw [hj,pow_succ'] at hx
  have hh : L/Q^j < Q := (Nat.div_lt_iff_lt_mul (by positivity : 0 < Q^j)).mpr hx
  exact ⟨j,by omega,by omega,not_lt.mp (Nat.find_min hk hj'),
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hh.le)).trans (h.slack (by omega))⟩

/-- An empty initial block cannot become a full terminal block in
this distance. Only the listed powers of Q are tested. -/
theorem Rates.transport {n : ℕ} (h : Rates Q R S) (hl : Q^4 ≤ L)
    (hu : L ≤ S^n) (hn : 4 ≤ n) (hs : ∀ i ≤ n, Step p T (Q^i) (R^i))
    (hf : mass p T 0 (Q^4) = 0) (hb : mass p T (L-Q^4) (Q^4) = Q^4) : False := by
  obtain ⟨k,hk,hkn,hm,hd⟩ := fit h hl hu hn
  have hh (i : ℕ) (hi : i ≤ k) := hs i (hi.trans hkn)
  have h₁ := h.front hk hh hf
  have h₂ := h.back hk hm hh hb
  have hq := h.big
  have hp : 0 < Q^k := by positivity
  let u := (L-Q^k)/Q^k
  have hv : u ≤ L/Q^k := Nat.div_le_div_right (by omega)
  have hl' : 32*u*R^k ≤ Q^k :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hv)).trans hd
  have he : u*Q^k ≤ L-Q^k := Nat.div_mul_le_self _ _
  have ht : L-Q^k ≤ u*Q^k+Q^k := by
    have := (Nat.div_lt_iff_lt_mul hp).mp (show (L-Q^k)/Q^k < u+1 by unfold u;omega)
    rw [add_mul,one_mul] at this;omega
  have h₃ := enclose p T he ht
  have h₄ := (hh k le_rfl).pass 0 u
  rw [zero_add] at h₄
  have h₅ := hh k le_rfl (u*Q^k)
  rw [mul_assoc 32] at hl'
  rw [mul_assoc 32] at h₁ h₂
  have := Nat.le_mul_of_pos_left (R^k) (show 0<Q by omega)
  omega

end Erdos195.Rill
