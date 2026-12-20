import Erdos195.LoadedSignal

/-!
# Small meshes in the interior of a loaded interval
-/

namespace Erdos195.Direction

open Corner

def buffer : ℤ := 10000000*width

theorem buffer_large : 1000000000 ≤ buffer := by unfold buffer; have := wide; omega

def Inside (L H x : ℤ) := L+buffer ≤ x ∧ x+buffer ≤ H

/-- Only meshes through 1024 are needed below. This structure is
stable under simultaneous reversal of space and time, although
`Loaded` itself singles out the left endpoint. -/
structure Deck (R : RelationZ) (L H : ℤ) : Prop extends Window R L H where
  phase : ∀ x q : ℤ, 0 < q → q ≤ 1024 → ∃ j : ℤ, 0 ≤ j ∧ j < 2 ∧
    ∀ i : ℤ, Inside L H (x+q*i) → Inside L H (x+q*i+q) →
      (R (x+q*i) (x+q*i+q) ↔ i%2 = j)

/-- x names the fast class at mesh q. The representative itself need
not lie in the interior or even in the interval. -/
def Hot (R : RelationZ) (L H x q : ℤ) :=
  ∀ a : ℤ, Inside L H a → Inside L H (a+q) → 2*q ∣ a-x → R a (a+q)

variable {R : RelationZ} {L H x y q j : ℤ}

private theorem floor_bounds (a : ℤ) (hq : 0 < q) :
    q*(a/q) ≤ a ∧ a < q*(a/q)+q := by
  have h := (Int.ediv_lt_iff_lt_mul hq).mp (show a/q < a/q+1 by omega)
  rw [add_mul,one_mul,mul_comm (a/q)] at h
  exact ⟨by rw [mul_comm]; exact Int.ediv_mul_le _ hq.ne',h⟩

theorem Loaded.deck (w : Loaded R L H) (hw : L+2*buffer ≤ H) : Deck R L H := by
  refine ⟨w.toWindow,?_⟩
  intro x q hq hq'
  let A := -((x-L)/q)
  let B := (H-x)/q
  have ha : L ≤ x+q*A ∧ x+q*A < L+q := by
    have := floor_bounds (x-L) hq
    unfold A; rw [mul_neg]; omega
  have hb : x+q*B ≤ H ∧ H < x+q*B+q := by
    have := floor_bounds (H-x) hq
    unfold B; omega
  have u := w.affine x hq ha.1 hb.1 (by rw [mul_sub,mul_one]; omega)
  have hc : 100*(q*width)+3*q ≤ buffer := by unfold buffer width Tunnel.pad; omega
  have := buffer_large
  have ge : A+100*width ≤ B := by
    apply le_of_mul_le_mul_left _ hq
    rw [mul_add,show q*(100*width) = 100*(q*width) by ring]
    omega
  obtain ⟨j,hj,hj',hs⟩ := u.signal ge
  refine ⟨j,hj,hj',?_⟩
  rintro i ⟨hi,hi'⟩ _
  have hx : A+width ≤ i := by
    apply le_of_mul_le_mul_left _ hq
    have := mul_pos hq (by have := wide; omega : 0 < width)
    rw [mul_add]; omega
  have hy : i+2+width ≤ B := by
    apply le_of_mul_le_mul_left _ hq
    have := mul_pos hq (by have := wide; omega : 0 < width)
    rw [mul_add,mul_add]; omega
  simpa only [mul_add,mul_one,← add_assoc] using hs i hx hy

theorem Deck.dual (w : Deck R L H) : Deck (fun a b => R (-b) (-a)) (-H) (-L) := by
  refine ⟨w.toWindow.dual,?_⟩
  intro x q hq hb
  obtain ⟨j,hj,hj',hs⟩ := w.phase (-x) q hq hb
  refine ⟨1-j,by omega,by omega,?_⟩
  intro i hi hu
  have he : -x+q*(-i-1) = -(x+q*i+q) := by ring
  have hf : -x+q*(-i-1)+q = -(x+q*i) := by ring
  have h := hs (-i-1) (by rw [he]; unfold Inside at *; omega)
    (by rw [hf]; unfold Inside at *; omega)
  rw [hf,he] at h
  exact h.trans (by omega)

theorem Hot.move (h : Hot R L H x q) (e : 2*q ∣ y-x) : Hot R L H y q := by
  intro a ha hu he
  apply h _ ha hu
  rw [show a-x = (a-y)+(y-x) by ring]
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := e
  exact ⟨i+j,by rw [mul_add,hi,hj]⟩

theorem Hot.dual (h : Hot R L H x q) :
    Hot (fun a b => R (-b) (-a)) (-H) (-L) (-x-q) q := by
  intro a ha hu he
  have hr := h (-(a+q)) (by unfold Inside at *; omega) (by unfold Inside at *; omega)
    (by
      obtain ⟨i,hi⟩ := he
      exact ⟨-i,by rw [mul_neg,← hi]; ring⟩)
  rwa [show -(a+q)+q = -a by ring] at hr

private theorem hot (x : ℤ) (hj : 0 ≤ j) (hj' : j < 2)
    (hs : ∀ i : ℤ, Inside L H (x+q*i) → Inside L H (x+q*i+q) →
      (R (x+q*i) (x+q*i+q) ↔ i%2 = j)) : Hot R L H (x+q*j) q := by
  rintro a ha hu ⟨k,hk⟩
  have he : a = x+q*(2*k+j) := by
    rw [show x+q*(2*k+j) = x+q*j+2*q*k by ring]; omega
  rw [he] at ha hu ⊢
  exact (hs _ ha hu).mpr (by omega)

theorem Deck.pick (w : Deck R L H) (x : ℤ) (hq : 0 < q) (hb : q ≤ 1024) :
    Hot R L H x q ∨ Hot R L H (x+q) q := by
  obtain ⟨j,hj,hj',hs⟩ := w.phase x q hq hb
  have he := hot x hj hj' hs
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact .inl (by simpa using he)
  · exact .inr (by simpa using he)

theorem Deck.spread (w : Deck R L H) (hq : 0 < q) (hb : q ≤ 1024)
    (hx : Inside L H x) (hu : Inside L H (x+q)) (hs : R x (x+q)) : Hot R L H x q := by
  obtain ⟨j,hj,hj',hp⟩ := w.phase x q hq hb
  have he := (hp 0 (by simpa) (by simpa)).mp (by simpa)
  rw [← he] at hp
  simpa using hot x (j := 0%2) (by decide) (by decide) hp

end Erdos195.Direction
