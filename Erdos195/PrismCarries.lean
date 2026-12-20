import Erdos195.PrismRounding

/-!
# Seven carry types on an arithmetic four

A rounded triple has carry in `{-1,0,1}`. On a four the sum of the two
carries has the same bound, excluding the two same-sign extreme pairs.
-/

namespace Erdos195.Prism.Carry

def first (v : ℤ → ℤ) (w : Frame) := v w.a - 2*v w.b + v w.c

def last (v : ℤ → ℤ) (w : Frame) := v w.b - 2*v w.c + v w.d

def Valid (x y : ℤ) : Prop :=
  -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ x+y ∧ x+y ≤ 1

variable {U T : ℕ}

private theorem short (hu : 0 < U) {z : ℤ}
    (h : -(8*U:ℤ) < 4*U*z ∧ 4*U*z < 8*(U:ℤ)) :
    -1 ≤ z ∧ z ≤ 1 := by
  have hp : (0:ℤ) < 4*U := by omega
  have hl : (4*U:ℤ)*(-2) < 4*U*z := by rw [show (4*U:ℤ)*(-2) = -(8*U:ℤ) by ring]; exact h.1
  have hr : (4*U:ℤ)*z < 4*U*2 := by rw [show (4*U:ℤ)*2 = 8*U by ring]; exact h.2
  have := lt_of_mul_lt_mul_left hl hp.le
  have := lt_of_mul_lt_mul_left hr hp.le
  omega

theorem bounded (hu : 0 < U) (t q : ℕ) (w : Frame) :
    Valid (first (plot U t q) w) (last (plot U t q) w) := by
  let v := plot U t q
  let e (x : ℤ) := slope t q x - 4*U*v x
  have err (x : ℤ) : -(2*U:ℤ) ≤ e x ∧ e x < 2*(U:ℤ) := error hu t q x
  have := err w.a
  have := err w.b
  have := err w.c
  have := err w.d
  have h₁ : 4*(U:ℤ)*first v w = -e w.a + 2*e w.b - e w.c := by
    unfold first e slope
    rw [w.third]; ring
  have h₂ : 4*(U:ℤ)*last v w = -e w.b + 2*e w.c - e w.d := by
    unfold last e slope
    rw [w.third, w.fourth]; ring
  have h₃ : 4*(U:ℤ)*(first v w+last v w) = -e w.a + e w.b + e w.c - e w.d := by
    rw [mul_add, h₁, h₂]; ring
  obtain ⟨hl,hr⟩ := short (z := first v w) hu (by omega)
  obtain ⟨hl',hr'⟩ := short (z := last v w) hu (by omega)
  exact ⟨hl,hr,hl',hr',short hu (by rw [h₃]; omega)⟩

def digit (hu : 0 < U) (t q : ℕ) (w : Frame) : Fin 7 :=
  let v := plot U t q
  ⟨(3*first v w + last v w + 3).toNat, by
    have h : Valid (first v w) (last v w) := bounded hu t q w
    unfold Valid at h
    omega⟩

theorem linear {i j : ℕ} (hu : 0 < U) (w : Frame)
    (h : digit hu T i w = digit hu T j w) :
    w.Linear (fun x => plot U T i x - plot U T j x) := by
  let v := plot U T i
  let u := plot U T j
  have h₁ : Valid (first v w) (last v w) := bounded hu T i w
  have h₂ : Valid (first u w) (last u w) := bounded hu T j w
  unfold Valid at *
  have he : (3*first v w+last v w+3).toNat = (3*first u w+last u w+3).toNat :=
    congrArg Fin.val h
  have hf : first v w = first u w ∧ last v w = last u w := by omega
  unfold first last v u at hf
  simp only [Frame.Linear]
  omega

end Erdos195.Prism.Carry
