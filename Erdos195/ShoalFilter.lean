import Erdos195.RillCover

/-! # Charging arbitrary contaminated cells to a finite list of labels

At height Jk a clean cell costs R^k words. A dirty cell is allowed
to split freely until clean cells are encountered. Descending only
u of the k batches gives a tunable bound, not an all-or-nothing test.
-/

namespace Erdos195.Shoal
open Finset Rill

variable {F : Finset ℤ} {A : ℤ → Prop} {J n R i k : ℕ}

def labels (F : Finset ℤ) (b : ℤ) := (F.filter (fun x => x%2=b)).image (fun x => x/2)

theorem labels_sum (F : Finset ℤ) : (labels F 0).card + (labels F 1).card ≤ F.card := by
  have he := Finset.card_filter_add_card_filter_not (s := F) (fun x => x%2=0)
  rw [show F.filter (fun x => ¬x%2=0)=F.filter (fun x => x%2=1) by
    ext x;rw [mem_filter,mem_filter];exact and_congr_right (fun _ => by omega)] at he
  exact (Nat.add_le_add (Finset.card_image_le (s := F.filter (fun x => x%2=0)))
    (Finset.card_image_le (s := F.filter (fun x => x%2=1)))).trans he.le

/-- Clean means that no exceptional label lies in the same cylinder. -/
def Screen (A : ℤ → Prop) (F : Finset ℤ) (J R n : ℕ) :=
  ∀ i k : ℕ, i+J*k=n → ∀ r : ℤ, 0 ≤ r → r < 2^i →
    (∀ x ∈ F, ¬ (2:ℤ)^i ∣ x-r) →
      Cover (fun y => A (r+2^i*y)) (J*k) (R^k)

theorem Screen.down (h : Screen A F J R (n+1)) {b : ℤ} (hb : Bit b) :
    Screen (Rill.child A b) (labels F b) J R n := by
  intro i k he r hr hr' clean
  have hp : 0 ≤ 2*r+b ∧ 2*r+b < 2^(i+1) := by
    unfold Bit at hb;rw [pow_succ];omega
  have hv : ∀ x ∈ F, ¬ (2:ℤ)^(i+1) ∣ x-(2*r+b) := by
    intro x hx hh
    obtain ⟨s,hs⟩ := hh
    rw [pow_succ',mul_assoc] at hs
    have hu : x%2=b := by unfold Bit at hb;omega
    refine clean (x/2) (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hu⟩,rfl⟩) ?_
    exact ⟨s,by unfold Bit at hb;omega⟩
  have hh := h (i+1) k (by omega) _ hp.1 hp.2 hv
  rw [show (fun y => Rill.child A b (r+2^i*y))=(fun y => A (2*r+b+2^(i+1)*y)) by
    funext y;unfold Rill.child;rw [pow_succ'];ring_nf]
  exact hh

private theorem strip (i : ℕ)
    (ih : ∀ {A : ℤ → Prop} {F : Finset ℤ}, Screen A F J R (J*k) →
      Cover A (J*k) (R^k*(1+2^J*F.card)))
    (h : Screen A F J R (i+J*k)) :
    Cover A (i+J*k) (R^k*(2^i+2^J*F.card)) := by
  induction i generalizing A F with
  | zero => rw [Nat.zero_add] at h ⊢;rw [pow_zero];exact ih h
  | succ i step =>
    rw [Nat.succ_add] at h ⊢
    have hl := step (h.down (b := 0) (.inl rfl))
    have hr := step (h.down (b := 1) (.inr rfl))
    refine (Cover.split (j := 0) (.inl rfl) hl hr).mono ?_
    rw [←Nat.left_distrib]
    apply Nat.mul_le_mul_left
    rw [pow_succ]
    linarith [Nat.mul_le_mul_left (2^J) (labels_sum F)]

theorem Screen.cost (hr : 2 ≤ R) (h : Screen A F J R (J*k)) :
    Cover A (J*k) (R^k*(1+2^J*F.card)) := by
  induction k generalizing A F with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact (Cover.zero _).mono (by omega)
  | succ k ih =>
    by_cases he : F=∅
    · have hh := h 0 (k+1) (by omega) 0 le_rfl (by positivity) (by simp [he])
      simp only [pow_zero,one_mul,zero_add] at hh
      simpa only [he,card_empty,mul_zero,add_zero,mul_one] using hh
    have hc : 1 ≤ F.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
    rw [Nat.mul_succ,Nat.add_comm] at h ⊢
    apply (strip J ih h).mono
    rw [pow_succ,mul_assoc]
    apply Nat.mul_le_mul_left
    have h₁ := Nat.mul_le_mul_left (2^J) hc
    exact le_trans (by linarith : 2^J+2^J*F.card ≤ 2*(1+2^J*F.card))
      (Nat.mul_le_mul_right _ hr)

theorem Screen.loss (hr : 2 ≤ R) (h : Screen A F J R (i+J*k)) :
    Cover A (i+J*k) (R^k*(2^i+2^J*F.card)) :=
  strip i (fun g => Screen.cost hr g) h

end Erdos195.Shoal
