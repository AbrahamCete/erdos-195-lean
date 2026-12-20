import Erdos195.RunRate

/-! # Runs in arbitrary finite subsets of the integer line -/

open Finset

namespace Erdos195.Runs

/-- One point per run in the oriented lattice of step d. -/
def rim (S : Finset ℤ) (d : ℤ) : Finset ℤ := S.filter fun x => x+d ∉ S

def past (p : Ranking) (S : Finset ℤ) (w : ℤ) : Finset ℤ :=
  S.filter fun x => p x ≤ p w

variable {S U : Finset ℤ} {x y d a b : ℤ} {p : Ranking}

theorem mem_rim : x ∈ rim S d ↔ x ∈ S ∧ x+d ∉ S := mem_filter
theorem mem_past : x ∈ past p S y ↔ x ∈ S ∧ p x ≤ p y := mem_filter

theorem rim_neg (S : Finset ℤ) (d : ℤ) : #(rim S (-d)) = #(rim S d) := by
  have he : #(S.filter fun x => x+d ∈ S) = #(S.filter fun x => x+ -d ∈ S) := by
    refine card_bij (fun x _ => x+d) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter] at *
      exact ⟨hx.2,by simpa using hx.1⟩
    · intro x _ y _ heq
      omega
    · intro x hx
      simp only [mem_filter] at hx
      exact ⟨x+ -d,mem_filter.mpr ⟨hx.2,by simpa using hx.1⟩,by omega⟩
  have h := card_filter_add_card_filter_not (s := S) (fun x => x+d ∈ S)
  have h' := card_filter_add_card_filter_not (s := S) (fun x => x+ -d ∈ S)
  unfold rim
  omega

/-- The first hole on a ray is at distance at most `#S` in lattice units. -/
private theorem escape (hd : d ≠ 0) (S : Finset ℤ) (x : ℤ) :
    ∃ n : ℕ, n ≤ #S ∧ x+d*n ∉ S ∧ ∀ i : ℕ, i < n → x+d*i ∈ S := by
  have he : ∃ n : ℕ, n ≤ #S ∧ x+d*n ∉ S := by
    by_contra! h
    have hh : #(range (#S+1)) ≤ #S := by
      apply card_le_card_of_injOn (fun i : ℕ => x+d*i)
      · exact fun _ hi => h _ (Nat.le_of_lt_succ (mem_range.mp hi))
      · intro i _ j _ he
        exact Int.natCast_inj.mp (mul_left_cancel₀ hd (add_left_cancel he))
    simp at hh
  obtain ⟨n,hn,hn'⟩ := he
  have h0 : ∃ i : ℕ, x+d*i ∉ S := ⟨n,hn'⟩
  exact ⟨Nat.find h0,le_trans (Nat.find_min' h0 hn') hn,Nat.find_spec h0,
    fun _ hi => of_not_not (Nat.find_min h0 hi)⟩

theorem reaches (hd : d ≠ 0) (hx : x ∈ S) :
    ∃ e ∈ rim S d, ∃ t : ℕ, t < #S ∧ x = e-d*t ∧
      ∀ z : ℤ, -(t:ℤ) ≤ z → z ≤ 0 → e+d*z ∈ S := by
  obtain ⟨n,hn,hN,h⟩ := escape hd S x
  cases n with
  | zero => simp [hx] at hN
  | succ t =>
    refine ⟨x+d*t, mem_rim.mpr ⟨h t (by omega),?_⟩, t, by omega, by ring, ?_⟩
    · rw [show x+d*(t:ℤ)+d = x+d*((t+1:ℕ):ℤ) by push_cast;ring]
      exact hN
    · intro z hz hz'
      have := h (z+t).toNat (by omega)
      rw [Int.toNat_of_nonneg (by omega)] at this
      rw [show x+d*(t:ℤ)+d*z = x+d*(z+t) by ring]
      exact this

/-- The two types of boundary step, expressed using their start points. -/
def border (S : Finset ℤ) (d : ℤ) :=
  rim S d ∪ (rim S (-d)).image (fun x => x-d)

theorem border_le (S : Finset ℤ) (d : ℤ) : #(border S d) ≤ 2*#(rim S d) := by
  have h := card_union_le (rim S d) ((rim S (-d)).image fun x => x-d)
  have hh : #((rim S (-d)).image fun x => x-d) ≤ #(rim S d) :=
    card_image_le.trans (rim_neg S d).le
  unfold border
  omega

theorem border_of_flip (h : ¬ (x ∈ S ↔ x+d ∈ S)) : x ∈ border S d := by
  by_cases hx : x ∈ S
  · exact mem_union_left _ (mem_rim.mpr ⟨hx,fun hh => h (iff_of_true hx hh)⟩)
  · have hy : x+d ∈ S := by tauto
    exact mem_union_right _ (mem_image.mpr
      ⟨x+d,mem_rim.mpr ⟨hy,by simpa using hx⟩,by omega⟩)

theorem flip (S : Finset ℤ) (e d : ℤ) (hab : a < b)
    (h : ¬ (e+d*a ∈ S ↔ e+d*b ∈ S)) :
    ∃ z : ℤ, a ≤ z ∧ z < b ∧ e+d*z ∈ border S d := by
  by_contra! hh
  apply h
  have chain (i : ℕ) (hi : a+i ≤ b) : e+d*a ∈ S ↔ e+d*(a+i) ∈ S := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply (ih (by omega)).trans
      rw [show e+d*(a+((i+1:ℕ):ℤ)) = e+d*(a+i)+d by push_cast;ring]
      by_contra h'
      exact hh _ (by omega) (by omega) (border_of_flip h')
  simpa only [show a+((b-a).toNat:ℤ) = b by omega] using chain (b-a).toNat (by omega)

end Erdos195.Runs
