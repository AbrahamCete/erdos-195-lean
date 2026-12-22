import Erdos195.GaleGap

/-! # All adjacent color changes put the visited endpoint on one parity -/

namespace Erdos195.Gale
open Finset

def stripe (p : Ranking) (T : ℕ) (x : ℤ) := (x+paint p T x)%2

def Tag (p : Ranking) (T : ℕ) (x : ℤ) := paint p T x ≠ paint p T (x+1)

variable {p : Ranking} {T : ℕ} {l r a b x y : ℤ}

theorem stripe_eq (h : x%2 ≠ y%2) :
    stripe p T x = stripe p T y ↔ paint p T x ≠ paint p T y := by
  have := paint.bit p T x
  have := paint.bit p T y
  unfold stripe
  omega

theorem Tag.stripe (h : Tag p T x) :
    Gale.stripe p T x = Gale.stripe p T (x+1) :=
  (stripe_eq (by omega)).mpr h

private theorem quiet (e : ∀ i : ℤ, a ≤ i → i < b → ¬Tag p T i)
    (j : ℤ) (lo : a ≤ j) (hi : j ≤ b) : paint p T a = paint p T j := by
  induction j,lo using Int.leInduction with
  | base => rfl
  | succ i h ih =>
    exact (ih (by omega)).trans (not_not.mp (e i h (by omega)))

private theorem previous (w : Field p T l r)
    (ha : l ≤ a) (hb : b+1 ≤ r) (lt : a < b)
    (f : Tag p T a) (g : Tag p T b)
    (none : ∀ i : ℤ, a < i → i < b → ¬Tag p T i) :
    stripe p T a = stripe p T b := by
  have eq (i : ℤ) (hi : a < i) (hu : i ≤ b) :=
    quiet (a := a+1) (b := b) none i hi hu
  have fa := paint.bit p T a
  have fb := paint.bit p T (b+1)
  have fc := paint.bit p T (a+1)
  have fe := eq b lt le_rfl
  unfold Tag at f g
  have h : Gap p T a (b+1) :=
    ⟨by omega,by omega,fun i hi hu => (eq i hi (by omega)) ▸ f⟩
  have hh := dy_even (w.dyadic (by unfold Inside;omega) (by unfold Inside;omega) h) (by omega)
  unfold stripe
  omega

theorem Field.phase (w : Field p T l r)
    (ha : l ≤ a) (hb : b+1 ≤ r) (ab : a ≤ b) (f : Tag p T a) (g : Tag p T b) :
    stripe p T a = stripe p T b := by
  classical
  suffices hh : ∀ i, a ≤ i → i ≤ b → Tag p T i → stripe p T a = stripe p T i from
    hh b ab le_rfl g
  clear g
  induction b,ab using Int.leInduction with
  | base => exact fun i hi hu _ => by rw [show i=a by omega]
  | succ b ab ih =>
    intro i hi hu g
    by_cases h : i ≤ b
    · exact ih (by omega) i hi h g
    have eq : i = b+1 := by omega
    subst i
    let S := (Icc a b).filter (Tag p T)
    have ne : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,ab⟩,f⟩⟩
    let j := S.max' ne
    obtain ⟨hj,hj'⟩ := mem_filter.mp (max'_mem S ne)
    obtain ⟨aj,jb⟩ := mem_Icc.mp hj
    have e : stripe p T a = stripe p T j := by
      exact ih (by omega) _ aj jb hj'
    exact e.trans (previous w (by omega) hb (by omega) hj' g (fun i hi hu tag =>
      (not_lt_of_ge (le_max' S i (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,tag⟩))) hi))

end Erdos195.Gale
