import Erdos195.RayMerge

/-!
# Localizing crossing rectangles

Two finite windows of independent clocks need not allow a global
four-free merge. For a finite obstruction, impose only demands whose
four sites fit in the two windows. A harmless comparison far beyond
them completes their order to an honest injective ranking.
-/

namespace Erdos195.Ripple
open RayMerge Finset
noncomputable section

/-- All four sites, not just the switch, must fit in the box. -/
def Local (A B : Ray) (X Y x y : ℕ) : Prop :=
  let d := x+y+1
  x ≤ X ∧ y ≤ Y ∧
  ((x+2*d ≤ X ∧ A x < A (x+d) ∧ A (x+d) < A (x+2*d)) ∨
   (x+d ≤ X ∧ y+d ≤ Y ∧ A x < A (x+d) ∧ B (y+d) < B y) ∨
   (y+2*d ≤ Y ∧ B (y+2*d) < B (y+d) ∧ B (y+d) < B y))

def Knot (A B : Ray) (X Y : ℕ) : Prop :=
  ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧
    Local A B X Y x' y ∧ Local B A Y X y' x

theorem Local.ahead {A B : Ray} {X Y x y : ℕ} (h : Local A B X Y x y) :
    Ahead A B x y := by
  rcases h.2.2 with a|b|c
  · exact .inl a.2
  · exact .inr (.inl b.2.2)
  · exact .inr (.inr c.2)

theorem Knot.literal {A B : Ray} {X Y : ℕ} (h : Knot A B X Y) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  obtain ⟨x,u,y,v,hx,hy,f,g⟩ := h
  exact ⟨x,u,y,v,hx,hy,f.ahead,g.ahead⟩

/-- An abstract staircase on the raw natural ranks. -/
structure Stair (R : ℕ → ℕ → Prop) : Prop where
  mono : ∀ {i j a b}, R i j → a ≤ i → j ≤ b → R a b
  row : ∀ i, ∃ j, R i j
  col : ∀ j, ∃ i, ¬ R i j

namespace Stair

variable {R : ℕ → ℕ → Prop} (h : Stair R)

include h in
theorem flip : Stair (dual R) where
  mono := fun n a b t => n (h.mono t b a)
  row := h.col
  col := fun i => by obtain ⟨j,t⟩ := h.row i; exact ⟨j,fun e => e t⟩

open Classical in
def level (i : ℕ) := Nat.find (h.row i)

theorem le (i j : ℕ) : h.level i ≤ j ↔ R i j := by
  classical
  exact ⟨h.mono (Nat.find_spec (h.row i)) le_rfl,fun t => Nat.find_min' (h.row i) t⟩

def clock (i : ℕ) : ℕ := i+h.level i

theorem strict : StrictMono h.clock := by
  intro i j ij
  have t := (h.le i (h.level j)).mpr (h.mono ((h.le j _).mp le_rfl) ij.le le_rfl)
  unfold clock
  omega

theorem aligns {i j : ℕ} (a : R i j) : h.clock i < h.flip.clock j := by
  have b : h.level i ≤ j := (h.le _ _).mpr a
  have c : ¬ h.flip.level j ≤ i := fun e => (h.flip.le j i).mp e a
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_of_not_ge c) b |>.trans_eq (Nat.add_comm _ _)

theorem opposes {i j : ℕ} (a : ¬ R i j) : h.flip.clock j < h.clock i := by
  have b : h.flip.level j ≤ i := (h.flip.le _ _).mpr a
  have c : ¬ h.level i ≤ j := mt (h.le i j).mp a
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_of_not_ge c) b |>.trans_eq (Nat.add_comm _ _)

end Stair

variable (A B : Ray) (X Y : ℕ)

def cover (A : Ray) (X : ℕ) := (range (X+1)).sup A + 1

theorem below {i : ℕ} (hi : i ≤ X) : A i < cover A X :=
  Nat.lt_succ_of_le (le_sup (f := A) (mem_range.mpr (by omega)))

def stairs (u v : ℕ) : Prop :=
  u + cover B Y ≤ v ∨ ∃ x y, u ≤ A x ∧ B y ≤ v ∧ Local A B X Y x y

theorem steps : Stair (stairs A B X Y) where
  mono := by
    rintro i j a b (p|⟨x,y,u,v,l⟩) ai jb
    · exact .inl (by omega)
    · exact .inr ⟨x,y,ai.trans u,v.trans jb,l⟩
  row := fun i => ⟨_,.inl le_rfl⟩
  col := by
    intro j
    refine ⟨j+cover A X+1,?_⟩
    rintro (p|⟨x,y,u,_,l⟩)
    · omega
    · have := below A X l.1; omega

variable {A B X Y}

/-- Merge all local demands while preserving both full ray orders. -/
theorem merge_local (ha : Function.Injective A) (hb : Function.Injective B)
    (nk : ¬ Knot A B X Y) : ∃ p : Ranking, Function.Injective p ∧ Tracks A B p ∧
      (∀ x y, Local A B X Y x y → right p x < left p y) ∧
      (∀ y x, Local B A Y X y x → left p y < right p x) := by
  let h := steps A B X Y
  let U := fun i => 2 * h.clock (A i)
  let V := fun j => 2 * h.flip.clock (B j) + 1
  have u : Same A U := by
    intro i j
    have t := h.strict.lt_iff_lt (a := A i) (b := A j)
    unfold U
    omega
  have v : Same B V := by
    intro i j
    have t := h.flip.strict.lt_iff_lt (a := B i) (b := B j)
    unfold V
    omega
  refine ⟨RayMerge.sum U V,sum_inj (u.inj ha) (v.inj hb)
    (by intro i j; unfold U V; omega),?_⟩
  simp only [Tracks,sum_right,sum_left]
  refine ⟨⟨u,v⟩,?_,?_⟩
  · intro x y g
    have q := h.aligns (i := A x) (j := B y) (.inr ⟨x,y,le_rfl,le_rfl,g⟩)
    unfold U V
    omega
  · intro y x g
    have n : ¬ stairs A B X Y (A x) (B y) := by
      rintro (l|⟨i,j,t,w,f⟩)
      · have := below B Y g.1; omega
      exact nk ⟨x,i,j,y,t,w,f,g⟩
    have q : h.flip.clock (B y) < h.clock (A x) := h.opposes n
    unfold U V
    omega

end
end Erdos195.Ripple
