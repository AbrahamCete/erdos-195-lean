import Erdos195.WharfOrder

/-! # Price for keeping both long arms wholly new -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {s t X Y U V H : Finset ℕ} {k r i x y : ℕ}

def stride (x y : ℕ) := x+y+1

def site (x y i : ℕ) := x+(i+1)*stride x y

theorem stride_swap : stride x y = stride y x := by unfold stride;omega

theorem inject (x i : ℕ) : Function.Injective (fun y => site x y i) := by
  intro y z h
  have := Nat.eq_of_mul_eq_mul_left (show 0 < i+1 by omega) (Nat.add_left_cancel h)
  unfold stride at this
  omega

theorem inject' (x i : ℕ) : Function.Injective (fun y => site y x i) := by
  intro y z h
  simp only [site,stride,mul_add] at h
  have t : (i+2)*y = (i+2)*z := by
    nlinarith only [h]
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < i+2) t

theorem small (Y Z : Finset ℕ) (f : ℕ → ℕ) (i : Function.Injective f) :
    #{y ∈ Y | f y ∈ Z} ≤ #Z :=
  card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) i.injOn

def tax (r k : ℕ) (U V H : Finset ℕ) := k + #H + r*(2*k+#U+#V)

def Fresh (s t U V H : Finset ℕ) (r x y : ℕ) :=
  y < x ∧ stride x y ∉ H ∧ ∀ i : ℕ, i < r →
    site x y i ∉ s ∪ U ∧ site y x i ∉ t ∪ V

def snare (W X Y U V : Finset ℕ) (x i : ℕ) :=
  {y ∈ W | site x y i ∈ X ∪ U} ∪ {y ∈ W | site y x i ∈ Y ∪ V}

theorem snare_size {W : Finset ℕ} (a : #X = k) (b : #Y = k) :
    #(snare W X Y U V x i) ≤ 2*k+#U+#V := by
  have h := small W (X ∪ U) _ (inject x i)
  have g := small W (Y ∪ V) _ (inject' x i)
  have u := card_union_le X U
  have v := card_union_le Y V
  unfold snare
  exact le_trans (card_union_le ..) (by omega)

def burn (W X Y U V H : Finset ℕ) (r x : ℕ) :=
  Y ∪ {y ∈ W | stride x y ∈ H} ∪ (range r).biUnion (snare W X Y U V x)

theorem burn_size {W : Finset ℕ} (a : #X = k) (b : #Y = k) :
    #(burn W X Y U V H r x) ≤ tax r k U V H := by
  have f : Function.Injective (stride x) := fun _ _ h => by unfold stride at h;omega
  have w := small W H _ f
  apply le_trans (card_union_le ..)
  apply add_le_add
  · exact le_trans (card_union_le ..) (add_le_add b.le w)
  apply le_trans card_biUnion_le
  apply le_trans (sum_le_sum (g:=fun _ => 2*k+#U+#V) (fun _ _ => snare_size a b))
  simp

theorem Rim.screen (p : Rim s t X k) (a : x ∈ X)
    (U V H : Finset ℕ) (r : ℕ) :
    ∃ B, #B ≤ tax r k U V H ∧ ∀ y ∈ t, y ∉ B → Fresh s t U V H r x y := by
  obtain ⟨f,Y,g,h⟩ := p
  refine ⟨_,burn_size (W:=t) (r:=r) (x:=x) f.card g.card,fun y l n => ?_⟩
  unfold burn at n
  obtain ⟨v,u⟩ := not_or.mp (mt mem_union.mpr n)
  obtain ⟨d,w⟩ := not_or.mp (mt mem_union.mpr v)
  have m := h x a y l d
  refine ⟨m,fun z => w (mem_filter.mpr ⟨l,z⟩),fun i e => ?_⟩
  have o : y ∉ snare t X Y U V x i :=
    fun z => u (mem_biUnion.mpr ⟨i,mem_range.mpr e,z⟩)
  have big (a b : ℕ) : a ≤ site a b i ∧ b < site a b i := by
    have := Nat.le_mul_of_pos_left (stride a b) (show 0 < i+1 by omega)
    unfold site stride at *
    omega
  constructor
  · intro j
    apply o
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨l,?_⟩))
    apply mem_union.mpr
    rcases mem_union.mp j with q|q
    · left
      by_contra bad
      have z : site x y i ≤ x := f.bound x a _ q bad
      have t := Nat.le_mul_of_pos_left (stride x y) (show 0 < i+1 by omega)
      unfold site stride at z t
      omega
    exact Or.inr q
  intro j
  apply o
  refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨l,?_⟩))
  apply mem_union.mpr
  rcases mem_union.mp j with q|q
  · left
    by_contra bad
    exact (h x a _ q bad).not_ge (big y x).2.le
  exact Or.inr q

end Erdos195.Wharf
