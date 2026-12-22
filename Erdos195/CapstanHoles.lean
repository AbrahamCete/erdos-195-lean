import Erdos195.CapstanSlots

/-!
# A robust two-sided strip with arbitrary omissions

The three charges correspond to individual sites, not pairs.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge Finset

structure Drive (q : Ray) (n K : ℕ) (U F V : Finset ℕ) : Prop where
  stop : Stop q n
  idle : ∀ u, n ≤ u → u ≤ 6*n → u ∉ U →
    q u < q (2*u) → q (2*u) < q (3*u) → False
  lift : ∀ u f, n ≤ u → u ≤ 6*n → K < f → f ≤ 162*K →
    u ∉ U → f ∉ F → u+2*f ∉ V → q u < q (2*u+f)

structure Safe (y k : ℕ) (U F V : Finset ℕ) : Prop where
  base : ∀ x, k ∈ baseBills y x → x ∉ U
  mark : ∀ f, k ∈ bills y f → f ∉ F
  far : ∀ x, k ∈ farBills y x → x ∉ V

variable {q : Ray} {n K k y : ℕ} {U F V : Finset ℕ}

theorem safe (y : ℕ) (w : 36*U.card + 17*F.card + 59*V.card < K) :
    ∃ k, K < k ∧ k ≤ 2*K ∧ Safe y k U F V := by
  let D := (U.biUnion (baseBills y) ∪ F.biUnion (bills y)) ∪ V.biUnion (farBills y)
  have size : D.card ≤ 36*U.card + 17*F.card + 59*V.card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (totalCost _ _ (baseCost y))
        (totalCost _ _ (bills_limit y)))) (totalCost _ _ (farCost y)))
  have lim : D.card < (Icc (K+1) (2*K)).card := by rw [Nat.card_Icc]; omega
  obtain ⟨k,s,t⟩ := exists_mem_notMem_of_card_lt_card lim
  obtain ⟨a,b⟩ := mem_Icc.mp s
  refine ⟨k,a,b,?_,?_,?_⟩
  · intro x l m
    exact t (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨x,m,l⟩)))
  · intro x l m
    exact t (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨x,m,l⟩)))
  intro x l m
  exact t (mem_union_right _ (mem_biUnion.mpr ⟨x,m,l⟩))

theorem Drive.frame (h : Drive q n K U F V) (w : 108*K ≤ n)
    (lo : 3*n ≤ y) (hi : y ≤ 6*n) (b : y ∉ U)
    (cap : ∀ x, 3*n ≤ x → x ≤ 6*n → x ∉ U → q x ≤ q y)
    (r : K < k) (s : k ≤ 2*K) (a : Safe y k U F V) :
    Frame q n y k := by
  have p : 0 < k := by omega
  have v : 54*k ≤ n := by omega
  have use (u f : ℕ) (l : n ≤ u) (j : u ≤ 6*n) (d : u ∉ U)
      (e : Test y k f) (z : k ∈ farBills y (u+2*f)) : q u < q (2*u+f) :=
    h.lift u f l j (r.trans_le (e.start p)) ((e.bounds p).2.trans (by omega))
      d (a.mark _ e.pay) (a.far _ z)
  refine ⟨lo,hi,p,v,?_,?_,?_,?_⟩
  · intro i l j
    let f := 9*spot y k i-2*y
    have d := height (y := y) p l j
    have eq : f+(2*y)%9=9*(i*k) := by unfold f spot; unfold spot at d; omega
    have g := use y f (by omega) hi b (.inl ⟨i,l,j,eq⟩) (farLift l j eq)
    rwa [show 2*y+f=9*spot y k i by unfold f; omega] at g
  · intro c i e l j m t
    exact cap _ m t (a.base _ (basePay e l j).2)
  · intro c i e l j
    have m := site lo hi p v e l j
    exact h.idle _ m.1 m.2 (a.base _ (basePay e l j).1)
  intro c i g e l j m t
  have o := site lo hi p v e l j
  apply use _ _ o.1 o.2 (a.base _ (basePay e l j).1) _ (farRow e l j t)
  exact .inr ⟨g,m,t,by rcases e with rfl|rfl <;> rw [← Nat.mul_assoc] <;> simp⟩

theorem Drive.price (h : Drive q n K U F V) (w : 108*K ≤ n) :
    K ≤ 36*U.card + 17*F.card + 59*V.card := by
  by_contra! r
  have l : U.card < (Icc (3*n) (6*n)).card := by rw [Nat.card_Icc]; omega
  obtain ⟨x,g,b⟩ := exists_mem_notMem_of_card_lt_card l
  obtain ⟨y,e,cap⟩ := exists_max_image (Icc (3*n) (6*n) \ U) q
    ⟨x,mem_sdiff.mpr ⟨g,b⟩⟩
  obtain ⟨m,j⟩ := mem_sdiff.mp e
  obtain ⟨k,a,d,z⟩ := safe y r
  exact (h.frame w (mem_Icc.mp m).1 (mem_Icc.mp m).2 j
    (fun u c t i => cap _ (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨c,t⟩,i⟩)) a d z).false h.stop

end Erdos195.Capstan
