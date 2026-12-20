import Erdos195.MultiplierCertificate
import Erdos195.Radial

/-!
# Six affine maps cannot all preserve a four-free order

The outcome is local on 501 points, and the same inversion template
recurs arbitrarily late inside every multiplicative subcone.
-/

namespace Erdos195.Multiplier

variable {p : Ranking}

def Sample (s i j : ℤ) : Prop :=
  s ≠ 0 ∧ s.natAbs ≤ 3 ∧ i.natAbs ≤ 250 ∧ j.natAbs ≤ 250 ∧
  (act s i).natAbs ≤ 250 ∧ (act s j).natAbs ≤ 250

def Flip (p : Ranking) (s i j : ℤ) : Prop :=
  p i < p j ∧ p (act s j) < p (act s i)

theorem size_mono (s i : ℤ) : size i ≤ size (act s i) := by
  rw [size_act]
  exact Nat.le_mul_of_pos_left _ (size_pos s)

/-- No symmetry assumptions and no information outside the interval.
The slopes are −17, −11, −5, 7, 13 and 19. -/
theorem Window.inversion (w : Window 1501 p) :
    ∃ s i j, Sample s i j ∧ Flip p s i j := by
  by_contra hn
  apply (show Frame 1501 19 → False from noFrame)
  refine w.frame ?_
  intro s i j hs hi hj hij
  by_contra! h
  have bi := (size_mono s i).trans hi
  have bj := (size_mono s j).trans hj
  have ns : s ≠ 0 := by
    rintro rfl
    simp only [zero_act] at h
    exact h.not_ge hij
  have nij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  refine hn ⟨s,i,j,?_,w.lt bi bj nij hij,h⟩
  unfold size at *
  exact ⟨ns,by omega,by omega,by omega,by omega,by omega⟩

theorem window (hp : Function.Injective p) (h : FourFree p)
    (h0 : ∀ i, i.natAbs ≤ 250 → p 0 ≤ p i) : Window 1501 p where
  inj _ _ _ _ := fun he => hp he
  first i hi := h0 i (by unfold size at hi; omega)
  clean _ _ _ _ _ _ := h _ _

/-- All sufficiently large meshes work at *every prescribed* origin. -/
theorem centred (hp : Function.Injective p) (h : FourFree p) (z : ℤ) :
    ∃ D : ℕ, ∀ d : ℤ, D ≤ d.natAbs →
      ∃ s i j, Sample s i j ∧ Flip (fun x => p (z+d*x)) s i j := by
  obtain ⟨R,hr⟩ := radius (affine_inj hp z (d := 1) (by decide)) (p z)
  refine ⟨R+1,?_⟩
  intro d hd
  refine (window (affine_inj hp z (d := d) (by omega)) (affine_fourFree h z d) ?_).inversion
  intro i _
  by_cases hi : i = 0
  · simp [hi]
  have he : R ≤ (d*i).natAbs := by
    rw [Int.natAbs_mul]
    exact (by omega : R ≤ d.natAbs).trans (Nat.le_mul_of_pos_right _ (by omega))
  simpa using hr _ he

/-- A point beating every point of the multiplicative cone it generates. -/
def Root (p : Ranking) (c : ℤ) : Prop := ∀ i, p c ≤ p (act c i)

theorem root (hp : Function.Injective p) (t : ℤ) (N : ℕ) :
    ∃ m, N ≤ p (act t m) ∧ Root p (act t m) := by
  classical
  obtain ⟨R,hr⟩ := radius hp N
  let A (n : ℕ) := ∃ m, 6*R+1 ≤ size (act t m) ∧ p (act t m) = n
  have hx : ∃ n, A n := by
    refine ⟨_,(R:ℤ),?_,rfl⟩
    exact le_trans (by unfold size; omega) (size_mono t (R:ℤ))
  obtain ⟨m,hm,he⟩ := Nat.find_spec hx
  refine ⟨m,hr _ (by unfold size at hm; omega),?_⟩
  intro i
  rw [he,act_assoc]
  apply Nat.find_min' hx
  refine ⟨act m i,?_,rfl⟩
  rw [← act_assoc,act_comm]
  exact hm.trans (size_mono _ _)

/-- Finite choice on the directed family of cones with late lower bounds.
The chosen colour is independent of *both* parameters. -/
theorem select {α : Type} (A : Finset α) (P : α → ℤ → Prop)
    (h : ∀ t N, ∃ m, N ≤ p (act t m) ∧ ∃ x ∈ A, P x (act t m)) :
    ∃ x ∈ A, ∀ t N, ∃ m, N ≤ p (act t m) ∧ P x (act t m) := by
  classical
  by_contra! hn
  have drop (S : Finset α) (hs : S ⊆ A) :
      ∃ t N, ∀ m, N ≤ p (act t m) → ∀ x ∈ S, ¬ P x (act t m) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,0,by simp⟩
    | @insert x T hx ih =>
      obtain ⟨t,N,ht⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      obtain ⟨u,M,hu⟩ := hn x (hs (Finset.mem_insert_self _ _))
      refine ⟨act t u,max N M,?_⟩
      intro m hle y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rw [act_comm t u,act_assoc] at hle ⊢
        exact hu _ ((le_max_right _ _).trans hle)
      · rw [act_assoc] at hle ⊢
        exact ht _ ((le_max_left _ _).trans hle) y hy
  obtain ⟨t,N,ht⟩ := drop A (by rfl)
  obtain ⟨m,hm,x,hx,he⟩ := h t N
  exact ht m hm x hx he

theorem samples : ∃ T : Finset (ℤ × ℤ × ℤ), ∀ s i j, Sample s i j → (s,i,j) ∈ T := by
  refine ⟨Finset.Icc (-3) 3 ×ˢ Finset.Icc (-250) 250 ×ˢ Finset.Icc (-250) 250,?_⟩
  intro s i j h
  simp only [Finset.mem_product, Finset.mem_Icc]
  obtain ⟨_,a,b,c,_⟩ := h
  omega

/-- One fixed triple works arbitrarily late in every cone t ⋆ ℤ.
Even the finite colour of the new root may be fixed in advance of t and N. -/
theorem recurrent {α : Type} [Fintype α] (hp : Function.Injective p) (h : FourFree p)
    (χ : ℤ → α) :
    ∃ s i j, Sample s i j ∧ ∃ a : α, ∀ t N, ∃ m,
      let c := act t m
      N ≤ p c ∧ χ c = a ∧ Root p c ∧ Flip (fun x => p (act c x)) s i j := by
  classical
  obtain ⟨T,ht⟩ := samples
  let P (u : (ℤ × ℤ × ℤ) × α) (c : ℤ) :=
    Sample u.1.1 u.1.2.1 u.1.2.2 ∧ χ c = u.2 ∧ Root p c ∧
      Flip (fun x => p (act c x)) u.1.1 u.1.2.1 u.1.2.2
  have ex (t : ℤ) (N : ℕ) : ∃ m, N ≤ p (act t m) ∧
      ∃ u ∈ T ×ˢ (Finset.univ : Finset α), P u (act t m) := by
    obtain ⟨m,hm,hr⟩ := root hp t N
    let c := act t m
    have hc : Window 1501 (fun i => p (act c i)) :=
      window (hp.comp (act_inj _)) (affine_fourFree h c (6*c+1))
        (fun i _ => by rw [act_zero]; exact hr i)
    obtain ⟨s,i,j,hs,hh⟩ := hc.inversion
    exact ⟨m,hm,((s,i,j),χ c),Finset.mem_product.mpr ⟨ht s i j hs,Finset.mem_univ _⟩,hs,rfl,hr,hh⟩
  obtain ⟨⟨⟨s,i,j⟩,a⟩,_,ht⟩ := select _ P ex
  obtain ⟨_,_,hs,_⟩ := ht 0 0
  refine ⟨s,i,j,hs,a,?_⟩
  intro t N
  obtain ⟨m,hm,_,hm'⟩ := ht t N
  exact ⟨m,hm,hm'⟩

end Erdos195.Multiplier
