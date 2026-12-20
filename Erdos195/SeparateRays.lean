import Erdos195.RayScreen

/-!
# No cofinal strategy with separately clean rays

A universal finite-window statement. The tail may contain arbitrary
triples crossing the origin and may be reordered independently after
every cut. Spatial queries never exceed nine times the prefix radius.
-/

namespace Erdos195

variable {p : Ranking} {n : ℕ} {R : RelationZ} {M : ℤ}

def RayTriple (p : Ranking) (n : ℕ) (R : RelationZ) (B a b : ℤ) : Prop :=
  ((0 < a ∧ a ≤ B ∧ 0 < 2*b-a ∧ 2*b-a ≤ B) ∨
    (-B ≤ a ∧ a < 0 ∧ -B ≤ 2*b-a ∧ 2*b-a < 0)) ∧
  n ≤ p a ∧ n ≤ p b ∧ n ≤ p (2*b-a) ∧ R a b ∧ R b (2*b-a)

theorem eventually_no_lab (hp : Function.Injective p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R M, ¬ Lab p n R M := by
  obtain ⟨t,ht⟩ := horizon p 4194304
  obtain ⟨B,hB⟩ := radius hp t
  let H := B+5*4194304+1
  obtain ⟨N,hN⟩ := horizon p (H+65535)
  refine ⟨N,?_⟩
  intro n hn R M
  refine finite_ray_cascade hp (t := t) (T := 4194304) (H := H) ?_
    (fun x hx => hB x (by unfold H at hx; omega)) (by unfold H; omega) ?_
  · intro r
    exact ⟨(r+4194304)%8388608-4194304,ht _ (by omega),by omega,by omega⟩
  · intro r
    exact ⟨H+(r-H)%65536,(hN _ (by omega)).trans_le hn,by omega,by omega⟩

/-- Only the absence of ordered fours out to radius 5M is needed. -/
theorem local_ray_triple (hp : Function.Injective p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : ℤ, 0 < M → BoundedCut p n M →
      ∀ R, Window p n R (5*M) → ∃ a b, RayTriple p n R (9*M) a b := by
  obtain ⟨N,hN⟩ := eventually_no_lab hp
  refine ⟨N,?_⟩
  intro n hn M hM hb R h
  by_contra ht
  apply hN n hn R M
  refine ⟨hM,hb,h,⟨h.toLine,?_⟩,⟨h.toLine,?_⟩⟩
  · intro a b ha _ hc ha' hb' hc' hab hbc
    unfold InBox at ha hc
    exact ht ⟨a,b,Or.inl (by omega),ha',hb',hc',hab,hbc⟩
  · intro a b ha _ hc ha' hb' hc' hab hbc
    unfold InBox at ha hc
    exact ht ⟨a,b,Or.inr (by omega),ha',hb',hc',hab,hbc⟩

theorem eventually_no_clean_rays (hp : Function.Injective p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R, Completion p n R → ¬ CleanRays p n R := by
  obtain ⟨N,hN⟩ := local_ray_triple hp
  refine ⟨N,?_⟩
  intro n hn R h ht
  obtain ⟨B,hB⟩ := radius hp n
  have hb : BoundedCut p n (B+1) := by
    intro x hx
    have := mt (hB x) (not_le_of_gt hx)
    unfold InBox
    omega
  obtain ⟨a,b,hs,ha',hb',hc',hab,hbc⟩ :=
    hN n hn _ (by omega) hb _ (h.window _)
  exact ht a b ha' hb' hc' (by omega) hab hbc

/-- Every residue class has its own new triple on a strict ray; there
is no requirement that the selected signs agree across classes. -/
theorem local_ray_triples (hp : Function.Injective p) (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M : ℤ, 0 < M → BoundedCut p n M →
      ∀ R, Completion p n R → ∀ r : Fin m, ∃ a b : ℤ,
        a%(m:ℤ) = r.val ∧ b%(m:ℤ) = r.val ∧ (2*b-a)%(m:ℤ) = r.val ∧
        RayTriple p n R (9*M+10*m) a b := by
  let q (r : Fin m) (x : ℤ) := p (r.val+(m:ℤ)*x)
  have hi (r : Fin m) : Function.Injective (q r) := by
    intro x y he
    exact mul_left_cancel₀ (by omega : (m:ℤ) ≠ 0) (add_left_cancel (hp he))
  choose N hN using fun r => local_ray_triple (hi r)
  refine ⟨Finset.univ.sup N,?_⟩
  intro n hn M hM hb R h r
  let A (x : ℤ) := (r.val:ℤ)+(m:ℤ)*x
  have hc := h.affine r.val m (by omega)
  let D := M/(m:ℤ)+1
  have hm' : 0 < (m:ℤ) := by omega
  have hD : 0 < D := by
    have := Int.ediv_nonneg hM.le hm'.le
    unfold D
    omega
  have hmul : M < D*(m:ℤ) ∧ D*(m:ℤ) ≤ M+m := by
    have hl := (Int.ediv_lt_iff_lt_mul hm').mp (show M/(m:ℤ) < D by unfold D; omega)
    have hu := (Int.le_ediv_iff_mul_le hm').mp (le_refl (M/(m:ℤ)))
    refine ⟨hl,?_⟩
    unfold D
    rw [add_mul,one_mul]
    omega
  have hd : BoundedCut (q r) n D := by
    intro x hx
    have hu := hb (A x) hx
    unfold InBox A at hu
    rw [mul_comm (m:ℤ)] at hu
    constructor
    · by_contra! hlt
      have := mul_le_mul_of_nonneg_right (show x ≤ -D-1 by omega) hm'.le
      rw [sub_mul,neg_mul,one_mul] at this
      omega
    · exact le_of_mul_le_mul_right (by omega : x*(m:ℤ) ≤ D*(m:ℤ)) hm'
  have lift (x : ℤ) (hx : -9*D ≤ x ∧ x ≤ 9*D) :
      -(9*M+10*m) ≤ A x ∧ A x ≤ 9*M+10*m ∧ (0 < x → 0 < A x) ∧ (x < 0 → A x < 0) := by
    have hl := mul_le_mul_of_nonneg_right hx.1 hm'.le
    have hu := mul_le_mul_of_nonneg_right hx.2 hm'.le
    rw [mul_assoc] at hl hu
    have h₁ := fun hh : x < 0 => mul_le_mul_of_nonneg_right (show x ≤ -1 by omega) hm'.le
    have h₂ := fun hh : 0 < x => mul_le_mul_of_nonneg_right (show 1 ≤ x by omega) hm'.le
    simp only [neg_mul,one_mul] at h₁ h₂
    unfold A
    rw [mul_comm (m:ℤ)]
    omega
  have hr (x : ℤ) : A x%(m:ℤ) = r.val := by
    unfold A
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨a,b,hs,ha',hb',hz',hab,hbz⟩ :=
    hN r n ((Finset.le_sup (f := N) (Finset.mem_univ r)).trans hn)
      D hD hd _ (hc.window _)
  have := lift a (by omega)
  have := lift (2*b-a) (by omega)
  refine ⟨A a,A b,hr _,hr _,?_⟩
  unfold RayTriple
  rw [show 2*A b-A a = A (2*b-a) by unfold A; ring]
  exact ⟨hr _,by omega,ha',hb',hz',hab,hbz⟩

end Erdos195
