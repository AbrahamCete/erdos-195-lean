import Erdos195.RayMerge

/-!
# Identical orders on the rays

For the diagonal subproblem it suffices to study adjacent reflected
pairs. Any choice of the order within each pair then works.
-/

namespace Erdos195.RayMerge

variable {A : Ray} {p : Ranking}

def paired (A : Ray) (t : ℕ → Bool) : Ranking :=
  sum (fun i => 2 * A i + if t i then 1 else 0)
      (fun i => 2 * A i + if t i then 0 else 1)

theorem paired_tracks (ha : Function.Injective A) (t : ℕ → Bool) : Tracks A A (paired A t) := by
  simp only [Tracks, paired, sum_right, sum_left, Same]
  constructor <;> intro i j <;> by_cases he : A i = A j
  all_goals try have := ha he; subst j; simp
  all_goals split_ifs <;> omega

theorem paired_inj (ha : Function.Injective A) (t : ℕ → Bool) :
    Function.Injective (paired A t) := by
  obtain ⟨hl,hr⟩ := paired_tracks ha t
  simp only [paired, sum_left, sum_right] at hl hr
  apply sum_inj (hl.inj ha) (hr.inj ha)
  intro x y he
  have h : x = y := ha (by split_ifs at he <;> omega)
  subst y
  split_ifs at he <;> omega

theorem paired_free (ha : Function.Injective A) (ca : Clean A)
    (hd : Leads A A) (t : ℕ → Bool) : FourFree (paired A t) := by
  have ht := paired_tracks ha t
  apply ht.free (paired_inj ha t) ca ca
  refine ⟨?_, ?_, ?_⟩
  · intro x y u v h hx hy
    exact lt_of_le_of_lt ((ht.1.le_iff _ _).mp hx) (lt_of_lt_of_le h ((ht.2.le_iff _ _).mp hy))
  · intro x y h
    have := hd _ _ h
    simp only [cross, paired, sum_left, sum_right]
    split_ifs <;> omega
  · intro x y h
    have := hd _ _ h
    simp only [cross, paired, sum_left, sum_right]
    split_ifs <;> omega

/-- Contiguity and tie choices impose no additional restriction. -/
theorem twin_iff (ha : Function.Injective A) :
    (∃ p, Function.Injective p ∧ FourFree p ∧ Tracks A A p) ↔
      ∀ t, FourFree (paired A t) := by
  constructor
  · intro h
    obtain ⟨ca,_,hn⟩ := (merge_iff ha ha).mp h
    exact paired_free ha ca (diagonal.mp hn)
  · intro h
    let t : ℕ → Bool := fun _ => false
    exact ⟨paired A t, paired_inj ha t, h t, paired_tracks ha t⟩

/-- A basic compulsory alternation on every odd multiple after folding. -/
theorem twin_triple (ha : Function.Injective A) (hd : Leads A A) (x : ℕ) :
    (A x < A (3*x+1) ↔ A (5*x+2) < A (3*x+1)) := by
  have hn : ¬ Ahead A A x x := fun h => lt_irrefl _ (hd x x h)
  unfold Ahead at hn
  dsimp only at hn
  rw [show x+(x+x+1) = 3*x+1 by omega, show x+2*(x+x+1) = 5*x+2 by omega] at hn
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (fun h' => hn (.inl ⟨h,h'⟩)))
      (fun he => by have := ha he; omega)
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (fun h' => hn (.inr (.inr ⟨h,h'⟩))))
      (fun he => by have := ha he; omega)

end Erdos195.RayMerge
