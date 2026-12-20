import Erdos195.RayOrder

/-!
# Cofinite orders without triples have at most one reversed parity pair

The qualification "at most one" is important: holes can allow two adjacent
elements to swap places. We use only comparisons against a remote point,
never an unjustified classification as a binary order on the whole remainder.
-/

namespace Erdos195

structure TripleFreeTail (p : Ranking) (n : ℕ) (R : RelationZ) : Prop extends Line R where
  free : ∀ a b, n ≤ p a → n ≤ p b → n ≤ p (2*b-a) → R a b → R b (2*b-a) → False

namespace TripleFreeTail

variable {p : Ranking} {n : ℕ} {R : RelationZ} {a b d x y : ℤ}

theorem rev (h : TripleFreeTail p n R) : TripleFreeTail p n (fun x y => R y x) := by
  refine ⟨h.toLine.rev,?_⟩
  intro u v hu hv hw hvu hwv
  have ht := h.free _ _ hw hv
  rw [show 2*v-(2*v-u) = u by ring] at ht
  exact ht hu hwv hvu

theorem affine (h : TripleFreeTail p n R) (u v : ℤ) (hv : v ≠ 0) :
    TripleFreeTail (fun x => p (u+v*x)) n (fun x y => R (u+v*x) (u+v*y)) := by
  refine ⟨h.toLine.pull (s := fun x => u+v*x)
    (fun _ _ h => mul_left_cancel₀ hv (add_left_cancel h)),?_⟩
  intro x y hx hy hz hxy hyz
  have ht := h.free _ _ hx hy
  rw [show 2*(u+v*y)-(u+v*x) = u+v*(2*y-x) by ring] at ht
  exact ht hz hxy hyz

theorem turn (h : TripleFreeTail p n R)
    (ha : n ≤ p a) (hb : n ≤ p b) (hc : n ≤ p (2*b-a)) (hne : a ≠ b) :
    R a b ↔ ¬ R b (2*b-a) := by
  refine ⟨h.free _ _ ha hb hc,fun hn => ?_⟩
  by_contra hab
  exact h.rev.free a b ha hb hc ((h.flip hne).mpr hab) ((h.flip (by omega)).mpr hn)

/-- For any unvisited point x, its comparison with all sufficiently large
points of the other parity is determined by one common bit. -/
theorem distant_of_ray (h : TripleFreeTail p n R)
    (hs : ∃ M : ℤ, ∀ x ≥ M, n ≤ p x) :
    ∃ (f M : ℤ), 0 ≤ f ∧ f < 2 ∧
      ∀ x y, n ≤ p x → M ≤ y → x < y → x%2 ≠ y%2 → (R x y ↔ x%2 = f) := by
  obtain ⟨N,high⟩ := hs
  have ht : Turns R N := by
    refine ⟨h.toLine,?_⟩
    intro x d hx hd
    have hu := h.turn (high x hx) (high (x+d) (by omega))
      (high _ (by omega)) (by omega)
    rw [show 2*(x+d)-x = x+2*d by ring] at hu
    exact hu
  obtain ⟨f,hf,hf',he⟩ := ht.parity
  refine ⟨f,N,hf,hf',?_⟩
  intro x y hx hy hxy hpar
  rw [h.turn hx (high y hy) (high _ (by omega)) hxy.ne,
      ht.odd hy (by omega) (by omega),he y hy]
  omega

theorem full_ray (hp : Function.Injective p) (n : ℕ) :
    ∃ M : ℤ, ∀ x ≥ M, n ≤ p x := by
  obtain ⟨N,hN⟩ := radius hp n
  exact ⟨N,fun _ _ => hN _ (by omega)⟩

theorem distant (h : TripleFreeTail p n R) (hp : Function.Injective p) :
    ∃ (f M : ℤ), 0 ≤ f ∧ f < 2 ∧
      ∀ x y, n ≤ p x → M ≤ y → x < y → x%2 ≠ y%2 → (R x y ↔ x%2 = f) :=
  h.distant_of_ray (full_ray hp n)

/-- Two distinct points of one parity cannot both come after the whole
distant part of that parity. Apply the previous lemma in the coordinate
system that numbers the two points 0 and 1. -/
theorem not_both_last_of_ray (h : TripleFreeTail p n R)
    (hs : ∃ M : ℤ, ∀ x ≥ M, n ≤ p x)
    (hx : n ≤ p x) (hy : n ≤ p y) (hne : x ≠ y) (hpar : x%2 = y%2)
    (M : ℤ) : ∃ z, M ≤ z ∧ x < z ∧ y < z ∧ z%2 = x%2 ∧ (R x z ∨ R y z) := by
  suffices hh : ∀ u v : ℤ, n ≤ p u → n ≤ p v → u < v → u%2 = v%2 →
      ∃ z, M ≤ z ∧ v < z ∧ z%2 = u%2 ∧ (R u z ∨ R v z) by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · obtain ⟨z,hz,hz',hp',hr⟩ := hh x y hx hy hxy hpar
      exact ⟨z,hz,hxy.trans hz',hz',hp',hr⟩
    · obtain ⟨z,hz,hz',hp',hr⟩ := hh y x hy hx hyx hpar.symm
      exact ⟨z,hz,hz',hyx.trans hz',by omega,hr.symm⟩
  intro u v hu hv huv hupar
  have hd : 0 < v-u := by omega
  obtain ⟨N,hN⟩ := hs
  have far : ∃ m : ℤ, ∀ i ≥ m, n ≤ p (u+(v-u)*i) := by
    refine ⟨max 0 (N-u),?_⟩
    intro i hi
    have := le_mul_of_one_le_left (show 0 ≤ i by omega) (show 1 ≤ v-u by omega)
    exact hN _ (by omega)
  obtain ⟨f,B,hf,hf',hcomp⟩ := (h.affine u (v-u) hd.ne').distant_of_ray far
  let k := 2*((B.natAbs:ℤ)+M.natAbs+u.natAbs+2)+1-f
  have hk : 1 < k ∧ B ≤ k ∧ M-u ≤ k ∧ k%2 ≠ f := by unfold k; omega
  have hmk : k ≤ (v-u)*k := by
    exact le_mul_of_one_le_left (by omega) (by omega)
  have hvk : v-u < (v-u)*k := by
    exact lt_mul_of_one_lt_right hd (by omega)
  refine ⟨u+(v-u)*k,by omega,by omega,?_,?_⟩
  · have he : v-u = 2*((v-u)/2) := by omega
    rw [he,mul_assoc]
    omega
  · have huf : n ≤ p (u+(v-u)*f) := by
      rcases show f = 0 ∨ f = 1 by omega with he | he
      · simpa [he] using hu
      · simpa [he] using hv
    have hh := (hcomp f k huf hk.2.1 (by omega) (by omega)).mpr (by omega)
    rcases show f = 0 ∨ f = 1 by omega with he | he
    · left; simpa [he] using hh
    · right; simpa [he] using hh

theorem not_both_last (h : TripleFreeTail p n R) (hp : Function.Injective p)
    (hx : n ≤ p x) (hy : n ≤ p y) (hne : x ≠ y) (hpar : x%2 = y%2)
    (M : ℤ) : ∃ z, M ≤ z ∧ x < z ∧ y < z ∧ z%2 = x%2 ∧ (R x z ∨ R y z) :=
  h.not_both_last_of_ray (full_ray hp n) hx hy hne hpar M

end TripleFreeTail
end Erdos195
