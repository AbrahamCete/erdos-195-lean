import Erdos195.Neighbours

/-!
# A triple-free order on the complement of a finite set

A single choice of a bit at every node captures every comparison except
for swaps of neighbours. The neighbours are adjacent in the binary order
on the entire line, not just on the complement.
-/

namespace Erdos195

/-- Approximating any target by a sufficiently large number with sufficiently
many matching low bits recovers its binary comparison with x. -/
def Approach (p : Ranking) (n : ℕ) (R : RelationZ) (e : Preference) : Prop :=
  ∀ x z, n ≤ p x → x ≠ z → ∃ k : ℕ, ∀ t ≥ k, ∃ M : ℤ,
    ∀ i ≥ M, R x (z+2^t*i) ↔ code e x < code e z

variable {p : Ranking} {n : ℕ} {R : RelationZ} {e : Preference} {x y : ℤ}

theorem TripleFreeTail.approach (h : TripleFreeTail p n R) (hp : Function.Injective p) :
    ∃ e, Approach p n R e := by
  have data (k : ℕ) (r : ℤ) := (h.affine r ((2:ℤ)^k) (by positivity)).distant
    (fun _ _ he => mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) (add_left_cancel (hp he)))
  choose e B hlo hhi hcmp using data
  refine ⟨e,?_⟩
  intro u z hu hne
  obtain ⟨k,r,a,b,hr,hr',hd,rfl,rfl⟩ := first_split u z hne
  refine ⟨k+1,?_⟩
  intro t ht
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨max 1 (max (B k r-b) (a-b+1)),?_⟩
  intro i hi
  let v : ℤ := b+2*(2^m*i)
  have hpow : (1:ℤ) ≤ 2^m := by
    have : 0 < (2:ℤ)^m := by positivity
    omega
  have hvi : i ≤ 2^m*i := le_mul_of_one_le_left (by omega) hpow
  have hv : B k r ≤ v ∧ a < v ∧ a%2 ≠ v%2 := by unfold v; omega
  have he : (2:ℤ)^k*b+r+2^t*i = r+2^k*v := by
    unfold v
    rw [hm,pow_add,pow_succ]
    ring
  have hb : bit e k r = e k r := by
    rw [bit_canonical _ k hr hr',Int.emod_eq_of_lt (hlo k r) (hhi k r)]
  rw [code_split e k r hd,hb,he,add_comm _ r]
  apply hcmp k r a v _ hv.1 hv.2.1 hv.2.2
  rwa [add_comm _ r] at hu

theorem Approach.neighbours (ha : Approach p n R e) (hl : Line R)
    (hx : n ≤ p x) (hy : n ≤ p y) (he : code e x < code e y)
    (hr : R y x) : Neighbours e x y := by
  refine ⟨he,?_⟩
  intro z hxz hzy
  obtain ⟨k,hk⟩ := ha x z hx (fun h => hxz.ne (congrArg (code e) h))
  obtain ⟨l,hl'⟩ := ha y z hy (fun h => hzy.ne (congrArg (code e) h.symm))
  obtain ⟨M,hM⟩ := hk (k+l) (by omega)
  obtain ⟨N,hN⟩ := hl' (k+l) (by omega)
  exact lt_asymm hzy ((hN (max M N) (le_max_right _ _)).mp
    (hl.trans hr ((hM (max M N) (le_max_left _ _)).mpr hxz)))

theorem Approach.hole (ha : Approach p n R e) (ht : TripleFreeTail p n R)
    (hx : n ≤ p x) (hy : n ≤ p y) (he : code e x < code e y)
    (hr : R y x) : p (2*y-x) < n := by
  have hn := ha.neighbours ht.toLine hx hy he hr
  have hne : x ≠ y := fun h => he.ne (congrArg (code e) h)
  by_contra! hz
  have hr' : R y (2*y-x) := (ht.flip (by omega)).mpr (by
    intro hz'
    have h := ht.free (2*y-x) y hz hy
    rw [show 2*y-(2*y-x) = x by ring] at h
    exact h hx hz' hr)
  have he' : code e (2*y-x) < code e y :=
    lt_of_le_of_ne (le_of_not_gt (binary_no_three he))
      ((code_injective e).ne (by omega))
  have hn' := ha.neighbours ht.toLine hz hy he' hr'
  rcases lt_or_gt_of_ne ((code_injective e).ne (by omega : x ≠ 2*y-x)) with h | h
  · exact hn.2 _ h he'
  · exact hn'.2 _ h he

end Erdos195
