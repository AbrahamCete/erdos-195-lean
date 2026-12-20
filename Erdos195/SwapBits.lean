import Erdos195.FiniteSwaps

/-! # Finite encoding of the swap criterion -/

namespace Erdos195

/-- Store the low preference tree as a finite array. Unused slots (r ≥ 2ʲ)
do not affect the test. -/
abbrev TreeBits (K : ℕ) := Fin K → Fin (2^K) → Bool

def expand {K : ℕ} (a : TreeBits K) : Preference := fun j r =>
  if h : j < K ∧ r.toNat < 2^K then
    if a ⟨j,h.1⟩ ⟨r.toNat,h.2⟩ then 1 else 0
  else 0

def truncate (K : ℕ) (e : Preference) : TreeBits K :=
  fun i r => decide (e i.val r.val%2 = 1)

variable {p : Ranking} {n K : ℕ} {e : Preference} {x y : ℤ}

theorem truncate_key (e : Preference) (x : ℤ) {j : ℕ} (hj : j < K) :
    key (expand (truncate K e)) x j = key e x j := by
  let r := x%2^j
  have hr : 0 ≤ r := Int.emod_nonneg _ (by positivity)
  have hr' : r < (2:ℤ)^K := (Int.emod_lt_of_pos _ (by positivity)).trans_le
    (pow_le_pow_right₀ (by decide) hj.le)
  have he : (r.toNat:ℤ) = r := by omega
  have hu : r.toNat < (2:ℕ)^K := by exact_mod_cast he.trans_lt hr'
  have hm : expand (truncate K e) j r%2 = e j r%2 := by
    simp only [expand,hj,hu,and_self,dite_eq_left,truncate,he,decide_eq_true_eq]
    split_ifs <;> omega
  unfold key
  rw [hm]

theorem FiniteSwaps.truncate (h : FiniteSwaps p n K e) (hf : Fits p n K) :
    FiniteSwaps p n K (expand (Erdos195.truncate K e)) := by
  let f := expand (Erdos195.truncate K e)
  have copy {a b k} (hk : k < K) (hh : FirstBit e a b k) : FirstBit f a b k := by
    unfold f
    constructor
    · intro j hj
      rw [truncate_key _ _ (hj.trans hk),truncate_key _ _ (hj.trans hk),hh.1 _ hj]
    · rw [truncate_key _ _ hk,truncate_key _ _ hk]
      exact hh.2
  have back {a b} (hh : Inversion p n f a b) : Inversion p n e a b := by
    refine ⟨hh.1,?_⟩
    rcases lt_or_gt_of_ne ((code_injective e).ne hh.1.ne) with he | he
    · exact he
    obtain ⟨k,hk,hk'⟩ := FirstBit.bounded (hf.different hh.1).symm he
    exact (lt_asymm hh.2 (copy hk hk').lt).elim
  refine ⟨h.closed,h.consistent,fun _ _ _ a b => h.separate _ _ _ (back a) (back b),?_⟩
  intro a b hab
  obtain ⟨ho,k,hk,hbit,hedges⟩ := h.boundary _ _ (back hab)
  refine ⟨ho,k,hk,copy hk hbit,?_⟩
  intro j hj hu
  rw [truncate_key _ _ hu,truncate_key _ _ hu]
  exact hedges _ hj hu

theorem finite_tree_iff (hp : Function.Injective p) (hf : Fits p n K) :
    TripleCompletion p n ↔ ∃ a : TreeBits K, FiniteSwaps p n K (expand a) :=
  (finite_triple_completion_iff hp hf).trans
    ⟨fun ⟨_,h⟩ => ⟨_,h.truncate hf⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩

end Erdos195
