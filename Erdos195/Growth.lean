import Erdos195.Seam

/-!
# Saturation forces high collisions

Within a residue with at least twenty initial quotients, the slow
grandchild of the slow child has at least five. Three applications of
finite-rank saturation make the fast grandchild of the fast child
contain at least twenty again. Thus increasing the cutoff cannot make
every terminal residue short. The argument does not assume that the
batch is a particular sublevel set.
-/

namespace Erdos195.Island

open Ray

def Pool (F : Set ℤ) (k : ℕ) (r n : ℤ) :=
  ∀ x : ℤ, 0 ≤ x → x ≤ n → 2^k*x+r ∈ F

def branch (k : ℕ) (r i : ℤ) := 2^k*i+r

theorem branch_eq (k : ℕ) (r i x : ℤ) :
    2^(k+1)*x+branch k r i = 2^k*(2*x+i)+r := by
  unfold branch
  ring

variable {F : Set ℤ} {k K M : ℕ} {r i n : ℤ} {e : Preference}

theorem branch_small (hr : 0 ≤ r) (hr' : r < 2^k) (hi : i = 0 ∨ i = 1) :
    0 ≤ branch k r i ∧ branch k r i < 2^(k+1) := by
  unfold branch
  rw [pow_succ]
  rcases hi with rfl | rfl <;> simp only [mul_zero,mul_one] <;> omega

theorem Pool.smaller (h : Pool F k r n) {m : ℤ} (hm : m ≤ n) : Pool F k r m :=
  fun x hx hx' => h x hx (hx'.trans hm)

theorem Pool.child (h : Pool F k r n) (hi : i = 0 ∨ i = 1)
    {m : ℤ} (hm : 2*m+1 ≤ n) : Pool F (k+1) (branch k r i) m := by
  intro x hx hx'
  rw [branch_eq]
  exact h _ (by omega) (by omega)

/-- From a point in the disfavoured child, fill the preferred child
through (at least) twice its quotient minus one. -/
theorem push (h : Saturated e M K F) (hk : k < K) (hr : 0 ≤ r) (hr' : r < 2^k)
    (hi : i = bit e k r) (hb : 2^(k+1)*n+branch k r (1-i) ∈ F) :
    Pool F (k+1) (branch k r i) (2*n-1) := by
  have hb' := bit_cases e k r
  have hi' : i = 0 ∨ i = 1 := by omega
  intro x hx hx'
  rw [branch_eq] at hb ⊢
  have hs : Split k (2^k*(2*x+i)+r) (2^k*(2*n+(1-i))+r) :=
    ⟨r,_,_,hr,hr',by omega,rfl,rfl⟩
  have hc : code e (2^k*(2*x+i)+r) < code e (2^k*(2*n+(1-i))+r) :=
    (code_split e k r (by omega)).mpr (by omega)
  apply h.smaller _ hb _ _ _ (hs.index_lt hk hc)
  · exact add_nonneg (mul_nonneg (by positivity) (by omega)) hr
  · have hh : 2*x+i ≤ 2*(2*n+(1-i)) := by omega
    have hu := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℤ)^k)
    rw [mul_left_comm _ 2 (2*n+(1-i))] at hu
    omega

theorem Pool.fast {l : ℤ} (p : Pool F k r (4*l+19)) (hl : 0 ≤ l) (h : Saturated e M K F) (hk : k < K)
    (hr : 0 ≤ r) (hr' : r < 2^k) :
    Pool F (k+1) (branch k r (bit e k r)) (4*l+17) := by
  have hi := bit_cases e k r
  have hp := p.child (i := 1-bit e k r) (by omega) (m := 2*l+9) (by omega)
  exact (push h hk hr hr' rfl (hp _ (by omega) le_rfl)).smaller (by omega)

theorem Pool.advance {l : ℤ} (p : Pool F k r (4*l+19)) (hl : 0 ≤ l) (h : Saturated e M K F)
    (hk : k+2 ≤ K) (hr : 0 ≤ r) (hr' : r < 2^k) :
    ∃ r', 0 ≤ r' ∧ r' < 2^(k+2) ∧ Pool F (k+2) r' (4*l+19) := by
  let i := bit e k r
  let s := branch k r (1-i)
  let f := branch k r i
  have hi : i = 0 ∨ i = 1 := bit_cases e k r
  have hs : 1-i = 0 ∨ 1-i = 1 := by omega
  obtain ⟨hs₀,hs₁⟩ := branch_small hr hr' hs
  obtain ⟨hf₀,hf₁⟩ := branch_small hr hr' hi
  let j := bit e (k+1) s
  have hj : j = 0 ∨ j = 1 := bit_cases e (k+1) s
  have hp : Pool F (k+1) s (2*l+9) := p.child hs (by omega)
  have hss := hp.child (i := 1-j) (by omega) (m := l+4) (by omega)
  have hsf : Pool F (k+2) (branch (k+1) s j) (2*l+7) :=
    (push h (by omega) hs₀ hs₁ rfl (hss _ (by omega) le_rfl)).smaller (by omega)
  have hb := hsf _ (by omega) le_rfl
  rw [branch_eq] at hb
  have hpf : Pool F (k+1) f (8*l+27) := (push h (by omega) hr hr' (i := i) rfl hb).smaller
    (by omega)
  let u := bit e (k+1) f
  have hu : u = 0 ∨ u = 1 := bit_cases e (k+1) f
  obtain ⟨ht₀,ht₁⟩ := branch_small hf₀ hf₁ hu
  have hfs := hpf.child (i := 1-u) (by omega) (m := 4*l+13) (by omega)
  have hff : Pool F (k+2) (branch (k+1) f u) (4*l+19) :=
    (push h (by omega) hf₀ hf₁ rfl (hfs _ (by omega) le_rfl)).smaller (by omega)
  exact ⟨_,ht₀,ht₁,hff⟩

theorem Pool.terminal {k : ℕ} {r l : ℤ}
    (p : Pool F k r (4*l+19)) (hl : 0 ≤ l) (h : Saturated e M K F)
    (hk : k ≤ K) (hr : 0 ≤ r) (hr' : r < 2^k) :
    ∃ r', 0 ≤ r' ∧ r' < 2^K ∧ Pool F K r' (4*l+17) := by
  by_cases he : k = K
  · subst K
    exact ⟨_,hr,hr',p.smaller (by omega)⟩
  by_cases he' : k+1 = K
  · subst K
    obtain ⟨hu,hv⟩ := branch_small hr hr' (bit_cases e k r)
    exact ⟨_,hu,hv,p.fast hl h (by omega) hr hr'⟩
  obtain ⟨u,hu,hv,hp⟩ := p.advance hl h (by omega) hr hr'
  exact hp.terminal hl h (by omega) hu hv
termination_by K-k
decreasing_by omega

/-- All sufficiently late batches must have a long terminal residue.
Only the root coverage and the saturation condition are used. -/
theorem thick_batch {s w : State} {l : ℕ} (h : Round s w K) (hm : 2*l+9 ≤ s.M)
    (step : Step Set.univ s.t w.t.revTape s.e s.M K F
      (select s.t s.e K) (update s.t s.e K)) :
    ∃ r, 0 ≤ r ∧ r < 2^K ∧ Pool F K r (4*(l:ℤ)+17) := by
  let i := bit s.e 0 0
  have hi : i = 0 ∨ i = 1 := bit_cases _ _ _
  let n : ℤ := s.M+1
  let b := (2:ℤ)^(0+1)*n+branch 0 0 (1-i)
  have he : b = 2*n+(1-i) := by simp [b,branch]
  have hb : b ∈ F := by
    refine step.member (h.cover b (by unfold n at *; omega) (by unfold n at *; omega)) ?_
    intro hs
    have := s.bound _ hs
    unfold n at *
    omega
  have hk : 0 < K := by have := h.large; omega
  have hp := push step.sat hk (r := 0) (by decide) (by decide) (i := i) rfl (n := n) hb
  obtain ⟨hr,hr'⟩ := branch_small (k := 0) (r := 0) (by decide) (by decide) hi
  exact (hp.smaller (m := 4*(l:ℤ)+19) (by unfold n; omega)).terminal (by omega)
    step.sat hk hr hr'

end Erdos195.Island
