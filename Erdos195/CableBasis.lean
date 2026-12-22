import Erdos195.CableReprice

/-! # Binary and ternary residue transversals pay for exact edges -/

namespace Erdos195.Cable
open Finset

/-- The selected positive offsets q cover the possible right endpoints
modulo k+1. They need not be consecutive or evenly spaced. -/
def Basis (k : ℕ) (s : Finset ℕ) :=
  ∀ m : ℕ, ∃ q ∈ s, (k+1) ∣ m+q

noncomputable def slope (k : ℕ) : ℝ := ((k:ℝ)+1)/k

/-- t is the actual common spacing from an exterior anchor -q. -/
def Edge (A : ℕ → ℕ) (k q t : ℕ) :=
  q < t ∧ A (k*t-q) < A ((k+1)*t-q)

/-- A site n just below a temporal cut; the other endpoint is at or above it. -/
def Pulse (A : ℕ → ℕ) (k q T n : ℕ) :=
  ∃ t : ℕ, q < t ∧ k*t = n+q ∧ A n < T ∧ T ≤ A (n+t)

variable {A : ℕ → ℕ} {k q n m Q L T : ℕ} {s : Finset ℕ}

theorem steep (a : 0 < k) (b : k ≤ 2) : 3/2 ≤ slope k := by
  interval_cases k <;> norm_num [slope]

theorem link (a : 0 < k) (e : k*m = (k+1)*n+q) (w : q ≤ Q) :
    Link (slope k) Q n m := by
  have v : (k:ℝ)*m = (k+1)*n+q := by exact_mod_cast e
  have t : (q:ℝ) ≤ Q := by exact_mod_cast w
  unfold Link slope
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  constructor <;> linarith only [v,t,Nat.cast_nonneg (α := ℝ) q]

theorem Basis.next (g : Basis k s) (a : 0 < k) (b : k ≤ 2) (r : s.sup id ≤ Q)
    (w : 4*(L+Q+1) ≤ m) :
    ∃ n : ℕ, L ≤ n ∧ n < m ∧ Link (slope k) Q n m ∧
      ∃ q ∈ s, ∃ t : ℕ, q < t ∧ k*t = n+q ∧ n+t = m := by
  obtain ⟨q,h,t,e⟩ := g m
  have small : q ≤ Q := (show q ≤ s.sup id from le_sup (f := id) h).trans r
  have tp : q < t ∧ L+t ≤ m := by interval_cases k <;> omega
  have z : k*t = m-t+q := by rw [add_mul,one_mul] at e;omega
  refine ⟨m-t,by omega,by omega,link a ?_ small,q,h,t,tp.1,z,by omega⟩
  rw [show (k+1)*(m-t)+q=k*(m-t)+(m-t+q) by ring,←z,←mul_add]
  rw [Nat.sub_add_cancel (by omega : t ≤ m)]

theorem Basis.response (g : Basis k s) (a : 0 < k) (b : k ≤ 2) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      Response A (slope k) (s.sup id) L T (fun n => ∃ q ∈ s, Pulse A k q T n) := by
  let v := range (4*(L+s.sup id+1))
  refine ⟨v.sup A+1,fun T h m r => ?_⟩
  have w : 4*(L+s.sup id+1) ≤ m := by
    by_contra! e
    have := le_sup (f := A) (show m ∈ v from mem_range.mpr e)
    omega
  obtain ⟨n,l,j,f,q,c,t,small,e,u⟩ := g.next a b le_rfl w
  exact ⟨n,l,j,f,fun d => ⟨q,c,t,small,e,d,by rwa [u]⟩⟩

end Erdos195.Cable
