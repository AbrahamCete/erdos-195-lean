import Erdos195.Binary
import Erdos195.Enumerate

/-!
# An elementary upper bound

Sort the integers in layers of absolute value with ratio seven, using a
single binary order on *both* signs in each layer. Flip all bits in the
next layer. In any ordered five-term progression the last four terms
would have to occupy just two consecutive layers. Each would contain
exactly two of the terms, which is incompatible with the flip.
-/

namespace Erdos195
namespace Seven

private theorem exists_layer (x : ℤ) : ∃ n : ℕ, x.natAbs < 7^n :=
  ⟨x.natAbs, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)⟩

noncomputable def layer (x : ℤ) := Nat.find (exists_layer x)

theorem layer_lt (x : ℤ) : x.natAbs < 7 ^ layer x := Nat.find_spec (exists_layer x)

def fav (n : ℕ) : Preference := fun _ _ => n

noncomputable def orderKey (x : ℤ) : Lex (ℕ × Lex (ℕ → Bool)) :=
  toLex (layer x, code (fav (layer x)) x)

theorem key_inj : Function.Injective orderKey := by
  intro x y he
  have h : (layer x, code (fav (layer x)) x) = (layer y, code (fav (layer y)) y) :=
    congrArg ofLex he
  obtain ⟨hl, hc⟩ := Prod.mk.inj h
  rw [hl] at hc
  exact code_injective _ hc

variable {a b c d e : ℤ}

theorem layer_mono (h : orderKey a < orderKey b) : layer a ≤ layer b := by
  rcases Prod.Lex.lt_iff.mp h with h | h
  · exact le_of_lt h
  · exact le_of_eq h.1

theorem finite_lower (x : ℤ) : {y | orderKey y < orderKey x}.Finite := by
  let R : ℕ := 7 ^ layer x
  apply (Set.finite_Icc (-(R:ℤ)) R).subset
  intro y hy
  have hu : y.natAbs < R :=
    (layer_lt y).trans_le (Nat.pow_le_pow_right (by decide) (layer_mono hy))
  exact Set.mem_Icc.mpr (by omega)

theorem within (h : orderKey a < orderKey b) (he : layer a = layer b) :
    code (fav (layer a)) a < code (fav (layer a)) b := by
  have hh : code (fav (layer a)) a < code (fav (layer b)) b :=
    ((Prod.Lex.lt_iff.mp h).resolve_left (not_lt_of_ge he.ge)).2
  rwa [← he] at hh

private theorem skip (hab : orderKey a < orderKey b) (hbc : orderKey b < orderKey c)
    (hc : c = 2*b-a) : layer a < layer c := by
  have h₁ := layer_mono hab
  have h₂ := layer_mono hbc
  by_contra ht
  have h := within hbc (by omega)
  rw [show layer b = layer a by omega, hc] at h
  exact binary_no_three (within hab (by omega)) h

private theorem flip {n : ℕ} (hbc : code (fav n) b < code (fav n) c)
    (hde : code (fav (n+1)) (2*c-b) < code (fav (n+1)) (3*c-2*b)) : False := by
  obtain ⟨k,r,x,y,hr,hu,hxy,rfl,rfl⟩ := first_split b c
    (fun he => (ne_of_lt hbc) (congrArg (code _) he))
  have h₁ := (code_split (fav n) k r hxy).mp hbc
  rw [show (2:ℤ)*(2^k*y+r)-(2^k*x+r) = 2^k*(2*y-x)+r by ring,
      show (3:ℤ)*(2^k*y+r)-2*(2^k*x+r) = 2^k*(3*y-2*x)+r by ring] at hde
  have h₂ := (code_split (fav (n+1)) k r (a := 2*y-x) (b := 3*y-2*x) (by omega)).mp hde
  rw [bit_canonical _ k hr hu] at h₁ h₂
  unfold fav at h₁ h₂
  omega

theorem no_five (hab : orderKey a < orderKey b) (hbc : orderKey b < orderKey c)
    (hcd : orderKey c < orderKey d) (hde : orderKey d < orderKey e)
    (hc : c = 2*b-a) (hd : d = 2*c-b) (he : e = 2*d-c) : False := by
  have h₀ := layer_mono hab
  have h₁ := layer_mono hbc
  have h₂ := layer_mono hcd
  have h₃ := layer_mono hde
  have ha : a.natAbs < 7 ^ layer b :=
    (layer_lt a).trans_le (Nat.pow_le_pow_right (by decide) h₀)
  have hb := layer_lt b
  have hu : layer e ≤ layer b + 1 := Nat.find_min' (exists_layer e) (by rw [pow_succ]; omega)
  have h₄ := skip hbc hcd hd
  have h₅ := skip hcd hde he
  have ht := within hde (by omega)
  rw [show layer d = layer b + 1 by omega, show e = 3*c-2*b by omega, hd] at ht
  exact flip (within hbc (by omega)) ht

end Seven

/-- Either orientation of the list predicate can be put into a single
signed normal form without changing the order of occurrence. -/
theorem signed_ap {s : List ℤ} {k : ℕ} (h : s.IsAPOfLength k) :
    s.length = k ∧ ∃ a d : ℤ, ∀ i (hi : i < s.length), s[i] = a + i*d := by
  obtain ⟨a, d, h | h⟩ := h
  · subst s
    exact ⟨by simp, a, d, fun i hi => by simp⟩
  · subst s
    refine ⟨by simp, a + ((k-1 : ℕ):ℤ)*d, -d, ?_⟩
    intro i hi
    simp at hi
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
      nsmul_eq_mul, Nat.cast_sub (show i ≤ k-1 by omega)]
    ring

/-- An explicit locally finite key avoiding *all* lengths at least five. -/
theorem avoids_five : ∃ f : ℕ ≃ ℤ, ∀ k : ℕ, 5 ≤ k → ¬ HasMonotoneAP f k := by
  obtain ⟨f, hf⟩ := enumerate_key Seven.orderKey Seven.key_inj Seven.finite_lower
  refine ⟨f, ?_⟩
  rintro k hk ⟨l, hap, hp⟩
  obtain ⟨hl, a, d, he⟩ := signed_ap hap
  rw [List.length_map] at hl
  have h (i j : ℕ) (hij : i < j) (hj : j ≤ 4) :
      Seven.orderKey (a+i*d) < Seven.orderKey (a+j*d) := by
    rw [← he i (by simp; omega), ← he j (by simp; omega), List.getElem_map, List.getElem_map]
    exact hf (List.pairwise_iff_getElem.mp hp i j (by omega) (by omega) hij)
  apply Seven.no_five (h 0 1 (by decide) (by decide)) (h 1 2 (by decide) (by decide))
    (h 2 3 (by decide) (by decide)) (h 3 4 (by decide) (by decide)) <;> norm_num <;> ring

end Erdos195
