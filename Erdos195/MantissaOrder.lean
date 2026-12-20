import Erdos195.MantissaProof
import Erdos195.Enumerate

/-! # Turning the rule into an enumeration of all the integers -/

namespace Erdos195.Mantissa

def raw (x : ℤ) : Lex (ℕ × Lex (ℕ → Bool)) :=
  toLex (stamp x, code (pref (stamp x)) x)

def expand (x : ℤ) := 64*x+42

def orderKey (x : ℤ) := raw (expand x)

theorem key_inj : Function.Injective orderKey := by
  intro x y he
  have hh : (stamp (expand x), code (pref (stamp (expand x))) (expand x)) =
      (stamp (expand y), code (pref (stamp (expand y))) (expand y)) := congrArg ofLex he
  obtain ⟨hl, hc⟩ := Prod.mk.inj hh
  rw [hl] at hc
  have := code_injective _ hc
  unfold expand at this
  omega

theorem raw_lt {x y : ℤ} (h : stamp x < stamp y) : raw x < raw y :=
  Prod.Lex.lt_iff.mpr (Or.inl h)

theorem outside (n : ℕ) {x y : ℤ} (hx : mag x < 4^n) (hy : 4^n ≤ mag y) :
    orderKey x < orderKey y := by
  have hc (z : ℤ) : tier (mag (expand z)) < n+3 ↔ mag z < 4^n := by
    rw [tier_lt (by omega), mag_lt, mag_lt, pow_add]
    unfold expand
    push_cast
    omega
  exact raw_lt (stamp_lt_of_tier (((hc x).mpr hx).trans_le
    (not_lt.mp (mt (hc y).mp (not_lt.mpr hy)))))

theorem finite_lower (x : ℤ) : {y | orderKey y < orderKey x}.Finite := by
  let R : ℕ := 4 ^ mag x
  have hx : mag x < R :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  apply (Set.finite_Ico (-(R:ℤ)) R).subset
  intro y hy
  exact Set.mem_Ico.mpr (mag_lt.mp (lt_of_not_ge (fun hu => lt_asymm hy (outside _ hx hu))))

theorem odd_flip {q x y : ℤ} {k : ℕ} (hq : q % 2 = 1) (hy : y = x + step q k) :
    x / 2^k % 2 ≠ y / 2^k % 2 := by
  rw [hy, step, Int.add_mul_ediv_right _ _ (by positivity)]
  omega

theorem raw_edge {q x y : ℤ} {k : ℕ} (hq : q % 2 = 1) (hy : y = x + step q k) :
    raw x < raw y ↔ edge k x y = true := by
  rcases lt_trichotomy (stamp x) (stamp y) with h | h | h
  · exact iff_of_true (raw_lt h) (edge_high h)
  · rw [edge_tie h, decide_eq_true_eq]
    unfold raw
    rw [Prod.Lex.lt_iff, ← h]
    change (stamp x < stamp x ∨ stamp x = stamp x ∧
        code (pref (stamp x)) x < code (pref (stamp x)) y) ↔ _
    simp only [lt_self_iff_false, true_and, false_or]
    have hs := code_split (pref (stamp x)) k (x % 2^k) (odd_flip hq hy)
    rw [bit_canonical _ k (Int.emod_nonneg _ (by positivity))
      (Int.emod_lt_of_pos _ (by positivity))] at hs
    have hex : 2^k*(x/2^k)+x%2^k = x := by rw [add_comm, Int.emod_add_mul_ediv]
    have hey : 2^k*(y/2^k)+x%2^k = y := by
      have hh : y % 2^k = x % 2^k := by rw [hy, step, Int.add_mul_emod_self_right]
      rw [← hh, add_comm, Int.emod_add_mul_ediv]
    have hf : pref (stamp x) k (x%2^k) % 2 = fav (stamp x) k := by
      unfold pref
      have := fav_bit (stamp x) k
      omega
    rwa [hex, hey, hf] at hs
  · rw [edge_low h]
    exact iff_of_false (not_lt.mpr (raw_lt h).le) (by decide)

theorem expanded_step {q : ℤ} {k : ℕ} {x y : ℤ} (h : y = x + step q k) :
    expand y = expand x + step q (k+6) := by
  unfold expand
  rw [h]
  unfold step; rw [pow_add]; ring

theorem ap_of_bend {q : ℤ} (hq : q % 2 = 1) (k : ℕ) (a b c d : ℤ)
    (he : bend (k+6) (expand a) (expand b) (expand c) (expand d) = true)
    (hb : b = a + step q k) (hc : c = b + step q k) (hd : d = c + step q k) :
    ¬(orderKey a < orderKey b ∧ orderKey b < orderKey c ∧ orderKey c < orderKey d) ∧
    ¬(orderKey d < orderKey c ∧ orderKey c < orderKey b ∧ orderKey b < orderKey a) := by
  have ht (x y : ℤ) (h : y = x + step q k) :
      orderKey x < orderKey y ↔ edge (k+6) (expand x) (expand y) = true :=
    raw_edge hq (expanded_step h)
  have hu (x y : ℤ) (h : y = x + step q k) (h' : orderKey y < orderKey x) :
      edge (k+6) (expand x) (expand y) = false :=
    Bool.eq_false_iff.mpr (mt (ht x y h).mpr (not_lt.mpr h'.le))
  constructor
  · rintro ⟨hv₁, hv₂, hv₃⟩
    simp [bend, (ht _ _ hb).mp hv₁, (ht _ _ hc).mp hv₂, (ht _ _ hd).mp hv₃] at he
  · rintro ⟨hv₁, hv₂, hv₃⟩
    simp [bend, hu _ _ hb hv₃, hu _ _ hc hv₂, hu _ _ hd hv₁] at he

theorem ap_bend {q : ℤ} (hq : q = 1 ∨ q = 3) (k : ℕ) (a b c d : ℤ)
    (hb : b = a + step q k) (hc : c = b + step q k) (hd : d = c + step q k) :
    ¬(orderKey a < orderKey b ∧ orderKey b < orderKey c ∧ orderKey c < orderKey d) ∧
    ¬(orderKey d < orderKey c ∧ orderKey c < orderKey b ∧ orderKey b < orderKey a) := by
  have hv : valid (k+6) (expand a) (expand b) (expand c) (expand d) := .inl (by omega)
  exact ap_of_bend (by omega) k a b c d
    (all_scales hq _ _ _ _ _ (expanded_step hb) (expanded_step hc) (expanded_step hd) hv)
    hb hc hd

theorem exact_cut {f : ℕ ≃ ℤ} (hf : ∀ {i j : ℕ}, i < j → orderKey (f i) < orderKey (f j))
    (n : ℕ) (x : ℤ) : f.symm x < 2*4^n ↔ mag x < 4^n := by
  let R : ℕ := 4^n
  let I := Finset.Ico (-(R:ℤ)) R
  have card : I.card = 2*R := by unfold I; rw [Int.card_Ico]; omega
  have mem (y : ℤ) : y ∈ I ↔ mag y < R := Finset.mem_Ico.trans mag_lt.symm
  have back (y z : ℤ) (hy : mag y < R) (hz : R ≤ mag z) : f.symm y < f.symm z := by
    rcases lt_trichotomy (f.symm y) (f.symm z) with h | h | h
    · exact h
    · exact False.elim (by have := f.symm.injective h; subst z; omega)
    · have h' := hf h
      rw [f.apply_symm_apply, f.apply_symm_apply] at h'
      exact False.elim (lt_asymm h' (outside n hy hz))
  constructor
  · intro hm
    by_contra! h
    have hs : I.map f.symm.toEmbedding ⊆ Finset.range (f.symm x) := by
      intro i hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr (back _ _ ((mem y).mp hy) h)
    have hh := Finset.card_le_card hs
    rw [Finset.card_map, Finset.card_range, card] at hh
    exact not_lt.mpr hh hm
  · intro hx
    have hs : (Finset.range (f.symm x+1)).map f.toEmbedding ⊆ I := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
      apply (mem _).mpr
      by_contra! h
      have he := back _ _ hx h
      change f.symm x < f.symm (f i) at he
      rw [f.symm_apply_apply] at he
      have := Finset.mem_range.mp hi
      omega
    have hh := Finset.card_le_card hs
    rw [Finset.card_map, Finset.card_range, card] at hh
    exact hh

end Erdos195.Mantissa
