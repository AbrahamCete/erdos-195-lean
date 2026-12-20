import Erdos195.Swaps

/-! # Binary adjacency as a pair of boundary paths -/

namespace Erdos195

def FirstBit (e : Preference) (x y : ℤ) (k : ℕ) : Prop :=
  (∀ j, j < k → key e x j = key e y j) ∧ key e x k < key e y k

namespace FirstBit

variable {e : Preference} {x y : ℤ} {k : ℕ}

theorem lt (h : FirstBit e x y k) : code e x < code e y := ⟨k,h⟩

theorem neighbour (h : FirstBit e x y k)
    (ends : ∀ j, k < j → key e x j = true ∧ key e y j = false) :
    Neighbours e x y := by
  refine ⟨h.lt,?_⟩
  intro z hxz hzy
  obtain ⟨i,hi,hi'⟩ : ∃ i, FirstBit e x z i := hxz
  obtain ⟨l,hl,hl'⟩ : ∃ l, FirstBit e z y l := hzy
  have hik : i ≤ k := le_of_not_gt (fun he => by
    rw [(ends i he).1] at hi'
    exact not_lt_of_ge (Bool.le_true _) hi')
  have hlk : l ≤ k := le_of_not_gt (fun he => by
    rw [(ends l he).2] at hl'
    exact not_lt_of_ge (Bool.false_le _) hl')
  rcases lt_trichotomy i l with he | he | he
  · exact hi'.ne ((h.1 _ (by omega : i < k)).trans (hl _ he).symm)
  · subst l
    simp only [Bool.lt_iff] at hi' hl'
    exact Bool.false_ne_true (hl'.1.symm.trans hi'.2)
  · exact hl'.ne ((hi _ he).symm.trans (h.1 _ (by omega : l < k)))

theorem toggle (e : Preference) (x : ℤ) (k : ℕ) :
    key e ((2:ℤ)^k*1+x) k ≠ key e x k := by
  unfold key
  rw [add_comm _ x, Int.add_mul_ediv_left _ _ (by positivity), Int.add_mul_emod_self_left]
  simp only [ne_eq,decide_eq_decide]
  omega

theorem boundary (h : FirstBit e x y k) (hn : Neighbours e x y) (j : ℕ) (hj : k < j) :
    key e x j = true ∧ key e y j = false := by
  constructor
  · by_contra hx
    let u := (2:ℤ)^j*1+x
    have hu : key e u j ≠ key e x j := toggle e x j
    have he (l : ℕ) (hl : l < j) : key e u l = key e x l := key_below e hl x 1
    apply hn.2 u
    · exact ⟨j,fun l hl => (he l hl).symm,show key e x j < key e u j by
        cases h₁ : key e x j <;> cases h₂ : key e u j <;> simp_all⟩
    · exact ⟨k,fun l hl => (he _ (hl.trans hj)).trans (h.1 _ hl),
        show key e u k < key e y k by rw [he _ hj]; exact h.2⟩
  · by_contra hy
    let u := (2:ℤ)^j*1+y
    have hu : key e u j ≠ key e y j := toggle e y j
    have he (l : ℕ) (hl : l < j) : key e u l = key e y l := key_below e hl y 1
    apply hn.2 u
    · exact ⟨k,fun l hl => (h.1 _ hl).trans (he _ (hl.trans hj)).symm,
        show key e x k < key e u k by rw [he _ hj]; exact h.2⟩
    · exact ⟨j,he,show key e u j < key e y j by
        cases h₁ : key e y j <;> cases h₂ : key e u j <;> simp_all⟩

/-- At the root, a concrete example with one allowed adjacent swap. -/
theorem zero_one : Neighbours (fun j r => if j ≠ 0 ∧ r = 0 then 1 else 0) 0 1 := by
  let e : Preference := fun j r => if j ≠ 0 ∧ r = 0 then 1 else 0
  have h : FirstBit e 0 1 0 := ⟨by simp,by decide +kernel⟩
  apply h.neighbour
  intro j hj
  have ht : (1:ℤ) < 2^j := one_lt_pow₀ (by decide) hj.ne'
  simp [key,e,hj.ne',Int.ediv_eq_zero_of_lt (by decide : (0:ℤ) ≤ 1) ht,
    Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) ht]

end FirstBit
end Erdos195
