import Erdos195.RayPair

/-! # A prescribed initial word: 0, 1, 3, 7, ... -/

namespace Erdos195.Ray

def point (i : ℕ) : ℤ := 2^i - 1
def ones : Preference := fun _ _ => 1

theorem point_nonneg (i) : 0 ≤ point i := by
  unfold point
  have : (0 : ℤ) < 2^i := by positivity
  omega

theorem point_strict : StrictMono point := by
  intro i j hij
  exact sub_lt_sub_right (pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hij) _

/-- All lower bits of an initial value are ones. -/
theorem point_priority (i : ℕ) {y : ℤ} (hy : 0 ≤ y) (hy' : y < point i) :
    code ones (point i) < code ones y := by
  obtain ⟨k,s⟩ := split_exists hy'.ne'
  have hk : k < i := by
    apply s.low
    have hv : (point i-y).natAbs < (2:ℕ)^i := by
      have h : ((2:ℕ)^i : ℤ) = 2^i := by simp
      unfold point at *
      omega
    exact hv
  obtain ⟨r,a,b,hr,hr',hd,hx,hy⟩ := s
  rw [hx,hy,code_split ones k r hd,bit_canonical _ k hr hr']
  obtain ⟨m,hm⟩ := pow_dvd_pow (2:ℤ) (Nat.succ_le_of_lt hk)
  have he : (2:ℤ)^k*(a+1-2*m) = 2^k-1-r := by
    unfold point at hx
    rw [hm,pow_succ] at hx
    rw [mul_sub,mul_add,mul_one,← mul_assoc]
    omega
  have hdiv : (2:ℤ)^k ∣ 2^k-1-r := ⟨_,he.symm⟩
  have hr'' : (2:ℤ)^k-1-r = 0 := by
    by_contra hn
    have := Int.le_of_dvd (by omega : 0 < (2:ℤ)^k-1-r) hdiv
    omega
  rw [hr''] at he
  have := (mul_eq_zero.mp he).resolve_left (by positivity)
  unfold ones
  omega

structure Seed (t : Tape) (n : ℕ) : Prop where
  length : t.n = n
  exactAt : ∀ i, i < n → t.p (point i) = i
  only : ∀ x, t.Seen x → x = point (t.p x)

theorem seed_exists (n : ℕ) : ∃ t, Seed t n := by
  classical
  let Q (x : ℤ) (i : ℕ) := i < n ∧ x = point i
  let p x := if h : ∃ i, Q x i then Nat.find h else n
  have hp (x) : p x < n → x = point (p x) := by
    dsimp [p]
    split
    · exact fun _ => (Nat.find_spec (show ∃ i, Q x i from by assumption)).2
    · omega
  refine ⟨⟨p,n,?_,?_⟩,rfl,?_,hp⟩
  · intro x
    dsimp [p]
    split
    · exact (Nat.find_spec (show ∃ i, Q x i from by assumption)).1.le
    · exact le_rfl
  · intro x y hx he
    exact (hp _ hx).trans ((congrArg point he).trans (hp _ (he ▸ hx)).symm)
  · intro i hi
    have h : ∃ j, Q (point i) j := ⟨i,hi,rfl⟩
    change p (point i) = i
    simp only [p, dite_eq_left h]
    exact point_strict.injective (Nat.find_spec h).2.symm

namespace Seed

variable {t : Tape} {n : ℕ} (h : Seed t n)

include h

theorem nonneg {x : ℤ} (hx : t.Seen x) : 0 ≤ x := by
  rw [h.only _ hx]
  exact point_nonneg _

theorem ordered {x y : ℤ} (hxy : t.p x < t.p y) (hy : t.Seen y) : x < y := by
  rw [h.only x (hxy.trans hy),h.only y hy]
  exact point_strict hxy

theorem watch : Watch t ones (Set.Ici 0) := by
  have hm (x : ℤ) (hx : t.revTape.Seen x) : x < 0 := by
    have hh := h.nonneg (x := rev x) hx
    unfold rev at hh
    omega
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun _ ha => ha,?_,?_,?_⟩
  · intro x y hx hy hy' _
    rw [h.only _ hx] at hy' ⊢
    exact point_priority _ hy hy'
  · intro a b ha hab hsb hb hc
    have hlt := h.ordered hab hsb
    have hu : 2*b-a < point (t.p b+1) := by
      have h₀ : 0 ≤ a := ha
      have h₁ := h.only _ hsb
      unfold point at *
      rw [pow_succ]
      omega
    have hn : ¬t.Seen (2*b-a) := by
      intro hs
      have hs' := point_strict.lt_iff_lt.mp (show point (t.p b) < point (t.p (2*b-a))
        by rw [← h.only _ hsb,← h.only _ hs]; omega)
      have := point_strict.lt_iff_lt.mp ((h.only _ hs) ▸ hu :
        point (t.p (2*b-a)) < point (t.p b+1))
      omega
    refine .inr ⟨by omega, .inr ⟨hn, ?_⟩⟩
    obtain ⟨k,s⟩ := split_exists hlt.ne
    rcases code_cases s.last.ne ones with hl | hl
    · have hba : code ones b < code ones a := by
        rw [h.only b hsb] at hlt ⊢
        exact point_priority _ ha hlt
      exact False.elim (lt_asymm hba ((s.order_last ones).mp hl))
    · exact hl
  · intro x y hx hy hyx
    have := hm _ hx
    omega
  · intro a b _ _ hse hb
    exact False.elim ((hm _ hse).not_ge hb)
  · intro a ha b hab hb
    exact False.elim (hb.not_ge (le_trans ha hab))
  · intro a b hab hse _ hba
    exact False.elim (lt_asymm hba (h.ordered hab hse))
  · intro a ha b _ hb hc
    have : 0 ≤ a := ha
    omega

end Seed
end Erdos195.Ray
