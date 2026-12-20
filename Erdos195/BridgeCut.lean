import Erdos195.Wrap
import Erdos195.Fold

/-!
# Interpolating a window with a prescribed spatial cut

A cut meeting the core fixes the first-versus-second side comparison
at every split in that core. Opposite-parity probes on each side see
which bit is preferred on the left. One fold extends the resulting order.
-/

namespace Erdos195.Direction

def Match (R S : RelationZ) (n : ℤ) := ∀ x y, 0 ≤ x → x ≤ n → 0 ≤ y → y ≤ n →
  (R x y ↔ S x y)

def Broad (R : RelationZ) (n : ℤ) := Window R (-120000*n) (120001*n)

structure Bridge (R : RelationZ) (A : ℤ → Prop) (n : ℤ) : Prop where
  size : 0 < n
  broad : Broad R n
  down : ∀ x y, x ≤ y → A y → A x
  left : A 0
  right : ¬A n
  sep : ∀ x y : ℤ, -4*n ≤ x → x ≤ 4*n → -4*n ≤ y → y ≤ 4*n →
    A x → ¬A y → R x y

theorem fold_directional (e : Preference) (A : ℤ → Prop)
    (ha : ∀ x y, x ≤ y → A y → A x) : Directional (Fold.Before e {z | ¬ A z}) := by
  refine ⟨Fold.line _ _,?_,?_⟩
  · intro x d hd hy hz
    have hh := Fold.triple.mp ⟨hy,by rwa [show 2*(x+d)-(x+2*d) = x by omega]⟩
    exact hh.2.2 (ha _ _ (by omega) (not_not.mp hh.2.1))
  · intro x d _ hy hz ht
    apply Fold.free hy
    · rwa [show 2*(x+d)-x = x+2*d by omega]
    · rwa [show 2*(x+d)-x = x+2*d by omega,show 3*(x+d)-2*x = x+3*d by omega]

theorem fold_cuts (e : Preference) (A : ℤ → Prop) : Cuts (Fold.Before e {z | ¬ A z}) A := by
  intro x y hx hy
  rcases Ray.code_cases (show x ≠ y by rintro rfl; contradiction) e with hl|hr
  · exact Or.inl ⟨hl,not_not.mpr hx⟩
  · exact Or.inr ⟨hr,hy⟩

namespace Bridge

variable {R : RelationZ} {A : ℤ → Prop} {n : ℤ}

/-- At any useful node, the selected bit decides the comparison
for every observed cross pair in the core. -/
private theorem test (b : Bridge R A n) (m r : ℤ) :
    ∃ j : ℤ, 0 ≤ j ∧ j < 2 ∧
      (0 < m → m ≤ n → 0 ≤ r → r < m →
      ∀ u v : ℤ, 0 ≤ m*u+r → m*u+r ≤ n → 0 ≤ m*v+r → m*v+r ≤ n →
        u%2 = j → v%2 ≠ j → (R (m*u+r) (m*v+r) ↔ A (m*u+r))) := by
  by_cases hg : 0 < m ∧ m ≤ n ∧ 0 ≤ r ∧ r < m
  swap
  · exact ⟨0,by decide,by decide,fun h₀ h₁ h₂ h₃ => (hg ⟨h₀,h₁,h₂,h₃⟩).elim⟩
  obtain ⟨hm,hb,hr,hr'⟩ := hg
  let s := n/m+1
  have hc : n < m*s ∧ m*s ≤ n+m := by
    have ht := Int.emod_add_mul_ediv n m
    have h₀ := Int.emod_nonneg n hm.ne'
    have h₁ := Int.emod_lt_of_pos n hm
    unfold s
    rw [mul_add,mul_one]
    omega
  have hs : 0 < s := pos_of_mul_pos_right (by omega : 0 < m*s) hm.le
  let M := s+1
  have hm' : m*M ≤ 3*n := by unfold M; rw [mul_add,mul_one]; omega
  have ha := b.broad
  unfold Broad at ha
  have hw := ha.affine r hm (A := -14000*M) (B := 14000*M)
    (by rw [show m*(-14000*M) = -14000*(m*M) by ring]; omega)
    (by rw [show m*(14000*M) = 14000*(m*M) by ring]; omega)
  obtain ⟨j,J,hj,hj',_,ht⟩ := local_sandwich hw (M := M)
    (by unfold M; omega) le_rfl le_rfl
  have tm (z : ℤ) (hz : 0 ≤ m*z+r) (hz' : m*z+r ≤ n) : 0 ≤ z ∧ z ≤ s := by
    constructor
    · by_contra hn
      have := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hm.le
      rw [mul_neg_one] at this
      omega
    · exact le_of_mul_le_mul_left (by omega : m*z ≤ m*s) hm
  refine ⟨j,hj,hj',fun _ _ _ _ u v hu hu' hv hv' hp hq => ?_⟩
  obtain ⟨hu₀,hu₁⟩ := tm u hu hu'
  obtain ⟨hv₀,hv₁⟩ := tm v hv hv'
  dsimp only [M] at ht
  have hy := ht u v (by omega) (by omega) (by omega) (by omega) hp hq
  rw [add_comm r (m*u),add_comm r (m*v)] at hy
  rw [hy]
  constructor
  · intro hj₀
    by_contra hn
    obtain ⟨t,ht₀,ht₁,hj₁⟩ : ∃ t : ℤ, -2 ≤ t ∧ t ≤ -1 ∧ t%2 ≠ j := by
      by_cases he : j = 0
      · exact ⟨-1,by omega,by omega,by omega⟩
      · exact ⟨-2,by omega,by omega,by omega⟩
    have hy' := (ht u t (by omega) (by omega) (by omega) (by omega) hp hj₁).mpr hj₀
    have h₀ := mul_le_mul_of_nonneg_left ht₀ hm.le
    have h₁ := mul_le_mul_of_nonneg_left ht₁ hm.le
    rw [show m*(-2) = -2*m by ring] at h₀
    rw [mul_neg_one] at h₁
    rw [add_comm r (m*u),add_comm r (m*t)] at hy'
    exact ha.asymm hy' (b.sep _ _ (by omega) (by omega) (by omega) (by omega)
      (b.down _ 0 (by omega) b.left) hn)
  · intro hx
    obtain ⟨t,ht₀,ht₁,hj₁⟩ : ∃ t : ℤ, s ≤ t ∧ t ≤ s+1 ∧ t%2 ≠ j := by
      by_cases he : s%2 = j
      · exact ⟨s+1,by omega,by omega,by omega⟩
      · exact ⟨s,by omega,by omega,he⟩
    have h₀ := mul_le_mul_of_nonneg_left ht₀ hm.le
    have h₁ := mul_le_mul_of_nonneg_left ht₁ hm.le
    rw [mul_add,mul_one] at h₁
    have hy' := ht u t (by omega) (by omega) (by omega) (by omega) hp hj₁
    rw [add_comm r (m*u),add_comm r (m*t)] at hy'
    exact hy'.mp (b.sep _ _ (by omega) (by omega) (by omega) (by omega)
      hx (mt (b.down n _ (by omega)) b.right))

theorem extend (b : Bridge R A n) :
    ∃ S : RelationZ, Directional S ∧ Cuts S A ∧ Match R S n := by
  let e : Preference := fun k r => (b.test (2^k) r).choose
  have check {x y : ℤ} (hx : 0 ≤ x) (hx' : x ≤ n) (hy : 0 ≤ y) (hy' : y ≤ n)
      (hl : code e x < code e y) : R x y ↔ A x := by
    obtain ⟨k,r,u,v,hr,hr',hp,rfl,rfl⟩ :=
      first_split x y (fun he => hl.ne (congrArg (code e) he))
    have hm : 0 < (2:ℤ)^k := by positivity
    have hu : (2:ℤ)^k ≤ n := by
      by_cases hg : u < v
      · have hb := mul_le_mul_of_nonneg_left (show u+1 ≤ v by omega) hm.le
        rw [mul_add,mul_one] at hb
        omega
      · have hb := mul_le_mul_of_nonneg_left (show v+1 ≤ u by omega) hm.le
        rw [mul_add,mul_one] at hb
        omega
    obtain ⟨h₀,h₁,hf⟩ := (b.test (2^k) r).choose_spec
    have he := (code_split e k r hp).mp hl
    rw [bit_canonical e k hr hr'] at he
    change 0 ≤ e k r at h₀
    change e k r < 2 at h₁
    exact hf hm hu hr hr' u v hx hx' hy hy' (show u%2 = e k r by omega)
      (show v%2 ≠ e k r by omega)
  refine ⟨_,fold_directional e A b.down,fold_cuts e A,?_⟩
  intro x y hx hx' hy hy'
  have hw := b.broad
  unfold Broad at hw
  by_cases hn : x = y
  · subst y
    exact iff_of_false (fun h => hw.asymm h h) (fun h => (Fold.line _ _).asymm h h)
  rcases Ray.code_cases hn e with hl|hr
  · have ht : ¬code e y < code e x := lt_asymm hl
    simpa [Fold.Before,hl,ht] using check hx hx' hy hy' hl
  · rw [hw.flip (Ne.symm hn), (Fold.line e {z | ¬A z}).flip (Ne.symm hn)]
    have ht : ¬code e x < code e y := lt_asymm hr
    simpa [Fold.Before,hr,ht] using not_congr (check hy hy' hx hx' hr)

end Bridge
end Erdos195.Direction
