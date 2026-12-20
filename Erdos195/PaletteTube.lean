import Erdos195.PaletteStretch

/-!
# An interval of paired exact-ratio tests at every late centre

For an arbitrary prescribed modulus and residue pattern `r,h` the
two pairs use classes `r+2h,r+4h` and `r,r-h` respectively.
-/

namespace Erdos195.Palette

variable {p : Ranking} {a s x y L H B C m r h : ℤ} {n W : ℕ}

private theorem reflected (hy : m ∣ y-(r+h)) (hs : m ∣ s-r) (ha : m ∣ a-(r-2*h)) :
    m ∣ (2*y-(2*s-a))-r := by
  obtain ⟨i,hi⟩ := hy
  obtain ⟨j,hj⟩ := hs
  obtain ⟨k,hk⟩ := ha
  refine ⟨2*i-2*j+k,?_⟩
  rw [mul_add,mul_sub,mul_left_comm m 2 i,mul_left_comm m 2 j]
  omega

private theorem next (hi : Function.Injective p) (h4 : FourFree p)
    (late : ∀ t : ℤ, B ≤ t.natAbs → n ≤ p t) (hn : (n:ℤ) ≤ B) (hb : B ≤ C)
    (g : Rim p m r y L H C) (hy : m ∣ y-(r+h)) (ha : m ∣ a-(r-2*h))
    (hs : (s = H ∧ 2*y ≤ L+H ∧ -C ≤ a ∧ a < -B) ∨
      (s = L ∧ L+H ≤ 2*y ∧ B < a ∧ a ≤ C)) :
    let c := 2*s-a
    let z := 2*y-c
    Stretch p n c (2*c-s) ∨ Stretch p n z (2*z-y) := by
  let c := 2*s-a
  let z := 2*y-c
  have hl := g.left
  have hh := g.right
  have hw := g.small a (by omega)
  have he : m ∣ s-r ∧ p s < p y ∧ p a < p s := by
    rcases hs with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨g.hr,g.hp,hw.2⟩
    exact ⟨g.lr,g.lp,hw.1⟩
  have hz : z < L ∨ H < z := by unfold z c; omega
  have hp := g.out z (reflected hy he.1 ha) hz
  have hb' : p y < p z := hp.lt_of_ne (hi.ne (by unfold z c; omega))
  rcases lt_or_ge (p s) (p c) with hc|hc
  · exact Or.inl (stretch hi h4 late hn rfl (by omega) he.2.2 hc)
  exact Or.inr (stretch hi h4 late hn rfl (by omega)
    (hc.trans_lt he.2.1) hb')

/-- Every sufficiently late centre in the indicated residue gives
a whole consecutive interval of alternatives, with the same two centres.
The first pair changes by `(-m,-2m)`, the second by `(m,2m)`. -/
theorem tube (hi : Function.Injective p) (h4 : FourFree p)
    (hm : 0 < m) (r h : ℤ) (n W : ℕ) :
    ∃ T : ℕ, ∀ y, T ≤ p y → m ∣ y-(r+h) →
      ∃ s a : ℤ, m ∣ s-r ∧ m ∣ a-(r-2*h) ∧ ∀ i : ℕ, i < W →
        let c := 2*s-(a+m*i)
        let z := 2*y-c
        Stretch p n c (2*c-s) ∨ Stretch p n z (2*z-y) := by
  obtain ⟨R,hR⟩ := radius hi n
  let B : ℤ := R+(n:ℤ)
  let C := B+1+m+m*W
  have hn : (n:ℤ) ≤ B := by unfold B; omega
  have late (t : ℤ) (ht : B ≤ t.natAbs) : n ≤ p t := hR _ (by unfold B at ht; omega)
  have hw := mul_nonneg hm.le (show 0 ≤ (W:ℤ) by omega)
  have hb : B ≤ C := by unfold C; omega
  obtain ⟨T,ht⟩ := rims hi hm r C
  refine ⟨T,fun y hy hy' => ?_⟩
  obtain ⟨L,H,g⟩ := ht y hy
  have sel : ∃ s a : ℤ, m ∣ s-r ∧ m ∣ a-(r-2*h) ∧
      ((s = H ∧ 2*y ≤ L+H ∧ -C ≤ a ∧ a < -B-m*W) ∨
       (s = L ∧ L+H ≤ 2*y ∧ B < a ∧ a ≤ C-m*W)) := by
    rcases le_total (2*y) (L+H) with he|he
    · obtain ⟨a,ha,ha',hr⟩ := ahead hm (r-2*h) (-C)
      exact ⟨H,a,g.hr,hr,Or.inl ⟨rfl,he,ha,by unfold C at ha'; omega⟩⟩
    obtain ⟨a,ha,ha',hr⟩ := ahead hm (r-2*h) (B+1)
    exact ⟨L,a,g.lr,hr,Or.inr ⟨rfl,he,by omega,by unfold C; omega⟩⟩
  obtain ⟨s,a,hs,ha,he⟩ := sel
  refine ⟨s,a,hs,ha,fun i hi' => ?_⟩
  have hi₀ := mul_nonneg hm.le (show 0 ≤ (i:ℤ) by omega)
  have hi₁ := mul_le_mul_of_nonneg_left (show (i:ℤ) ≤ W by omega) hm.le
  obtain ⟨j,hj⟩ := ha
  have hv : m ∣ a+m*i-(r-2*h) := ⟨j+i,by rw [mul_add]; omega⟩
  exact next hi h4 late hn hb g hy' hv (s := s) (by omega)

end Erdos195.Palette
