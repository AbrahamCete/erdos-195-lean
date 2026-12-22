import Erdos195.SpanBound

/-! # The local directional plate supplies motion on every physical grid -/

namespace Erdos195.Span
open Direction

theorem split_dyadic {d x y u v : ℤ} (hd : Dy d)
    (hu : u%d = x%d) (hv : v%d = y%d) (hne : x%d ≠ y%d) :
    ∃ (g i j l : ℤ), Dy g ∧ 0 < g ∧ g ≤ d ∧ y = x+g*i ∧ u = x+g*j ∧ v = x+g*l ∧
      i%2 = 1 ∧ j%2 = 0 ∧ l%2 = 1 := by
  obtain ⟨k,r,a,b,_,_,hp,hx,hy⟩ := first_split x y (fun h => hne (by rw [h]))
  obtain ⟨n,rfl⟩ := hd
  have hk : k < n := by
    by_contra! h
    apply hne
    apply Int.modEq_iff_dvd.mpr
    exact dvd_trans (pow_dvd_pow _ h) ⟨b-a,by rw [hx,hy];ring⟩
  have hh : (2:ℤ)^k*2 ∣ 2^n := by rw [←pow_succ];exact pow_dvd_pow _ hk
  obtain ⟨s,hs⟩ := dvd_trans hh (Int.modEq_iff_dvd.mp (show x ≡ u [ZMOD 2^n] from hu.symm))
  obtain ⟨t,ht⟩ := dvd_trans hh (Int.modEq_iff_dvd.mp (show y ≡ v [ZMOD 2^n] from hv.symm))
  refine ⟨2^k,b-a,2*s,b-a+2*t,⟨k,rfl⟩,by positivity,
    pow_le_pow_right₀ (by decide) hk.le,by rw [hx,hy];ring,?_,?_,by omega,by omega,by omega⟩
  · rw [←mul_assoc,←hs];omega
  · rw [mul_add,mul_assoc _ 2 t |>.symm,←ht,show (2:ℤ)^k*(b-a)=y-x by rw [hx,hy];ring]
    omega

variable {p : Ranking} {O H q s m n a d x y u v h : ℤ}

/-- Four-exclusion on the full comparison region, not only on its patches. -/
def Protected (p : Ranking) (O : ℤ) := ∀ a b : ℤ, O ≤ a → O ≤ b →
  O ≤ 2*b-a → O ≤ 3*b-2*a → p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

def grid (p : Ranking) (s q : ℤ) : Clock := fun x => p (s+q*x)

private theorem local_move (w : Corridor (fun x y => p x < p y) O H)
    (ha : O ≤ a) (hq : 0 < q) (hb : q ≤ H) {i j l : ℤ}
    (hi : -4*H ≤ q*i ∧ q*i ≤ 4*H) (hj : -4*H ≤ q*j ∧ q*j ≤ 4*H)
    (hl : -4*H ≤ q*l ∧ q*l ≤ 4*H) (h₁ : j ≤ 0) (h₂ : i ≤ l)
    (hi' : i%2 = 1) (hj' : j%2 = 0) (hl' : l%2 = 1)
    (hp : p a < p (a+q*i)) : p (a+q*j) < p (a+q*l) := by
  obtain ⟨e,A,he,he',hn,h⟩ := w.plate ha hq hb
  by_cases hh : e=0
  · have hs := h 0 i (by rw [mul_zero];omega) (by rw [mul_zero];omega)
      hi.1 hi.2 (by omega) (by omega)
    simp only [mul_zero,add_zero] at hs
    exact (h j l hj.1 hj.2 hl.1 hl.2 (by omega) (by omega)).mpr (hn _ _ h₁ (hs.mp hp))
  have hs := h i 0 hi.1 hi.2 (by rw [mul_zero];omega) (by rw [mul_zero];omega)
    (by omega) (by omega)
  simp only [mul_zero,add_zero] at hs
  have ht := (h l j hl.1 hl.2 hj.1 hj.2 (by omega) (by omega)).mp
  have hne : a+q*j ≠ a+q*l := by
    intro he
    have := mul_left_cancel₀ hq.ne' (add_left_cancel he)
    omega
  exact (w.total hne).resolve_right (fun g => not_lt_of_ge hp.le (hs.mpr (hn _ _ h₂ (ht g))))

private theorem glide (w : Corridor (fun x y => p x < p y) O H)
    (hs : O ≤ s) (hq : 0 < q) (hm : 64*(q*m) ≤ H) (hd : Mesh m d)
    (hx : Close m n h x) (hy : Close m n h y)
    (hu : Close m n h u) (hv : Close m n h v)
    (h₁ : u ≤ x) (h₂ : y ≤ v) (hu' : u%d = x%d) (hv' : v%d = y%d)
    (hne : x%d ≠ y%d) (hr : grid p s q x < grid p s q y) :
    grid p s q u < grid p s q v := by
  obtain ⟨g,i,j,l,_,hg,hg',hi,hj,hl,hi',hj',hl'⟩ := split_dyadic hd.dy hu' hv' hne
  have hb : 0 < m := by have := hx.2;omega
  have hd' := Int.le_of_dvd hb hd.dv
  have hq' := mul_pos hq hg
  have := mul_le_mul_of_nonneg_left (hg'.trans hd') hq.le
  have ha : O ≤ s+q*x := by have := mul_nonneg hq.le hx.1.1;omega
  have fit (z t : ℤ) (hz : Close m n h z) (ht : z = x+g*t) :
      -4*H ≤ q*g*t ∧ q*g*t ≤ 4*H := by
    have hh := hx.2
    have hf := hz.2
    have h₃ := mul_le_mul_of_nonneg_left (show -(64*m) ≤ g*t by omega) hq.le
    have h₄ := mul_le_mul_of_nonneg_left (show g*t ≤ 64*m by omega) hq.le
    rw [mul_neg,show q*(64*m) = 64*(q*m) by ring] at h₃
    rw [show q*(64*m) = 64*(q*m) by ring] at h₄
    rw [mul_assoc]
    omega
  have h₃ : j ≤ 0 := le_of_mul_le_mul_left (by rw [mul_zero];omega) hg
  have h₄ : i ≤ l := le_of_mul_le_mul_left (by omega) hg
  have eq (z t : ℤ) (e : z = x+g*t) : grid p s q z = p (s+q*x+q*g*t) := by
    simp only [grid,e]; ring_nf
  rw [eq y i hi] at hr
  unfold grid at hr
  rw [eq u j hj,eq v l hl]
  exact_mod_cast local_move w ha hq' (by omega) (fit _ _ hy hi) (fit _ _ hu hj) (fit _ _ hv hl)
    h₃ h₄ hi' hj' hl' (by exact_mod_cast hr : p (s+q*x) < p (s+q*x+q*g*i))

theorem board (hp : Function.Injective p) (h4 : Protected p O)
    (w : Corridor (fun x y => p x < p y) O H)
    (hs : O ≤ s) (hq : 0 < q) (hm : 64*(q*m) ≤ H) (hw : Dy m) (hn : 0 ≤ n) :
    Board (grid p s q) m n where
  width := hw
  len := hn
  inj := by
    intro x y he
    unfold grid at he
    exact mul_left_cancel₀ hq.ne' (add_left_cancel (hp (by exact_mod_cast he)))
  free := by
    intro a b c e ha hb hc he h₁ h₂ h₃ h₄ h₅
    have low (x : ℤ) (hx : Inside m n x) : O ≤ s+q*x := by
      have := mul_nonneg hq.le hx.1; omega
    have hv : 2*(s+q*b)-(s+q*a) = s+q*c := by rw [show c = 2*b-a by omega];ring
    have hu : 3*(s+q*b)-2*(s+q*a) = s+q*e := by rw [show e = 3*b-2*a by omega];ring
    have hg := h4 _ _ (low _ ha) (low _ hb)
    rw [hv,hu] at hg
    unfold grid at h₃ h₄ h₅
    exact hg (low _ hc) (low _ he) (by exact_mod_cast h₃) (by exact_mod_cast h₄) (by exact_mod_cast h₅)
  glide := fun hd hx hy hu hv h₁ h₂ he he' hne hr =>
    glide w hs hq hm hd hx hy hu hv h₁ h₂ he he' hne hr

/-- An abstract row budget: no time cut can acquire every lane. -/
structure Fare (m L : ℤ) : Prop where
  nonneg : 0 ≤ L
  short : ∀ {f n}, Board f m n → n ≤ L → ∀ t, gain f m 0 n t < m

theorem fare {k : ℕ} (h : R^k < m) : Fare m (Q^k) where
  nonneg := pow_nonneg (by decide) _
  short := fun w hn t => lt_of_le_of_lt (w.transport k 0 _ t le_rfl w.len le_rfl
    (by rwa [sub_zero])) h

variable {L : ℤ}

/-- A late lane survives to the last row throughout the budget. -/
theorem conveyor (hp : Function.Injective p) (h4 : Protected p O)
    (w : Corridor (fun x y => p x < p y) O H)
    (hs : O ≤ s) (hq : 0 < q) (hm : 64*(q*m) ≤ H) (hw : Dy m) (hn : 0 ≤ n)
    (hk : Fare m L) (hl : n ≤ L) (a : ℤ)
    (he : ∀ i, 0 ≤ i → i < m → p a < p (s+q*i)) :
    ∃ i, 0 ≤ i ∧ i < m ∧ p a < p (s+n*(q*m)+q*i) := by
  let t : ℤ := p a+1
  let f := grid p s q
  have hb : early f m 0 t = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hl,hu⟩ := mem_early.mp hx
    obtain ⟨hl,hx⟩ := mem_row.mp hl
    have := he _ hl hx
    simp only [f,grid,t,zero_mul,zero_add] at hu
    omega
  by_contra! h
  have ht : row m ⊆ early f m n t := by
    intro x hx
    have hr := mem_row.mp hx
    have := h x hr.1 hr.2
    exact mem_early.mpr ⟨hx,by
      unfold f grid t; rw [show s+q*(n*m+x)=s+n*(q*m)+q*x by ring];omega⟩
  have hg : gain f m 0 n t < m := hk.short (board hp h4 w hs hq hm hw hn) hl t
  rw [gain,hb,Finset.sdiff_empty,Finset.Subset.antisymm (early_sub _ _ _ _) ht,
    wt_row hw.pos.le] at hg
  omega

end Erdos195.Span
