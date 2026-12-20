import Erdos195.Relay

/-! # Entry and exit for a dyadic relay -/

namespace Erdos195.Direction.Relay

variable {R : RelationZ} {a b x y q g H M : ℤ} {n : ℕ}

/-- A fixed first mesh, followed by its products with powers of four. -/
structure Deck (R : RelationZ) (x y q M : ℤ) : Prop where
  base : ∀ a : ℤ, x ≤ a → Corridor (zoom R a q) 0 (4*M)
  next : ∀ a : ℤ, x ≤ a → ∀ k : ℕ, q*4^k*M*M ≤ 4*(y-x) →
    Corridor (zoom R a (q*4^k)) 0 (4*M)

theorem Deck.tower (h : Deck R x y q M) (hq : 0 < q)
    (ha : x ≤ a) (hb : q*b ≤ y-x) : Tower (zoom R a q) M b := by
  refine ⟨h.base a ha,?_⟩
  intro u hu k hk
  rw [twice]
  have := mul_nonneg hq.le hu
  apply h.next _ (by omega)
  calc
    _ = q*(4^k*M*M) := by ring
    _ ≤ q*(4*b) := mul_le_mul_of_nonneg_left hk hq.le
    _ = 4*(q*b) := by ring
    _ ≤ _ := by omega

/-- Two possible launch points and four possible landings suffice. -/
theorem Deck.link (h : Deck R x y q M) (line : Line R)
    (em : M = 2^n) (hm : 1000 ≤ M) (hq : 0 < q)
    (ha : x ≤ a) (hy : b ≤ y) (hd : 5*q ≤ b-a) (he : q ∣ b-a)
    (hl : ∀ i : ℤ, 0 ≤ i → i ≤ 1 → R x (a+q*i))
    (hr : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → R (b-q*i) y) : R x y := by
  obtain ⟨t,ht⟩ := he
  have ht' : 5 ≤ t := le_of_mul_le_mul_left (by rw [← ht,mul_comm q]; exact hd) hq
  obtain ⟨i,j,hi,hu,hj,hv,ho,hs,hh⟩ := ends (h.base a ha) ht'
  have ha' : x ≤ a+q*i := by
    have := mul_nonneg hq.le hi; omega
  have hb' : q*(j-i) ≤ y-x := by
    have := mul_le_mul_of_nonneg_left (show j-i ≤ t by omega) hq.le; omega
  have h₁ : zoom R (a+q*i) q 0 1 := by
    simpa [zoom,mul_add,add_assoc] using hs
  have h₂ : zoom R (a+q*i) q (j-i-2) (j-i) := by
    unfold zoom
    rw [show a+q*i+q*(j-i-2) = a+q*(j-2) by ring, show a+q*i+q*(j-i) = a+q*j by ring]
    exact hh
  have h₃ := baton em hm (h.tower hq ha' hb') (by omega) ho h₁ h₂
  unfold zoom at h₃
  rw [show a+q*i+q*0 = a+q*i by ring,show a+q*i+q*(j-i) = a+q*j by ring] at h₃
  have h₄ := hr (t-j) (by omega) (by omega)
  rw [mul_sub,show b-(q*t-q*j) = a+q*j by omega] at h₄
  exact line.trans (hl i hi hu) (line.trans h₃ h₄)

private theorem start (hg : 0 < g) (he : g%2 = 0) (hp : x%2 ≠ y%2) :
    ∃ r : ℤ, 0 < r ∧ r ≤ 2*g ∧ r%2 = 1 ∧ 2*g ∣ y-g-(x+r) := by
  let r := (y-g-x-1)%(2*g)+1
  have hh : 0 < r ∧ r ≤ 2*g := by
    have := Int.emod_nonneg (y-g-x-1) (show 2*g ≠ 0 by omega)
    have := Int.emod_lt_of_pos (y-g-x-1) (show 0 < 2*g by omega)
    unfold r; omega
  have hv : 2*g ∣ y-g-(x+r) := by
    refine ⟨(y-g-x-1)/(2*g),?_⟩
    have := Int.emod_add_mul_ediv (y-g-x-1) (2*g)
    unfold r; omega
  refine ⟨r,hh.1,hh.2,?_,hv⟩
  have := dvd_trans (dvd_mul_right 2 g) hv
  omega

theorem arriving (w : Corridor R x H) (h : Deck R x y (2*g) M)
    (em : M = 2^n) (hm : 1000 ≤ M) (hxy : x < y) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : 4*g ≤ H)
    (hi : R x (x+1)) (hj : R (y-g) y) : R x y := by
  by_cases hu : y-x ≤ 4*H
  · exact w.right_one le_rfl hxy hu hp hi
  obtain ⟨r,hr,hr',ho,hd⟩ := start hg he hp
  refine h.link w.toLine em hm (by omega) (by omega) (by omega) (by omega) hd ?_ ?_
  · intro i h₁ h₂
    have ht : 2*g*i = 0 ∨ 2*g*i = 2*g := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp
    exact w.right_one le_rfl (by omega) (by omega) (by omega) hi
  · intro i h₁ h₂
    rw [show y-g-2*g*i = y-g*(1+2*i) by ring]
    apply w.left hxy.le hg (by omega) hj (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (show 1+2*i ≤ 7 by omega) hg.le
    omega

theorem leaving (w : Corridor R x H) (h : Deck R x y (2*g) M)
    (em : M = 2^n) (hm : 1000 ≤ M) (hxy : x < y) (hp : x%2 ≠ y%2)
    (hg : 0 < g) (he : g%2 = 0) (hb : 4*g ≤ H)
    (hi : R x (x+g)) (hj : R (y-1) y) : R x y := by
  by_cases hu : y-x ≤ 4*H
  · exact w.left_one le_rfl hxy hu hp hj
  obtain ⟨r,hr,hr',ho,hd⟩ := start (x := -y) (y := -x) hg he (by omega)
  rw [show -x-g-(-y+r) = y-r-(x+g) by omega] at hd
  refine h.link w.toLine em hm (by omega) (by omega) (by omega) (by omega) hd ?_ ?_
  · intro i h₁ h₂
    rw [show x+g+2*g*i = x+g*(1+2*i) by ring]
    apply w.right le_rfl hg (by omega) hi (by omega) (by omega)
    have := mul_le_mul_of_nonneg_left (show 1+2*i ≤ 3 by omega) hg.le
    omega
  · intro i h₁ h₂
    have hl := mul_nonneg (show 0 ≤ 2*g by omega) h₁
    have hu := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*g by omega)
    rw [show 2*g*i = 2*(g*i) by ring] at *
    exact w.left_one (by omega) (by omega) (by omega) (by omega) hj

end Erdos195.Direction.Relay
