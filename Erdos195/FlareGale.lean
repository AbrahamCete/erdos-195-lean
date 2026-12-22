import Erdos195.FlareRoot

/-! # Converting a logarithmically priced packet to an inward triple -/

namespace Erdos195.Flare
open Beacon Surge Tide

/-- An arbitrarily large dyadic divisor, with a prescribed saving on
the square of the *whole* step, not just its odd component. -/
def Gale (p : Ranking) : Prop :=
  ∀ a : ℕ → ℕ, Cheap a → ∀ (J : ℕ) (L : ℤ),
    ∃ (j : ℕ) (x d : ℤ), J ≤ j ∧ L ≤ x ∧ 0 < d ∧ (2:ℤ)^j ∣ d ∧
      2^(a j)*(d*d) ≤ x ∧ Desc p x d

variable {p : Ranking}

theorem Gale.root (h : Gale p) : Root p := by
  refine ⟨1,by decide,fun L => ?_⟩
  obtain ⟨_,x,d,_,hx,hd,_,hc,he⟩ := h (fun _ => 0) (by simp [Cheap]) 0 L
  exact ⟨x,d,hx,hd,by simpa using hc,he⟩

private theorem reserve {a : ℕ → ℕ} (h : Cheap a) : Cheap (fun j => j+80+a j) := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have h₂ := summable_geometric_two.mul_left 80
  apply ((h₁.add h₂).add h).congr
  intro j
  simp only [pow_one,Nat.cast_add,Nat.cast_ofNat,div_pow,one_pow]
  ring

private theorem paid {j u : ℕ} {x g : ℤ} (hg : 0 < g)
    (ht : 2^(j+80+u)*(2^(j+2)*g) ≤ x) :
    4*2^u*toll (2^(j+2)) (g+108) ≤ x := by
  have he := mul_le_mul_of_nonneg_left (show g+108 ≤ 109*g by omega)
    (by positivity : 0 ≤ (2:ℤ)^u*2^j*2^j)
  rw [pow_add _ (j+80) u, pow_add _ j 80,pow_add _ j 2] at ht
  unfold toll
  rw [pow_add _ j 2]
  linarith [show (0:ℤ) < 2^u*2^j*2^j*g by positivity]

theorem gale (hp : Function.Injective p) (h4 : TailFree p) (h : Burst p) : Gale p := by
  intro a ha J L
  obtain ⟨T,_,hf⟩ := guards h4
  obtain ⟨j,X,E,hj,hX,_,hE,_⟩ := h _ (reserve ha) J 0 (max 1 (max (2*T) (2*L)))
  have hs : 1 < E.card := lt_of_le_of_lt (one_le_pow₀ (by decide)) hE.size
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ E, ∃ y ∈ E, x < y := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
    rcases lt_or_gt_of_ne hxy with e|e
    · exact ⟨x,hx,y,hy,e⟩
    · exact ⟨y,hy,x,hx,e⟩
  have hl := (hE.window x hx).1
  obtain ⟨r,hr⟩ := hE.pinned
  let d : ℤ := 2^(j+2)
  have hd : 0 < d := by unfold d; positivity
  have hv : d ∣ y-x := dvd_trans (pow_dvd_pow _ (by omega : j+2 ≤ j+4+(j+80+a j)))
    (Int.modEq_iff_dvd.mp ((hr x hx).trans (hr y hy).symm))
  obtain ⟨g,hg⟩ := hv
  have hgp := pos_of_mul_pos_right (show 0 < d*g by omega) hd.le
  have hcost : 4*2^(a j)*toll d (g+108) ≤ x :=
    paid hgp ((show 2^(j+80+a j)*(d*g) ≤ X by rw [←hg]; exact hE.narrow _ hx _ hy).trans hl)
  have ht := le_mul_of_one_le_left (show 0 ≤ toll d (g+108) by unfold toll; positivity)
    (one_le_pow₀ (by decide : (1:ℤ) ≤ 2) (n := a j))
  rw [mul_assoc] at hcost
  have hdv : (2:ℤ)^j ∣ d := pow_dvd_pow _ (by omega : j ≤ j+2)
  rcases hE.direction with hr|hr
  · have hb : 4*toll d (g+108) ≤ x*x := le_trans (by omega : 4*toll d (g+108) ≤ x)
      (le_mul_of_one_le_right (by omega) (by omega))
    obtain ⟨i,t,hz,ht',hc,he⟩ := pair hp hd hgp (by omega) hb (fun z hz => hf _ (by omega))
      (hr _ hx) (by rw [show x+d*g=y by omega]; exact hr _ hy)
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℤ) ≤ 2^(a j))
    exact ⟨j,_,d*t,hj,by omega,mul_pos hd ht',dvd_mul_of_dvd_left hdv t,by omega,he⟩
  · have hc : d*d ≤ toll d (g+108) := by
      unfold toll
      have := le_mul_of_one_le_right (mul_self_nonneg d) (show 1 ≤ g+108 by omega)
      have := mul_self_nonneg d
      omega
    have := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℤ) ≤ 2^(a j))
    exact ⟨j,x,d,hj,by omega,hd,hdv,by omega,hr x hx⟩

/-- This upgrade of the storm alternative requires four-freeness. -/
theorem storm (hp : Function.Injective p) (h4 : TailFree p) (h : Storm p) : Root p := by
  obtain ⟨k,r,h|h⟩ := h
  · exact (persistent (zoom_inj hp _ _) (h4.sub _ _) h).lift
  · exact (gale (zoom_inj hp _ _) (h4.sub _ _) h).root.lift

end Erdos195.Flare
