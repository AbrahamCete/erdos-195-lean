import Erdos195.Fine
import Erdos195.Binary

/-!
# A finite menu of odd parts for inward triples

The menu size depends only on the relative aperture. It is the same
for every ranking, origin, grid spacing, and starting time.
-/

namespace Erdos195.Inward

theorem ThinStep.odd {C t : ℤ} (h : ThinStep C t) (hn : t ≠ 0) :
    ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ ∃ k : ℕ, t = 2^k*z := by
  obtain ⟨i,u,hu,rfl⟩ := h
  have he : u ≠ 0 := by intro h; rw [h,mul_zero] at hn; contradiction
  obtain ⟨k,r,a,b,_,_,hp,ha,hb⟩ := first_split u 0 he
  have hg : u = 2^k*(a-b) := by rw [mul_sub]; omega
  have hm : |a-b| ≤ |u| := by
    have hk : 1 ≤ (2:ℤ)^k := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
    rcases le_total b a with h|h
    · have := le_mul_of_one_le_left (show 0 ≤ a-b by omega) hk
      rw [abs_of_nonneg (by omega : 0 ≤ a-b)]
      exact this.trans (hg ▸ le_abs_self u)
    · have := le_mul_of_one_le_left (show 0 ≤ -(a-b) by omega) hk
      rw [mul_neg] at this
      rw [abs_of_nonpos (by omega : a-b ≤ 0)]
      exact this.trans (by rw [← hg]; exact neg_le_abs _)
  exact ⟨a-b,hm.trans hu,by omega,i+k,by rw [pow_add,mul_assoc,← hg]⟩

theorem recur {C : ℤ} {P : ℤ → ℕ → Prop}
    (h : ∀ i, ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ P z i) :
    ∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ ∀ m : ℕ, ∃ i : ℕ, m ≤ i ∧ P z i := by
  classical
  by_contra hn
  push Not at hn
  have limits : ∀ z, ∃ m, |z| ≤ C → z%2 = 1 → ∀ i, m ≤ i → ¬P z i := by
    intro z
    by_cases hz : |z| ≤ C ∧ z%2 = 1
    · obtain ⟨m,hm⟩ := hn z hz.1 hz.2
      exact ⟨m,fun _ _ => hm⟩
    exact ⟨0,fun h₁ h₂ => (hz ⟨h₁,h₂⟩).elim⟩
  choose b hb using limits
  let S := Finset.Icc (-C) C
  obtain ⟨z,hz,hp,hq⟩ := h (S.sup b)
  exact hb z hz hp _ (Finset.le_sup (f := b) (Finset.mem_Icc.mpr (abs_le.mp hz))) hq

theorem load_min (w : ℕ) : 12 ≤ View.load w := by
  have hh := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 4 ≤ w+(w+10)+1 by omega)
  rw [show (2:ℤ)^4 = 16 by decide] at hh
  unfold View.load
  omega

theorem width_pos {K : ℕ} {L : ℤ} (hl : 0 ≤ L) : 0 < width K L := by
  have := span_min K
  unfold width
  positivity

theorem narrow (K : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ {p : Ranking}, Function.Injective p → FourFree p →
    ∀ r d : ℤ, 0 < d → ∀ B n : ℕ, ∃ x t : ℤ,
      d ∣ x-r ∧ ThinStep C t ∧
      ((0 < t ∧ (B:ℤ) < x ∧ 2*(K:ℤ)*(d*t) ≤ x) ∨
       (t < 0 ∧ x < -(B:ℤ) ∧ x ≤ 2*(K:ℤ)*(d*t))) ∧
      n ≤ p (x+2*(d*t)) ∧ p (x+2*(d*t)) < p (x+d*t) ∧ p (x+d*t) < p x := by
  obtain ⟨w,hw⟩ := View.charge_exists (4*K+1)
  have hl := load_min w
  refine ⟨width (4*K+1) (View.load w),width_pos (by omega),?_⟩
  intro p hp h r d hd B n
  obtain ⟨L,hr⟩ := radius hp n
  let V : ℤ := B+L+1
  by_contra hn
  refine View.impossible_with hw {
    p := fun i => p (r+d*i)
    inj := affine_inj hp r hd.ne'
    free := affine_fourFree h r d
    u := fun i => r+d*i
    d := d
    step := hd
    add := fun _ _ => by ring
    V := V
    pos := by unfold V; omega
    limit := View.load w
    select := Or.inr ⟨by omega,hl⟩
    ban := ?_ } (Or.inr le_rfl)
  intro a t hz h₁ h₂
  have he : View.load w ≠ 0 := by omega
  simp only [Zone,Test,he,ite_false] at hz
  rw [show r+d*(a+2*t) = r+d*a+2*(d*t) by ring] at hz h₁
  rw [show r+d*(a+t) = r+d*a+d*t by ring] at h₁ h₂
  rw [show ((4*K+1:ℕ):ℤ)*(r+d*a+2*(d*t)-(r+d*a)) = 4*(2*(K:ℤ)*(d*t))+2*(d*t) by
    push_cast; ring] at hz
  apply hn
  refine ⟨r+d*a,t,⟨a,by ring⟩,hz.elim (fun h => h.2.2.2) (fun h => h.2.2.2),
    ?_,hr _ ?_,h₁,h₂⟩
  · unfold V at hz
    rcases hz with h'|h'
    · have := mul_pos hd h'.1
      exact Or.inl ⟨h'.1,by omega,by omega⟩
    · have := mul_neg_of_pos_of_neg hd h'.1
      exact Or.inr ⟨h'.1,by omega,by omega⟩
  · unfold V at hz
    rcases hz with h' | h'
    · have := mul_pos hd h'.1
      omega
    · have := mul_neg_of_pos_of_neg hd h'.1
      omega

end Erdos195.Inward
