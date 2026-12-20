import Erdos195.Rigidity

/-!
# Every admissible clock has a large terminal cell

A tied split contains a whole residue class, by the copying rule.
If all ties were too deep, one could avoid one residue at every
successive height and go beyond the finite ceiling.
-/

namespace Erdos195.Thin.Plan

open Island Ray

variable (p : Plan) {i k h : ℕ} {a b : ℤ}

theorem cell (s : Split k a b) (he : p.H i a = p.H i b) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 2^k ∧ ∀ z : ℤ, p.H i (2^k*z+r) = p.H i a := by
  obtain ⟨r,x,y,hr,hr',hd,rfl,rfl⟩ := s
  refine ⟨r,hr,hr',?_⟩
  intro z
  have t : Split k (2^k*x+r) (2^k*y+r) := ⟨r,x,y,hr,hr',hd,rfl,rfl⟩
  by_cases hx : x%2 = z%2
  · exact (p.copies t.symm he.symm ⟨r,y,z,hr,hr',by omega,rfl,rfl⟩).symm.trans he.symm
  · exact (p.copies t he ⟨r,x,z,hr,hr',hx,rfl,rfl⟩).symm

theorem rich (i : ℕ) :
    ∃ (k : ℕ) (a b : ℤ), Split k a b ∧ p.H i a = p.H i b ∧ k < p.H i a := by
  by_contra! h
  have skip (m : ℕ) :
      ∃ r : ℤ, 0 ≤ r ∧ r < 2^m ∧ ∀ x : ℤ, m < p.H i (2^m*x+r) := by
    induction m with
    | zero =>
      exact ⟨0,le_rfl,by simp,fun x => lt_of_le_of_lt (Nat.zero_le _) (p.bounds _ _).1⟩
    | succ m ih =>
      obtain ⟨r,hr,hr',ha⟩ := ih
      rw [pow_succ]
      by_cases good : ∀ x : ℤ, m+1 < p.H i (2^m*(2*x)+r)
      · exact ⟨r,hr,by omega,by simpa only [mul_assoc] using good⟩
      push Not at good
      obtain ⟨x,hx⟩ := good
      refine ⟨2^m+r,by omega,by omega,?_⟩
      intro y
      rw [show (2:ℤ)^m*2*y+(2^m+r) = 2^m*(2*y+1)+r by ring]
      have hs : Split m (2^m*(2*x)+r) (2^m*(2*y+1)+r) :=
        ⟨r,_,_,hr,hr',by omega,rfl,rfl⟩
      have := ha (2*x)
      have := ha (2*y+1)
      have := h m _ _ hs
      omega
  obtain ⟨r,_,_,hh⟩ := skip (p.clock i).cost
  exact (hh 0).not_ge (p.bounds _ _).2

/-- A rectangle in every cell whose splitting depth is at most its
height. Both horizontal and vertical parameters have room to vary.
The second coordinate is also kept far from the origin. -/
theorem rectangle (s : Split k a b) (he : p.H i a = p.H i b)
    (hh : p.H i a = h) (hk : k ≤ h) :
    ∃ A B : ℤ, ∀ u v : ℕ, u ≤ i → v ≤ i →
      let X := A + (u:ℤ)*(2*2^k)
      let Y := B + (v:ℤ)*(2*2^k)
      Pair p i X Y ∧ 2^h+1 ≤ Y ∧ p.H i X = h := by
  let q := (2:ℤ)^k
  let V := (scale h:ℤ)
  let W := (2:ℤ)^(16*h-1)
  have hc := p.bounds i a
  have hK := p.tied_depth s he
  have hbig := p.big i
  have hq : (p.K i:ℤ) < q := by
    have := Nat.lt_two_pow_self (n := k)
    unfold q
    exact_mod_cast (show p.K i < 2^k by omega)
  have hW : W+W = V := by
    have hl : 16*h-1+1 = 16*h := by omega
    unfold V W scale
    rw [← mul_two,← pow_succ,hl]
    simp
  have hm : 4*2^h*q ≤ W := by
    rw [show 4*(2:ℤ)^h*q = 2^(2+h+k) by unfold q; rw [pow_add,pow_add _ 2 h]; norm_num]
    exact pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega)
  have hw : (2:ℤ)^h+1 ≤ W := by
    have hp : (0:ℤ) < 2^h := by positivity
    have : 4*2^h ≤ 4*2^h*q := le_mul_of_one_le_right (by positivity) (by omega)
    omega
  have small (z : ℕ) (hz : z ≤ i) : z*(2*q)+2*q ≤ W := by
    have h' : (z:ℤ)+1 ≤ 2^h := by
      have := Nat.lt_two_pow_self (n := h)
      exact_mod_cast (show z+1 ≤ 2^h by omega)
    calc
      _ = 2*(z+1:ℤ)*q := by ring
      _ ≤ 4*2^h*q := mul_le_mul_of_nonneg_right (by omega) (by omega)
      _ ≤ _ := hm
  obtain ⟨r,hr,hr',agree⟩ := p.cell s he
  let f := bit (p.e i) k r
  have hf : f = 0 ∨ f = 1 := bit_cases _ _ _
  have hv : 2*q ∣ W := by
    rw [show 2*q = 2^(k+1) by unfold q; rw [pow_succ,mul_comm]]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨d,hd⟩ := hv
  refine ⟨15*V+q*(1-f)+r,W+q*f+r,?_⟩
  intro u v hu hv
  dsimp only
  let X := 15*V+q*(1-f)+r+(u:ℤ)*(2*q)
  let Y := W+q*f+r+(v:ℤ)*(2*q)
  have hx : X = q*(60*d+1-f+2*u)+r := by unfold X; rw [← hW,hd]; ring
  have hy : Y = q*(2*d+f+2*v)+r := by unfold Y; rw [hd]; ring
  have hX : p.H i X = h := hx ▸ (agree _).trans hh
  have hY : p.H i Y = h := hy ▸ (agree _).trans hh
  have h₁ : 15*V ≤ X ∧ X ≤ 16*V ∧ W ≤ Y ∧ Y ≤ V := by
    have := small u hu
    have := small v hv
    have h₁ : 0 ≤ (u:ℤ)*(2*q) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ (v:ℤ)*(2*q) := mul_nonneg (by omega) (by omega)
    change r < q at hr'
    unfold X Y
    rcases hf with hf | hf <;> rw [hf] <;> norm_num <;> omega
  have h₂ : (p.V i X:ℤ) = V := by unfold Plan.V; rw [hX]
  change Pair p i X Y ∧ 2^h + 1 ≤ Y ∧ p.H i X = h
  refine ⟨⟨hX.trans hY.symm,by omega,?_,?_⟩,by omega,hX⟩
  · have := small u hu
    have : 0 ≤ (u:ℤ)*(2*q) := mul_nonneg (by omega) (by omega)
    omega
  · rw [hy,hx]
    apply (code_split _ k r (a := 2*d+f+2*v) (b := 60*d+1-f+2*u) (by omega)).mpr
    change (2*d+f+2*v)%2 = f
    omega

theorem rich_grid (p : Plan) (i : ℕ) :
    ∃ A B P : ℤ, 0 < P ∧ ∀ u v : ℕ, u ≤ i → v ≤ i →
      Pair p i (A+u*P) (B+v*P) := by
  obtain ⟨k,x,y,s,he,hk⟩ := p.rich i
  obtain ⟨A,B,h⟩ := p.rectangle s he rfl hk.le
  exact ⟨A,B,2*2^k,by positivity,fun u v hu hv => (h u v hu hv).1⟩

end Erdos195.Thin.Plan
