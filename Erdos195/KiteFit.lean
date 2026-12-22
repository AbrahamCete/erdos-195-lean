import Erdos195.KitePrice

/-! # Round within a prescribed ternary class without overshooting the bill -/

namespace Erdos195.Kite

/-- The anchor indexed by a digit, in shifted coordinates. On the upper
side the opposite clock is based at −1 rather than 0. -/
def bill (σ e : ℤ) := if σ = 1 then 2*e+1 else 2*e

def trim (σ P w r e : ℤ) := w-4*σ*e-3*P*bill σ r

/-- Solve w ≈ 4σe + 3P bill(σ,f) for f ≡ r mod 3. -/
def fit (σ P w r e : ℤ) :=
  r+3*(trim σ P w r e/(18*P)+(if σ = 1 then 0 else 1))

def Limit (S D w : ℤ) := 9*D ≤ w ∧ w ≤ 10*S*D

variable {σ S T D G E P w r e f : ℤ}

theorem fit_residue : (fit σ P w r e)%3 = r%3 := by unfold fit;omega

theorem fit_error (s : Side σ) (p : 3 ≤ P) :
    0 ≤ σ*trim σ P w (fit σ P w r e) e ∧
    σ*trim σ P w (fit σ P w r e) e ≤ 18*P := by
  let a := trim σ P w r e
  have l := Int.ediv_mul_le a (show 18*P ≠ 0 by omega)
  have u := Int.lt_ediv_add_one_mul_self a (show 0 < 18*P by omega)
  have b : trim σ P w (fit σ P w r e) e =
      a - (a/(18*P)+(if σ = 1 then 0 else 1))*(18*P) := by
    rcases s with rfl|rfl <;> simp [fit,a,trim,bill] <;> ring
  rw [b]
  rcases s with rfl|rfl <;> norm_num <;> constructor <;> nlinarith only [p,l,u]

theorem fit_down (p : 3 ≤ P) (h : e ≤ f) :
    fit 1 P w r f ≤ fit 1 P w r e := by
  have := Int.ediv_le_ediv (show 0 < 18*P by omega)
    (show trim 1 P w r f ≤ trim 1 P w r e by unfold trim;omega)
  unfold fit
  omega

theorem fit_up (p : 3 ≤ P) (h : e ≤ f) :
    fit (-1) P w r e ≤ fit (-1) P w r f := by
  have := Int.ediv_le_ediv (show 0 < 18*P by omega)
    (show trim (-1) P w r e ≤ trim (-1) P w r f by unfold trim;omega)
  unfold fit
  omega

theorem Price.clip (p : Price S T D G E P) (s : Side σ)
    (u : Limit S D w) (a : E ≤ e) (b : e ≤ 1000*S*E)
    (r : ℤ) : E ≤ fit σ P w r e ∧ fit σ P w r e ≤ 1000*S*E := by
  let f := fit σ P w r e
  have c := fit_error (w:=w) (r:=r) (e:=e) s p.pos
  have o : -18*P ≤ trim σ P w f e ∧ trim σ P w f e ≤ 18*P := by
    dsimp [f]
    rcases s with rfl|rfl <;> omega
  have lo : 2*f ≤ bill σ f := by unfold bill;split <;> omega
  have hi : bill σ f ≤ 2*f+1 := by unfold bill;split <;> omega
  have d := p.limit.2.2
  have l := p.low
  have t := p.funds.2
  have g : 0 < P := by have := p.pos;omega
  have k : -4*D ≤ 4*σ*e ∧ 4*σ*e ≤ 4*D := by rcases s with rfl|rfl <;> omega
  unfold trim at o
  obtain ⟨hl,hu⟩ := u
  change E ≤ f ∧ f ≤ 1000*S*E
  constructor
  · have c : P ≤ E*P := by nlinarith
    by_contra! h
    have i := mul_le_mul_of_nonneg_left (show bill σ f ≤ 2*E by omega) g.le
    nlinarith only [o.2,k.2,l,hl,i,c,g]
  have z := p.size
  have i := mul_le_mul_of_nonneg_left lo g.le
  have j := mul_le_mul_of_nonneg_left p.high (show 0 ≤ S by omega)
  have y := mul_le_mul_of_nonneg_right (show 10 ≤ S by omega) (show 0 ≤ D by have := p.funds.1;omega)
  have m : P ≤ D := by nlinarith
  by_contra! h
  have v := mul_lt_mul_of_pos_right h g
  nlinarith only [o.1,k.1,hu,j,i,m,v,y,g]

end Erdos195.Kite
