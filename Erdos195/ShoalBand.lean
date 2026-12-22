import Erdos195.ShoalTrade

/-! # A divergent mass of inward triples with a power saving in the step -/

namespace Erdos195.Shoal
open Tide

def band (p : Ranking) (c d : ℕ) (r D z : ℤ) (L N : ℕ) : Pattern := fun j y =>
  let x := r+D*y
  let t := D*(z*2^j)
  0 < x*z ∧ ((L:ℤ)*|t|)^(c+d) ≤ |x|^c ∧ N ≤ p (x+2*t) ∧ Desc p x t

def Broad (p : Ranking) (c d m : ℕ) (r D z : ℤ) :=
  ∀ L N, Wide c d m (band p c d r D z L N)

def Gulf (p : Ranking) (c d m : ℕ) (r D z : ℤ) :=
  ∀ (a : ℤ) (i : ℕ), D ∣ a-r → Broad p c d m a (D*2^i) z

variable {c d m J Q R A : ℕ} {p : Ranking} {r D z : ℤ}

private theorem bound (s : Power c d m J Q R A) {L j : ℕ} {P X : ℤ}
    (hp : 1 ≤ P) (hx : ((L:ℤ)+1)^2*P*2^(J*d)*aperture J (boost R A) j*(P*2^j) ≤ |X|) :
    ((L:ℤ)*(P*2^j))^(c+d) ≤ |X|^c := by
  have hd := s.less
  have h₁ : (L:ℤ)^(c+d) ≤ (((L:ℤ)+1)^2)^c := by
    rw [←pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show (L:ℤ) ≤ L+1 by omega) _).trans
      (pow_le_pow_right₀ (by omega) (by omega))
  have h₂ : (P*2^j)^d ≤ (P*(2^(J*d)*(aperture J (boost R A) j:ℤ)))^c := by
    rw [mul_pow,mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hp hd.le) (s.clearance j) (by positivity) (by positivity)
  calc
    _ = (L:ℤ)^(c+d)*(P*2^j)^d*(P*2^j)^c := by
      rw [mul_pow,mul_assoc ((L:ℤ)^_),←pow_add,Nat.add_comm d c]
    _ ≤ (((L:ℤ)+1)^2)^c*(P*(2^(J*d)*(aperture J (boost R A) j:ℤ)))^c*(P*2^j)^c :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [←mul_pow,←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (le_trans (by apply le_of_eq;ring) hx) _

theorem Fleet.broad (t : Fleet p (tariff R A J) (aperture J (boost R A)) r D z)
    (s : Power c d m J Q R A) (hD : 0 < D) (hz : z%2 = 1) : Broad p c d m r D z := by
  intro L N
  let P := D*|z|
  have hp : (1:ℤ) ≤ P :=
    one_le_mul_of_one_le_of_one_le hD (by rw [abs_eq_max_neg];omega)
  apply s.wide
  apply (t ((L+1)^2*P.toNat*2^(J*d)) N).mono
  rintro j y ⟨hy,hx,ht,hb⟩
  have he : |D*(z*2^j)| = P*2^j := by
    rw [abs_mul,abs_of_pos hD,abs_mul,abs_of_pos (by positivity : 0 < (2:ℤ)^j),mul_assoc]
  refine ⟨hy,?_,ht,hb⟩
  rw [he] at hx ⊢
  push_cast at hx
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ P)] at hx
  exact bound s hp hx

theorem powers (c d m : ℕ) (hd : d < c) (hm : 2 ≤ m) :
    ∃ C : ℤ, 0 < C ∧ ∀ p : Ranking, Function.Injective p → FourFree p →
    ∀ r D : ℤ, 0 < D →
    (∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ Broad p c d m r D z) ∧
    ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ D ∣ a-r ∧ Gulf p c d m a (D*2^i) z := by
  obtain ⟨J,Q,R,A,s⟩ := power_setup hd hm
  obtain ⟨b,h,⟨v⟩⟩ := s.road.mint
  refine ⟨2^h,by positivity,?_⟩
  intro p hp h4 r D hD
  obtain ⟨z,hz,ho,ht⟩ := v.lattice s.slow hp h4 r D hD
  obtain ⟨y,a,i,hy,hy',ha,hp'⟩ := v.cylinder s.slow hp h4 r D hD
  exact ⟨⟨z,hz,ho,ht.broad s hD ho⟩,y,a,i,hy,hy',ha,fun r k hr =>
    (hp' r k hr).broad s (by positivity) hy'⟩

end Erdos195.Shoal
