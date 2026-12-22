import Erdos195.RillBridge

/-! # Tuning the transport exponent with a fixed list of odd factors -/

namespace Erdos195.Rill

/-- Once K is specified the alphabet, growth ratio and all costs
are independent of the order and of the physical scale. -/
structure Setup (K : ℕ) where
  J : ℕ
  Q : ℕ
  R : ℕ
  S : ℕ
  Z : ℤ
  pl : Plan J Q R S Z
  big : 10^6 ≤ Z
  grow : 6 ≤ S
  rate : Q^(4*K) ≤ S^(2*K+1)

private theorem small {c : ℕ} (hc : 1 ≤ c) :
    (16*c*c+1)^2 ≤ 2^(16*c) := by
  have hh : c ≤ 2^c := Nat.lt_two_pow_self.le
  have hs : 16*c*c+1 ≤ 2^(8*c) := calc
    _ ≤ 32*c*c := by nlinarith
    _ ≤ 32*2^c*2^c := by gcongr
    _ = 2^(5+c+c) := by rw [pow_add,pow_add];norm_num
    _ ≤ 2^(8*c) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2^(8*c))^2 := by gcongr
    _ = _ := by rw [←pow_mul,show 8*c*2=16*c by omega]

private def make (K b J : ℕ) (hb : 32 ≤ b) (he : J=b*(2*K+2))
    (hw : (J+1)^2 ≤ 2^b) : Setup K := by
  let Q : ℕ := 2^J
  let R : ℕ := 2^b
  let S : ℕ := 2^(2*(J-b))
  let Z := 10^6*(Q:ℤ)^4
  have hJ : 2*b ≤ J := by nlinarith
  have hh : (Q:ℤ) ≤ (Q:ℤ)^4 := by
    have := (show 1 ≤ (Q:ℤ) by unfold Q; exact_mod_cast one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
    simpa only [pow_one] using pow_le_pow_right₀ this (by decide : 1 ≤ (4:ℕ))
  have hq : (1:ℤ) ≤ Q := by
    unfold Q;exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := J))
  refine ⟨J,Q,R,S,Z,⟨⟨?_,?_,?_⟩,rfl,hw,?_,?_⟩,?_,?_,?_⟩
  · exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ b)
  · unfold R Q;rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold Q R S
    rw [←pow_add,←pow_add,←pow_add,show 2*(J-b)+(b+b)=J+J by omega]
  · have eq : (2:ℤ)^J=Q := by simp [Q]
    unfold Z;omega
  · unfold Z;omega
  · unfold Z;omega
  · exact (by decide : 6 ≤ (2:ℕ)^3).trans
      (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ 2*(J-b)))
  · unfold Q S
    rw [←pow_mul,←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have h₁ : J-b = b*(2*K+1) := by
      rw [he]
      rw [show b*(2*K+2)=b*(2*K+1)+b by ring];omega
    rw [h₁]
    rw [he]
    nlinarith

/-- In a block of J digits there are at most (J+1)² paid lanes.
Choose b with this polynomial cost below 2^b and b/J = 1/(2K+2). -/
def setup (K : ℕ) : Setup K :=
  make K (16*(2*K+2)) _ (by omega) rfl (small (by omega))

end Erdos195.Rill
