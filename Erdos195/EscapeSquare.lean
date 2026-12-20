import Erdos195.EscapeRoll

/-! # Activating all fixed grids via square-root windows on one ray -/

namespace Erdos195.Escape

open Direction

/-- No one constant provides arbitrarily distant inward triples
whose step is at most that constant times the square root of the start. -/
def Calm (p : Ranking) : Prop :=
  ∀ C : ℕ, ∃ V : ℤ, ∀ x t : ℤ, V ≤ x → 0 < t → t*t ≤ (C:ℤ)*x →
    p (x+2*t) < p (x+t) → p (x+t) < p x → False

variable {p : Ranking} {x V : ℤ}

private theorem length (hx : 1 ≤ x) :
    ∃ n : ℕ, 2*x ≤ 2^n*2^n ∧ 2^n*2^n ≤ 8*x := by
  let k := Nat.log 2 (2*x).toNat
  have h₁ : (2:ℤ)^k ≤ (↑(2*x).toNat:ℤ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show (2*x).toNat ≠ 0 by omega)
  have h₂ : (↑(2*x).toNat:ℤ) < 2^(k+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*x).toNat
  let n := k/2+1
  have hi := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show k+1 ≤ n+n by unfold n; omega)
  have hu := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show n+n ≤ k+2 by unfold n; omega)
  rw [pow_add (2:ℤ) k 2,show (2:ℤ)^2 = 4 by decide] at hu
  refine ⟨n,?_⟩
  rw [← pow_add]
  omega

private theorem patch_size {M : ℤ} (hx : 10^20 ≤ x) (hM : 0 < M) (hu : M*M ≤ 8*x) :
    112000000*M ≤ x := by
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h hM
  rw [mul_assoc (112000000:ℤ)] at hh
  have h₁ := mul_le_mul_of_nonneg_left hu (by decide : (0:ℤ) ≤ 112000000)
  have h₂ : 896000000 < M := by omega
  have h₃ := mul_lt_mul_of_pos_left h₂ (by omega : 0 < x)
  omega

private theorem square_gate (hp : Function.Injective p)
    (hu : ∀ a t : ℤ, V ≤ a → 0 < t → p a < p (a+t) → p (a+t) < p (a+2*t) →
      p (a+2*t) < p (a+3*t) → False)
    (hd : ∀ a t : ℤ, V ≤ a → 0 < t → t*t ≤ 10^20*a →
      p (a+2*t) < p (a+t) → p (a+t) < p a → False)
    (hx : 10^20 ≤ x) (hv : 2*V ≤ x) : Gate p x := by
  obtain ⟨n,hn,hm⟩ := length (show 1 ≤ x by omega)
  let M : ℤ := 2^n
  have hg : 0 < M := by unfold M; positivity
  have hh := patch_size hx hg hm
  have hc : Corridor (R p) x (1000*M) := by
    refine ⟨line hp,by omega,fun z hz => ⟨line hp,?_,?_⟩⟩
    · intro a t ha ht hb
      have hb' : t ≤ 56000000*M := by omega
      have he := mul_self_le_mul_self ht.le hb'
      rw [show 56000000*M*(56000000*M) = 3136000000000000*(M*M) by ring] at he
      change M*M ≤ 8*x at hm
      exact hd a t (by omega) ht (by omega)
    · intro a t ha ht _
      exact hu a t (by omega) ht
  have hf (g : ℤ) (h : g ≤ 16) : 2*g*2^n ≤ 1000*M :=
    mul_le_mul_of_nonneg_right (by omega) hg.le
  refine ⟨⟨_,by omega,hc⟩,?_,?_⟩
  · intro y g hy hz he ht hg' h hi hj
    exact hc.arriving le_rfl hy (by omega) he ht hg' (hf g h) hi hj
  · intro y g hy hz he ht hg' h hi hj
    exact hc.leaving le_rfl hy (by omega) he ht hg' (hf g h) hi hj

theorem Calm.road (hs : Calm p) (hp : Function.Injective p) (h : Up p) :
    Road p := by
  refine ⟨hp,h,fun k r => ?_⟩
  let d : ℤ := 2^k
  have h₁ : 1 ≤ d := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
  have h₂ : 0 < d := by omega
  obtain ⟨V,hV⟩ := hs (2*10^20*2^k*2^k)
  let A := max 1 (max (2*V) (-2*r))
  have axis (a : ℤ) (ha : A ≤ a) : V ≤ d*a+r ∧ a ≤ 2*(d*a+r) ∧ 0 ≤ d*a+r := by
    unfold A at ha
    have := le_mul_of_one_le_left (show 0 ≤ a by omega) h₁
    omega
  refine ⟨max (10^20) (2*A),fun x hx =>
    square_gate (V := A) (zoom_inj hp k r) ?_ ?_ (by omega) (by omega)⟩
  · intro a t ha ht
    change p (d*a+r) < p (d*(a+t)+r) → p (d*(a+t)+r) < p (d*(a+2*t)+r) →
      p (d*(a+2*t)+r) < p (d*(a+3*t)+r) → False
    rw [show d*(a+t)+r = d*a+r+d*t by ring,
        show d*(a+2*t)+r = d*a+r+2*(d*t) by ring,
        show d*(a+3*t)+r = d*a+r+3*(d*t) by ring]
    exact h _ _ (axis a ha).2.2 (mul_pos h₂ ht)
  · intro a t ha ht hu
    change p (d*(a+2*t)+r) < p (d*(a+t)+r) → p (d*(a+t)+r) < p (d*a+r) → False
    rw [show d*(a+t)+r = d*a+r+d*t by ring,
        show d*(a+2*t)+r = d*a+r+2*(d*t) by ring]
    refine hV _ _ (axis a ha).1 (mul_pos h₂ ht) ?_
    push_cast
    change d*t*(d*t) ≤ 2*10^20*d*d*(d*a+r)
    rw [show d*t*(d*t) = d*d*(t*t) by ring,
        show 2*10^20*d*d*(d*a+r) = d*d*(10^20*(2*(d*a+r))) by ring]
    exact mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (axis a ha).2.1 (by positivity))) (by positivity)

end Erdos195.Escape
