import Erdos195.FibreClosure

/-!
# A persistent preference and a temporary high-bit reversal

The preferred bit is the one different from its immediate predecessor
(use a virtual 0 below the units bit). At each fixed signed integer
all sufficiently high preferences are therefore lost. More general
preferences with this property are allowed.
-/

namespace Erdos195

namespace Ray.Split

variable {a b : ℤ} {k : ℕ}

theorem bit_fast (s : Split k a b) {e : Preference} (hc : code e a < code e b) :
    key e a k = false := by
  obtain ⟨r,u,v,_,_,hp,rfl,rfl⟩ := s
  rw [code_split _ _ _ hp] at hc
  simp [key_at,hc]

theorem doubled (s : Split k a b) : Split (k+1) a (2*b-a) := by
  obtain ⟨r,u,v,hr,hr',hp,rfl,rfl⟩ := s
  let t := u % 2
  have ht : 0 ≤ t ∧ t ≤ 1 := by unfold t; omega
  have h : (2:ℤ)^k * t = 0 ∨ (2:ℤ)^k * t = 2^k := by
    rcases (show t = 0 ∨ t = 1 by omega) with he | he <;> simp [he]
  refine ⟨2^k*t+r,u/2,v-u/2-t,by omega,by rw [pow_succ]; omega,by unfold t; omega,?_,?_⟩
  all_goals
    rw [pow_succ, show (2:ℤ)^k*u = 2^k*(2*(u/2)+t) by
      exact congrArg ((2:ℤ)^k * ·) (show u = 2*(u/2)+t by unfold t; omega)]
    ring

theorem signed_iff : Split k a b ↔ ∃ q : ℤ, q % 2 = 1 ∧ b-a = 2^k*q := by
  constructor
  · rintro ⟨r,u,v,_,_,hp,rfl,rfl⟩
    exact ⟨v-u,by omega,by ring⟩
  · rintro ⟨q,hq,he⟩
    have hu := Int.emod_add_mul_ediv a (2^k)
    exact ⟨a%2^k,a/2^k,a/2^k+q,Int.emod_nonneg _ (by positivity),
      Int.emod_lt_of_pos _ (by positivity),by omega,by rw [add_comm]; exact hu.symm,
      by rw [mul_add]; omega⟩

end Ray.Split

namespace Fibre

open Ray

def zig : Preference := fun k r => if 2*r < 2^k then 1 else 0

def Slow (e : Preference) (M K : ℕ) : Prop :=
  ∀ x : ℤ, x.natAbs ≤ M → ∀ k ≥ K, key e x k = true

structure Fading (e : Preference) : Prop where
  root : Slow e 0 0
  fade : ∀ M, ∃ K, 2*M < 2^K ∧ Slow e M K

theorem zig_slow {M K : ℕ} (hd : 2*M < 2^K) : Slow zig M K := by
  intro x hx k hk
  have ht : 2*(M:ℤ) < 2^k := by
    exact_mod_cast hd.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [key,decide_eq_true_eq]
  unfold zig
  rcases le_or_gt 0 x with hp | hn
  · rw [Int.ediv_eq_zero_of_lt hp (by omega),Int.emod_eq_of_lt hp (by omega),
        ite_eq_left (by omega)]
    decide
  · have hh := Int.ediv_eq_neg_one_of_neg_of_le hn (by omega : -x ≤ 2^k)
    have he := Int.emod_add_mul_ediv x (2^k)
    rw [hh,mul_neg_one] at he
    rw [hh,ite_eq_right (by omega)]
    decide

theorem zig_fading : Fading zig :=
  ⟨zig_slow (by decide),fun M => ⟨2*M,Nat.lt_two_pow_self,zig_slow Nat.lt_two_pow_self⟩⟩

def turn (e : Preference) (K : ℕ) : Preference := fun k r =>
  if k < K then e k r else 1 - e k r

variable {a b : ℤ} {M k K : ℕ} {e : Preference}

theorem turn_low (s : Split k a b) (hk : k < K) :
    code (turn e K) a < code (turn e K) b ↔ code e a < code e b :=
  s.congr (by funext r; simp [turn,hk])

theorem turn_high (s : Split k a b) (hk : K ≤ k) :
    code (turn e K) a < code (turn e K) b ↔ code e b < code e a :=
  ⟨s.turn (by intro r; simp [turn,not_lt.mpr hk]),s.symm.turn (by intro r; simp [turn,not_lt.mpr hk])⟩

theorem turn_old (s : Split k a b) (hk : K ≤ k) (h : Slow e M K) (ha : a.natAbs ≤ M) :
    code (turn e K) a < code (turn e K) b := by
  apply (turn_high s hk).mpr
  exact (code_cases s.ne e).resolve_left (fun ht => by
    have hf := s.bit_fast ht
    rw [h a ha k hk] at hf
    contradiction)

end Fibre
end Erdos195
