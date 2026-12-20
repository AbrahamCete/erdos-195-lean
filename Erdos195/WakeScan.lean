import Erdos195.WakeDeadline

/-!
# Windows of exponents with independent early-time tests

A scan may choose the worst octave in each interval. The look-ahead
depth `d` is the only cost of overlap; there is no factor for the
number of choices available in the interval.
-/

namespace Erdos195.Wake
open Tide Finset

noncomputable section

/-- Fraction of the octave `[2^(k+1),2^(k+2))` seen by time `2^u`. -/
def early (p : Ranking) (k u : ℕ) := Outward.density p (2^u) (2^k)

def Slice (v k : ℕ → ℕ) (N : ℕ) :=
  ∀ i < N, v i ≤ k i ∧ k i < v (i+1)

variable {v k g : ℕ → ℕ} {p : Ranking} {s N b : ℕ}

private theorem leap (hg : Monotone g) (ht : ∀ i, g (v i) ≤ v (i+1))
    (i j x : ℕ) (hx : x ≤ v i) : g^[j] x ≤ v (i+j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact (hg ih).trans (ht _)

private theorem time (hv : Monotone v) (hu : 0 < v 0)
    (hd : ∀ i, 2*v i ≤ v (i+1)) (hg : Monotone g)
    (ht : ∀ i, g (v i) ≤ v (i+1))
    (b i x : ℕ) (hx : x < v (i+1)) :
    x ≤ v (i+(b+2)) ∧ (2:ℕ)^(g^[b] x)*2^i ≤ 2^(v (i+(b+2))) := by
  have hi : ∀ n : ℕ, n < v n := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih => have := hd n; omega
  refine ⟨hx.le.trans (hv (by omega)),?_⟩
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := leap hg ht (i+1) b x hx.le
  have := hi (i+1+b)
  have := hd (i+1+b)
  rw [show i+(b+2)=i+1+b+1 by omega]
  omega

theorem scan (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (hv : Monotone v) (hd : ∀ i, 2*v i ≤ v (i+1))
    (ha : s+s+18 ≤ v 0) (hb : v (N+(b+2)) ≤ 2^s)
    (hg : Monotone g) (ht : ∀ i, g (v i) ≤ v (i+1)) (hk : Slice v k N) :
    ∑ i ∈ range N, early p (k i) (g^[b] (k i)) ≤
      1 + ((b+2:ℕ):ℝ)*energy p s := by
  exact deadlines hp h hs hv ha hb k (fun i => 2^(g^[b] (k i)))
    fun i hi => ⟨(hk i hi).1,time hv (by omega) hd hg ht b i (k i) (hk i hi).2⟩

def dyadic (J i : ℕ) := 2^(J+i)
def tower (J i : ℕ) := 2^(2^(J+i))

private theorem double_iter (b x : ℕ) : (fun y : ℕ => 2*y)^[b] x = 2^b*x := by
  induction b with
  | zero => simp
  | succ b ih => rw [Function.iterate_succ_apply',ih,pow_succ',mul_assoc]

private theorem square_iter (b x : ℕ) : (fun y : ℕ => y^2)^[b] x = x^(2^b:ℕ) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Function.iterate_succ_apply',ih,pow_succ (2:ℕ) b,pow_mul]

theorem powers {J : ℕ} (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (ha : s+s+18 ≤ 2^J) (hb : J+N+b+2 ≤ s)
    (hk : Slice (dyadic J) k N) :
    ∑ i ∈ range N, early p (k i) (2^b*k i) ≤ 1 + ((b+2:ℕ):ℝ)*energy p s := by
  have hm : Monotone (dyadic J) :=
    fun i j he => Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left he _)
  have hd (i : ℕ) : 2*dyadic J i ≤ dyadic J (i+1) := by
    unfold dyadic; rw [← Nat.add_assoc,pow_succ']
  have hh : dyadic J (N+(b+2)) ≤ 2^s := Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [double_iter] using scan hp h hs hm hd ha hh
    (g := fun y => 2*y) (fun i j he => Nat.mul_le_mul_left 2 he) hd hk

theorem superpowers {J : ℕ} (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (ha : s+s+18 ≤ 2^(2^J:ℕ)) (hb : 2^(J+N+b+2) ≤ s)
    (hk : Slice (tower J) k N) :
    ∑ i ∈ range N, early p (k i) ((k i)^(2^b:ℕ)) ≤
      1 + ((b+2:ℕ):ℝ)*energy p s := by
  have hm : Monotone (tower J) := fun i j he =>
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left he _))
  have ht (i : ℕ) : (tower J i)^2 ≤ tower J (i+1) := by
    unfold tower; rw [← Nat.add_assoc,pow_succ (2:ℕ) (J+i),pow_mul]
  have hd (i : ℕ) : 2*tower J i ≤ tower J (i+1) := by
    have hh : 2 ≤ tower J i := by
      unfold tower
      exact Nat.le_self_pow (by positivity) _
    exact le_trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hh) (ht i)
  have hh : tower J (N+(b+2)) ≤ 2^s := by
    unfold tower
    rw [show J+(N+(b+2))=J+N+b+2 by omega]
    exact Nat.pow_le_pow_right (by decide) hb
  simpa only [square_iter] using scan hp h hs hm hd ha hh
    (g := fun y => y^2) (fun i j he => Nat.pow_le_pow_left he 2) ht hk

end
end Erdos195.Wake
