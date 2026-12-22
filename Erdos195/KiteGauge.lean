import Erdos195.KiteSpan

/-! # All nondecreasing apertures with divergent ternary cost -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

variable {g f : ℕ → ℕ} {σ : ℤ} {A B : Ray} {L R : ℕ}

theorem Light.major (h : Light f) (C : ℕ) (u : ∀ i, g i ≤ C*(f i+1)) :
    Light g := by
  have j := summable_geometric_of_lt_one (show 0 ≤ (1:ℝ)/3 by norm_num) (by norm_num)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((h.add j).mul_left (C:ℝ))
  intro i
  have b : (g i:ℝ) ≤ C*((f i:ℝ)+1) := by exact_mod_cast u i
  rw [div_pow,one_pow,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right b (by positivity)

/-- The width in the actual y-coordinate, not a relative tolerance. -/
structure Gauge (g : ℕ → ℕ) : Prop where
  mono : Monotone g
  cap : ∀ x, g x ≤ x
  full : ¬ Light (fun i => g (3^i))

theorem Gauge.unbounded (p : Gauge g) (L : ℕ) : ∃ t, L ≤ g t := by
  by_contra! h
  apply p.full
  have z : Light (fun _ => 0) := by simp [Light]
  exact z.major L (fun i => by simpa using (h (3^i)).le)

theorem Gauge.shrink (p : Gauge g) {d : ℕ} (a : 1 ≤ d) :
    Gauge (fun x => g x/d) := by
  refine ⟨fun _ _ h => Nat.div_le_div_right (p.mono h),
    fun x => le_trans (Nat.div_le_self _ _) (p.cap x),fun h => p.full ?_⟩
  apply h.major d
  intro i
  have := Nat.mod_add_div (g (3^i)) d
  have := Nat.mod_lt (g (3^i)) a
  rw [mul_add,mul_one]
  omega

def Drop (σ : ℤ) (g : ℕ → ℕ) (L : ℕ) (A : Ray) :=
  ∃ x y : ℕ, L ≤ x ∧ 2 ≤ σ*((y:ℤ)-3*x) ∧ σ*((y:ℤ)-3*x) ≤ g x ∧ A y < A x

theorem clear (a : Function.Injective A) (s : Side σ) (p : Gauge g)
    (m : ¬Drop σ g L A) {x b : ℕ} (l : L ≤ x) (t : b ≤ g x) :
    Open σ A x b := by
  intro y u v
  have g : σ*((y:ℤ)-3*x) ≤ ↑(g x) := by omega
  have z := p.cap x
  refine lt_of_le_of_ne (le_of_not_gt fun w => m ⟨x,y,l,u,g,w⟩) (a.ne ?_)
  rcases s with rfl|rfl <;> omega

theorem stable (a : Function.Injective A) (s : Side σ) (p : Gauge g)
    (m : ¬Drop σ g L A) : Steady σ A := by
  obtain ⟨t,v⟩ := p.unbounded 26
  exact ⟨L+t,fun x l => clear a s p m (by omega) (v.trans (p.mono (by omega)))⟩

theorem alone (a : Function.Injective A) (s : Side σ) (p : Gauge g)
    (m : ¬Drop σ g L A) :
    Aperture σ A R (fun n => if L ≤ 3^n then g (3^n) else 0) := by
  intro n x u _
  dsimp only
  split
  · exact clear a s p m (by omega) (p.mono u)
  exact fun _ w v => False.elim (by omega)

/-- Erasing a bounded initial interval of the schedule does not
remove the divergence. -/
theorem Gauge.erase (p : Gauge g) (L : ℕ) :
    ¬ Light (fun n => if L ≤ 3^n then g (3^n) else 0) := by
  intro h
  apply p.full
  apply h.major (L+1)
  intro n
  split
  · nlinarith
  have := p.cap (3^n)
  omega

theorem trigger (a : Function.Injective A) (b : Function.Injective B) (s : Side σ)
    (p : Gauge g) (h : Steady σ A → Steady σ B → Bill σ A B) (L : ℕ) :
    Drop σ g L A ∨ Drop σ g L B := by
  by_contra! no
  obtain ⟨R,_,u⟩ := h (stable a s p no.1) (stable b s p no.2)
  exact p.erase L (u _ (fun n => by split;exact p.cap _;exact Nat.zero_le _)
    (alone a s p no.1) (alone b s p no.2))

theorem below (a : Function.Injective A) (h : OneWay A) (p : Gauge g) (L : ℕ) :
    Drop (-1) g L A :=
  (trigger a a (Or.inl rfl) p (fun x _ => internal_bill a h x) L).elim id id

theorem above (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B)
    (p : Gauge g) (L : ℕ) :
    Drop 1 g L A ∨ Drop 1 g L B :=
  trigger a b (Or.inr rfl) p (mixed_bill a b h) L

end Erdos195.Kite
