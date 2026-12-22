import Erdos195.KiteDrift

/-! # Reading the shots in the original ray rankings -/

namespace Erdos195.Kite

open Erdos195.RayMerge Erdos195.Helm

def clock (σ : ℤ) (A : Ray) : Ranking := fun x => A (x-σ).toNat

variable {A B : Ray} {σ T t e f : ℤ}

theorem clock_sep (a : Function.Injective A) (s : Side σ) :
    ∀ {x y : ℤ}, 1 ≤ x → x < y → clock σ A x ≠ clock σ A y := by
  intro x y u v
  apply a.ne
  rcases s with rfl|rfl <;> omega

theorem internal (h : OneWay A) (l : 0 ≤ e) (u : e < t)
    (d : Dart (-1) (clock (-1) A) t e f) : False := by
  obtain ⟨z,x,y⟩ := d
  simp only [clock,bill,face,show ¬(-1:ℤ)=1 by decide,↓reduceIte] at z x y
  exact h (by omega) (by omega) (by omega) (by omega) z x y

theorem internal_lock (h : OneWay A) :
    Coupled (-1) T (clock (-1) A) (clock (-1) A) :=
  fun _ _ _ _ l _ u _ _ _ d _ => internal h l u d

theorem mixed (l : 0 ≤ e) (u : e < t)
    (h : Shot 1 (clock 1 A) t e) : Ahead A B (t-e-1).toNat (2*e).toNat := by
  let x := (t-e-1).toNat
  let y := (2*e).toNat
  unfold Ahead
  dsimp only
  apply Or.inl
  have a : x+(x+y+1)=(2*t-1).toNat := by dsimp [x,y];omega
  have b : x+2*(x+y+1)=(3*t+e-1).toNat := by dsimp [x,y];omega
  rw [a,b]
  simpa [Shot,clock] using h

/-- These are two actual 1+3 threats. The ordering between their sources
and the other targets is strict on both rays. -/
theorem mixed_lock (h : NoCross A B) : Coupled 1 T (clock 1 A) (clock 1 B) := by
  rintro t u e f a b x y _ _ ⟨v,d⟩ ⟨w,k⟩
  apply h _ _ _ _ _ _ (mixed a x d) (mixed b y k)
  · simpa [clock,bill,face] using v.le
  simpa [clock,bill,face] using w.le

def Still (σ : ℤ) (q : Ranking) :=
  ∃ L : ℤ, ∀ t : ℤ, L ≤ t → ∀ e : ℤ, 0 ≤ e → e ≤ 2 → ¬ Shot σ q t e

theorem still_three (q : Ranking) (h : ∀ e : ℤ, 0 ≤ e → e ≤ 2 →
    ∃ L : ℤ, ∀ t : ℤ, L ≤ t → ¬ Shot σ q t e) : Still σ q := by
  obtain ⟨u,a⟩ := h 0 le_rfl (by decide)
  obtain ⟨v,b⟩ := h 1 (by decide) (by decide)
  obtain ⟨w,c⟩ := h 2 (by decide) le_rfl
  refine ⟨max u (max v w),fun t d e l r => ?_⟩
  interval_cases e
  · exact a t (by omega)
  · exact b t (by omega)
  exact c t (by omega)

theorem later (a : Function.Injective A) (x : ℕ) :
    ∃ L : ℕ, ∀ y : ℕ, L ≤ y → A x < A y := by
  have h := a.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at h
  obtain ⟨N,r⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp h (A x+1))
  exact ⟨N,fun y l => r y l⟩

theorem internal_still (a : Function.Injective A) (h : OneWay A) :
    Still (-1) (clock (-1) A) := by
  apply still_three
  intro e l u
  obtain ⟨L,p⟩ := later a (2*e+1).toNat
  refine ⟨L+3,fun t m d => internal (f:=0) h l (by omega) ⟨?_,d⟩⟩
  simp [clock,bill]
  exact p _ (by omega)

theorem mixed_still (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B) :
    Still 1 (clock 1 A) := by
  apply still_three
  intro e l u
  obtain ⟨x,_,v⟩ := outgoing b (2*e).toNat 0
  obtain ⟨L,p⟩ := later a x
  exact ⟨L+3,fun t m d => h _ _ _ _ (p _ (by omega)).le le_rfl
    (mixed l (by omega : e < t) d) (v A)⟩

end Erdos195.Kite
