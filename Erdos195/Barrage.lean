import Erdos195.Prefix

/-!
# Large families of ordered triples with a common midpoint

The clock can have arbitrary gaps. No avoidance hypothesis is needed.
A full run of outward arms in one of the parity classes competes with
a bounded-gap family of crossing arms at *every* sufficiently late centre.
-/

namespace Erdos195.Barrage

/-- All five points in the extended progression are late. Only the
central three are required to occur in progression order. -/
structure Arm (p : Ranking) (n : ℕ) (f y x : ℤ) : Prop where
  start : x%2 = f
  step : y%2 ≠ f
  late : n ≤ p x
  left : p x < p y
  right : p y < p (2*y-x)
  before : n ≤ p (2*x-y)
  after : n ≤ p (3*y-2*x)

theorem Arm.guards {p : Ranking} {n : ℕ} {f y x : ℤ} (h : Arm p n f y x)
    (hp : Function.Injective p) (h4 : FourFree p) :
    p x < p (2*x-y) ∧ p (3*y-2*x) < p (2*y-x) :=
  two_sided hp h4 h.left h.right

def Outer (p : Ranking) (n : ℕ) (f y x : ℤ) : Prop :=
  Arm p n f y x ∧ ((0 < x ∧ 3*x < y) ∨ (x < 0 ∧ y < 3*x))

def Crossing (p : Ranking) (n : ℕ) (f y x : ℤ) : Prop :=
  Arm p n f y x ∧ ((0 < x ∧ 2*y-x < 0) ∨ (x < 0 ∧ 0 < 2*y-x))

/-- For either parity, arbitrarily late outward arms whose starts are
a full block of consecutive points of that parity. -/
def Outward (p : Ranking) : Prop :=
  ∀ (n k : ℕ) (f : ℤ), 0 ≤ f → f < 2 →
    ∃ s a : ℤ, ∀ i : ℕ, i < k → Outer p n f s (a - 2*i)

/-- At every sufficiently late centre, some interval in a single
class modulo four has no gap of length r in the crossing starts.
Both the interval length and the required lateness are arbitrary. -/
def Everywhere (p : Ranking) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ n k : ℕ, ∃ t : ℕ, ∀ y : ℤ, t ≤ p y →
    ∃ a : ℤ, (0 < a ∨ a + 4*((k:ℤ)+r) < 0) ∧
      ∀ i : ℕ, i < k → ∃ j : ℕ, j < r ∧
        Crossing p n (1-y%2) y (a + 4*((i:ℤ)+j))

variable {p q : Ranking} {n k t : ℕ} {j f y : ℤ}

private theorem extrema (hq : Function.Injective q) (f : ℤ) (hf : 0 ≤ f)
    (hf' : f < 2) (C : ℕ) :
    ∃ u : ℕ, ∀ t : ℕ, u ≤ t →
      ∃ l h : ℤ, l < -(4*(C:ℤ)) ∧ 4*(C:ℤ) < h ∧ l%2 ≠ f ∧ h%2 ≠ f ∧
        q l < t ∧ q h < t ∧
        (∀ x : ℤ, x.natAbs ≤ C → q x < q l ∧ q x < q h) ∧
        ∀ x : ℤ, x%2 ≠ f → (x < l ∨ h < x) → t ≤ q x := by
  obtain ⟨m,hm⟩ := horizon q C
  obtain ⟨R,hR⟩ := radius hq m
  let L : ℤ := 1-f-2*(R+2*(C:ℤ)+1)
  let H : ℤ := 1-f+2*(R+2*(C:ℤ)+1)
  have hl : L < -(4*(C:ℤ)) ∧ R ≤ L.natAbs ∧ L%2 ≠ f := by unfold L; omega
  have hh : 4*(C:ℤ) < H ∧ R ≤ H.natAbs ∧ H%2 ≠ f := by unfold H; omega
  refine ⟨q L + q H + 1,?_⟩
  intro t ht
  obtain ⟨l,⟨hlt,hln,hlo⟩,hml⟩ :=
    max_abs hq t (fun x => x < 0 ∧ x%2 ≠ f) ⟨L,by omega⟩
  obtain ⟨h,⟨hht,hhn,hho⟩,hmh⟩ :=
    max_abs hq t (fun x => 0 < x ∧ x%2 ≠ f) ⟨H,by omega⟩
  have hL := hml L (by omega) (by omega)
  have hH := hmh H (by omega) (by omega)
  refine ⟨l,h,by omega,by omega,hlo,hho,hlt,hht,?_,?_⟩
  · intro x hx
    exact ⟨(hm x hx).trans_le (hR l (by omega)),(hm x hx).trans_le (hR h (by omega))⟩
  · intro x hx hxe
    by_contra! hxt
    rcases hxe with hxe | hxe
    · have := hml x hxt (by omega)
      omega
    · have := hmh x hxt (by omega)
      omega

/-- A common pair of centres for many simultaneous alternatives. -/
private theorem alternatives (hp : Function.Injective p)
    (hj : 0 ≤ j) (hj' : j < 2) (hf : 0 ≤ f) (hf' : f < 2)
    (N n k : ℕ) :
    ∃ t : ℕ, ∀ y : ℤ, y%2 ≠ j → t ≤ p y →
      ∃ s a A : ℤ, (0 < A ∨ A + 4*(k:ℤ) < 0) ∧
        ∀ i : ℕ, i < k →
          Outer (child p j) N f s (a - 2*i) ∨
          Crossing p n j y (A + 4*i) := by
  let q := child p j
  have hq : Function.Injective q := child_inj hp j
  obtain ⟨B,hB⟩ := radius hp (n+N)
  let C := 2*(B+k+2)
  obtain ⟨u,hu⟩ := extrema hq f hf hf' C
  refine ⟨u,?_⟩
  intro y hy ht
  obtain ⟨l,h,hl,hh,hlo,hho,hlt,hht,he,hm⟩ := hu (p y) ht
  have sel : ∃ s a : ℤ, s%2 ≠ f ∧ q s < p y ∧ a%2 = f ∧
      (∀ x : ℤ, x.natAbs ≤ C → q x < q s) ∧
      ((s = h ∧ y-j ≤ l+h ∧ a = f+2*((B:ℤ)+k+1)) ∨
       (s = l ∧ l+h ≤ y-j ∧ a = f-2*((B:ℤ)+1))) := by
    rcases le_total (y-j) (l+h) with hc | hc
    · exact ⟨h,f+2*((B:ℤ)+k+1),hho,hht,by omega,fun x hx => (he x hx).2,
        Or.inl ⟨rfl,hc,rfl⟩⟩
    · exact ⟨l,f-2*((B:ℤ)+1),hlo,hlt,by omega,fun x hx => (he x hx).1,
        Or.inr ⟨rfl,hc,rfl⟩⟩
  obtain ⟨s,a,hs,hs',ha,hsa,hsign⟩ := sel
  let A := 2*(2*s-a)+j
  refine ⟨s,a,A,?_,?_⟩
  · unfold A
    dsimp [C] at hl hh
    omega
  intro i hi
  let x := a - 2*(i:ℤ)
  let r := 2*s-x
  let X := 2*r+j
  have hx : x%2 = f ∧ x.natAbs ≤ C ∧
      ((B < x ∧ 3*x < s) ∨ (x < -(B:ℤ) ∧ s < 3*x)) := by
    dsimp [C] at hl hh ⊢
    unfold x
    omega
  have hr : r ≠ s := by unfold r; omega
  have late (z : ℤ) (hz : B ≤ z.natAbs) : n ≤ p z ∧ N ≤ p z := by
    have := hB z hz
    omega
  rcases lt_or_gt_of_ne (hq.ne hr) with ht | ht
  · right
    have hZ : (y-j-r < l ∧ B < X ∧ 2*y-X < -(B:ℤ)) ∨
        (h < y-j-r ∧ X < -(B:ℤ) ∧ B < 2*y-X) := by
      dsimp [C] at hl hh
      unfold X r x
      omega
    have hnew := hm (y-j-r) (by unfold r; omega) (by omega)
    rw [show A + 4*(i:ℤ) = X by unfold X r x A; ring]
    have hX : p X < p y := ht.trans hs'
    have hY : p y ≤ p (2*y-X) := by
      rw [show 2*y-X = 2*(y-j-r)+j by unfold X; ring]
      exact hnew
    refine ⟨⟨by unfold X; omega,hy,(late _ (by omega)).1,hX,
      hY.lt_of_ne (hp.ne (by omega)),(late _ (by omega)).1,(late _ (by omega)).1⟩,
      by omega⟩
  · left
    change Outer q N f s x
    have late' (z : ℤ) (hz : B < z ∨ z < -(B:ℤ)) : N ≤ q z :=
      (late (2*z+j) (by omega)).2
    exact ⟨⟨hx.1,hs,late' _ (by omega),hsa x hx.2.1,ht,
      late' _ (by omega),late' _ (by omega)⟩,by omega⟩

/-- Failure in one child has a consequence at every late centre in
the other child, not merely along some subsequence of centres. -/
theorem transfer (hp : Function.Injective p) (hj : 0 ≤ j) (hj' : j < 2)
    (h : ¬ Outward (child p j)) :
    ∃ r : ℕ, 0 < r ∧ ∀ n k : ℕ, ∃ t : ℕ, ∀ y : ℤ, y%2 ≠ j → t ≤ p y →
      ∃ a : ℤ, (0 < a ∨ a + 4*((k:ℤ)+r) < 0) ∧
        ∀ i : ℕ, i < k → ∃ d : ℕ, d < r ∧
          Crossing p n j y (a + 4*((i:ℤ)+d)) := by
  unfold Outward at h
  push Not at h
  obtain ⟨N,w,f,hf,hf',hw⟩ := h
  refine ⟨w+1,by omega,?_⟩
  intro n k
  obtain ⟨t,ht⟩ := alternatives hp hj hj' hf hf' N n (k+(w+1))
  refine ⟨t,?_⟩
  intro y hy ht'
  obtain ⟨s,a,A,hA,hr⟩ := ht y hy ht'
  refine ⟨A,by omega,?_⟩
  intro i hi
  obtain ⟨d,hd,hbad⟩ := hw s (a - 2*i)
  refine ⟨d,by omega,?_⟩
  rw [← Nat.cast_add]
  exact (hr (i+d) (by omega)).resolve_left (by
    rw [show a - 2*((i+d:ℕ):ℤ) = a - 2*i - 2*d by omega]
    exact hbad)

/-- The dichotomy holds in every injectively ranked affine copy of ℤ. -/
theorem dichotomy (hp : Function.Injective p) :
    Outward (child p 0) ∨ Outward (child p 1) ∨ Everywhere p := by
  by_cases h₀ : Outward (child p 0)
  · exact Or.inl h₀
  by_cases h₁ : Outward (child p 1)
  · exact Or.inr (Or.inl h₁)
  right; right
  obtain ⟨r₀,hr₀,h₀⟩ := transfer hp (j := 0) (by decide) (by decide) h₀
  obtain ⟨r₁,hr₁,h₁⟩ := transfer hp (j := 1) (by decide) (by decide) h₁
  refine ⟨r₀+r₁,by omega,?_⟩
  intro n k
  obtain ⟨t₀,ht₀⟩ := h₀ n (k+r₁)
  obtain ⟨t₁,ht₁⟩ := h₁ n (k+r₀)
  refine ⟨t₀+t₁,?_⟩
  intro y hy
  rcases (show 1-y%2 = 0 ∨ 1-y%2 = 1 by omega) with he | he
  · rw [he]
    obtain ⟨a,ha,hs⟩ := ht₀ y (by omega) (by omega)
    refine ⟨a,by omega,?_⟩
    intro i hi
    obtain ⟨d,hd,h⟩ := hs i (by omega)
    exact ⟨d,by omega,h⟩
  · rw [he]
    obtain ⟨a,ha,hs⟩ := ht₁ y (by omega) (by omega)
    refine ⟨a,by omega,?_⟩
    intro i hi
    obtain ⟨d,hd,h⟩ := hs i (by omega)
    exact ⟨d,by omega,h⟩

end Erdos195.Barrage
