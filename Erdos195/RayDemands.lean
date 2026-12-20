import Erdos195.SplitRays

/-!
# Exact crossing rectangles and their finite rank thresholds

Every point has outgoing demands to arbitrarily distant points.  This is
why one does not need a separate finite-predecessor hypothesis for gluing.
-/

namespace Erdos195.RayMerge

variable {A B : Ray}

/-- A directed zigzag through the two ordered rays is forbidden. -/
def NoCross (A B : Ray) : Prop :=
  ∀ x x' y y', A x ≤ A x' → B y ≤ B y' →
    Ahead A B x' y → Ahead B A y' x → False

/-- All consequences of single demands and the two internal orders. -/
def Demand (A B : Ray) (x y : ℕ) : Prop :=
  ∃ x' y', A x ≤ A x' ∧ B y' ≤ B y ∧ Ahead A B x' y'

theorem Ahead.demand {x y : ℕ} (h : Ahead A B x y) : Demand A B x y :=
  ⟨x, y, le_rfl, le_rfl, h⟩

theorem Demand.mono {x y u v : ℕ} (h : Demand A B x y)
    (hu : A u ≤ A x) (hv : B y ≤ B v) : Demand A B u v := by
  obtain ⟨x',y',h₁,h₂,h₃⟩ := h
  exact ⟨x', y', hu.trans h₁, h₂.trans hv, h₃⟩

theorem NoCross.flip (h : NoCross A B) : NoCross B A :=
  fun y y' x x' hy hx h₁ h₂ => h x x' y y' hx hy h₂ h₁

theorem noCross_iff :
    NoCross A B ↔ ∀ x y, Demand A B x y → ¬ Demand B A y x := by
  constructor
  · rintro h x y ⟨u,v,hu,hv,hd⟩ ⟨w,z,hw,hz,he⟩
    exact h z u v w (hz.trans hu) (hv.trans hw) hd he
  intro h x x' y y' hx hy h₁ h₂
  exact h x y ⟨x',y,hx,le_rfl,h₁⟩ ⟨y',x,hy,le_rfl,h₂⟩

/-- A tail minimum supplies the internal part of a crossing obstruction.
The witness works for every order on the opposite ray. -/
theorem outgoing (ha : Function.Injective A) (x N : ℕ) :
    ∃ y ≥ N, ∀ B, Ahead A B x y := by
  classical
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (A x)).preimage ha.injOn).bddAbove
  let S := M + 2*x + N + 1
  have he : ∃ n, ∃ z, S ≤ z ∧ A z = n := ⟨A S,S,le_rfl,rfl⟩
  obtain ⟨z,hz,hmin⟩ := Nat.find_spec he
  have h₁ : A x < A z := lt_of_not_ge (fun ht => by
    have := hM (show z ∈ A ⁻¹' Set.Iic (A x) from ht)
    omega)
  let y := z - (2*x+1)
  have heq : z = x + (x+y+1) := by omega
  have h₂ : A z < A (x+2*(x+y+1)) := by
    apply lt_of_le_of_ne
    · rw [hmin]
      exact Nat.find_min' he ⟨_, by omega, rfl⟩
    · intro h
      have := ha h
      omega
  refine ⟨y, by omega, fun _ => .inl ?_⟩
  rw [← heq]
  exact ⟨h₁,h₂⟩

/-- A possible cross comparison relation, with TRUE meaning A precedes B.
No finiteness condition is part of this definition. -/
structure Path (A B : Ray) (R : ℕ → ℕ → Prop) : Prop where
  mono : ∀ {x y u v}, R x y → A u ≤ A x → B y ≤ B v → R u v
  yes : ∀ {x y}, Ahead A B x y → R x y
  no : ∀ {x y}, Ahead B A y x → ¬ R x y

def dual (R : ℕ → ℕ → Prop) : ℕ → ℕ → Prop := fun y x => ¬ R x y

variable {R : ℕ → ℕ → Prop}

theorem Path.flip (h : Path A B R) : Path B A (dual R) where
  mono := fun h₁ h₂ h₃ h₄ => h₁ (h.mono h₄ h₃ h₂)
  yes := fun h₁ => h.no h₁
  no := fun h₁ h₂ => h₂ (h.yes h₁)

theorem Path.forced (h : Path A B R) {x y : ℕ} (hd : Demand A B x y) : R x y := by
  obtain ⟨_,_,h₁,h₂,h₃⟩ := hd
  exact h.mono (h.yes h₃) h₁ h₂

theorem Path.noCross (h : Path A B R) : NoCross A B :=
  noCross_iff.mpr (fun _ _ h₁ h₂ => h.flip.forced h₂ (h.forced h₁))

theorem NoCross.minimal (h : NoCross A B) : Path A B (Demand A B) where
  mono := fun hd => hd.mono
  yes := fun ha => ha.demand
  no := fun hb hd => noCross_iff.mp h _ _ hd hb.demand

theorem Path.threshold_exists (h : Path A B R) (ha : Function.Injective A) (x : ℕ) :
    ∃ n, ∃ y, R x y ∧ B y = n := by
  obtain ⟨y,_,hy⟩ := outgoing ha x 0
  exact ⟨B y, y, h.yes (hy B), rfl⟩

open Classical in
noncomputable def Path.threshold (h : Path A B R) (ha : Function.Injective A)
    (x : ℕ) : ℕ := Nat.find (h.threshold_exists ha x)

/-- A finite rank threshold for every row of every admissible path. -/
theorem Path.threshold_iff (h : Path A B R) (ha : Function.Injective A) (x y : ℕ) :
    h.threshold ha x ≤ B y ↔ R x y := by
  classical
  unfold threshold
  constructor
  · intro hn
    obtain ⟨z,hz,he⟩ := Nat.find_spec (h.threshold_exists ha x)
    exact h.mono hz le_rfl (he.le.trans hn)
  · intro hr
    exact Nat.find_min' _ ⟨y,hr,rfl⟩

theorem Path.threshold_mono (h : Path A B R) (ha : Function.Injective A)
    {x u : ℕ} (hx : A x ≤ A u) : h.threshold ha x ≤ h.threshold ha u := by
  classical
  obtain ⟨z,hz,he⟩ := Nat.find_spec (h.threshold_exists ha u)
  exact ((h.threshold_iff ha _ _).mpr (h.mono hz hx le_rfl)).trans he.le

/-- A sufficient and necessary single-ray restriction when both copies agree. -/
theorem diagonal : NoCross A A ↔ Leads A A := by
  constructor
  · intro h x y hd
    exact lt_of_not_ge (fun hn => h y x y x hn hn hd hd)
  intro h x x' y y' hx hy h₁ h₂
  have := h _ _ h₁
  have := h _ _ h₂
  omega

end Erdos195.RayMerge
