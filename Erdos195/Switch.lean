import Erdos195.Tape

/-!
# Switching on priorities only at occupied two-sided nodes

The two signs may select independent fast parities in every node. The
upper bound will not even require the old points to avoid fours. It uses
a small part of the near-point and exposed-pair tests.
-/

namespace Erdos195.Switch

/-- Reflection about the gap separating the two rays. -/
def back (p : Ranking) : Ranking := fun x => p (-1-x)

@[simp] theorem back_back (p : Ranking) : back (back p) = p := by
  funext x
  unfold back
  congr 1
  omega

theorem back_child (p : Ranking) (i : ℤ) :
    back (child p i) = child (back p) (1-i) := by
  funext x
  unfold back child
  congr 1
  ring

/-- Only canonical dyadic nodes; translation could change the sign cut. -/
def Nodes (P : Ranking → Prop) (p : Ranking) : Prop :=
  ∀ k r, 0 ≤ r → r < (2:ℤ)^k → P (zoom p k r)

variable {p : Ranking} {N : ℕ} {a b f i : ℤ}

namespace Nodes

variable {P : Ranking → Prop}

theorem root (h : Nodes P p) : P p := by
  have he : zoom p 0 0 = p := by funext x; simp [zoom]
  exact he ▸ h 0 0 le_rfl (by simp)

theorem down (h : Nodes P p) (hi : i = 0 ∨ i = 1) : Nodes P (child p i) := by
  intro k r hr hr'
  have he : zoom (child p i) k r = zoom p (k+1) (2*r+i) := by
    funext x
    unfold zoom child
    congr 1
    ring
  rw [he]
  apply h _ _ (by omega)
  rw [pow_succ]
  omega

theorem mirror (h : Nodes (fun q => P (back q)) p) : Nodes P (back p) := by
  intro k r hl hu
  have he : zoom (back p) k r = back (zoom p k (2^k-1-r)) := by
    funext x
    exact congrArg p (show -1-(2^k*x+r) = (2:ℤ)^k*(-1-x)+(2^k-1-r) by ring)
  rw [he]
  exact h k _ (by omega) (by omega)

end Nodes

/-- Complete coverage of the half-open interval `[-a,b)`. -/
def Zone (p : Ranking) (N : ℕ) (a b : ℤ) : Prop :=
  ∀ x : ℤ, -a ≤ x → x < b → p x < N

namespace Zone

theorem trim (h : Zone p N a b) {u v} (hu : u ≤ a) (hv : v ≤ b) :
    Zone p N u v := fun x hl hr => h x (by omega) (by omega)

theorem mirror (h : Zone p N a b) : Zone (back p) N b a :=
  fun x hl hr => h _ (by omega) (by omega)

theorem down (h : Zone p N a b) (_hi : i = 0 ∨ i = 1) :
    Zone (child p i) N ((a+i)/2) ((b+1-i)/2) :=
  fun x hl hr => h _ (by omega) (by omega)

theorem join {u v} (h : Zone p N a b) (g : Zone p N u v)
    (hb : 0 ≤ b) (hu : 0 ≤ u) : Zone p N a v := by
  intro x hl hr
  by_cases hx : x < 0
  · exact h x hl (by omega)
  · exact g x (by omega) hr

end Zone

/-- Both signs present; the representatives need not be adjacent. -/
def Mixed (p : Ranking) (N : ℕ) : Prop :=
  (∃ x, x < 0 ∧ p x < N) ∧ ∃ x, 0 ≤ x ∧ p x < N

theorem Mixed.mirror (h : Mixed p N) : Mixed (back p) N := by
  obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := h
  refine ⟨⟨-1-y, by omega, ?_⟩, -1-x, by omega, ?_⟩ <;> unfold back
  · rwa [show -1 - (-1-y) = y by omega]
  · rwa [show -1 - (-1-x) = x by omega]

/-- Every old negative precedes every old nonnegative point. -/
def Apart (p : Ranking) (N : ℕ) : Prop :=
  ∀ x y, x < 0 → 0 ≤ y → p x < N → p y < N → p x < p y

theorem Apart.down (h : Apart p N) (hi : i = 0 ∨ i = 1) :
    Apart (child p i) N := fun _ _ hx hy => h _ _ (by omega) (by omega)

/-- Near fast points precede the slow point. Only the outward
exposures at nonnegative centres with this slow parity are tested. -/
structure Lane (p : Ranking) (N : ℕ) (f : ℤ) : Prop where
  bit : f = 0 ∨ f = 1
  near : ∀ x y, x%2 = f → y%2 ≠ f → 0 ≤ x → x < y → p y < N → p x < p y
  pay : ∀ x y, x%2 = f → y%2 ≠ f → 0 ≤ y → x < y → p x < p y → p y < N →
    p (2*y-x) < N ∨ p (3*y-2*x) < N

def Sorted (p : Ranking) (N : ℕ) (f : ℤ) : Prop :=
  ∀ x y, x%2 = f → y%2 ≠ f → 0 ≤ x → 0 ≤ y → p x < N → p y < N → p x < p y

/-- Weaker test for the impossibility direction. Full same-sign sorting
is used only when both sides already contain their first ten points. -/
structure Watch (p : Ranking) (N : ℕ) : Prop where
  run : Zone p N 5 1 ∨ Zone p N 1 5 → ∃ f, Lane p N f
  lock : Zone p N 10 10 → ∃ f, Lane p N f ∧ Sorted p N f

/-- The two choices of parity are not required to agree. -/
def Loose (p : Ranking) (N : ℕ) : Prop :=
  Nodes (fun q => Watch q N) p ∧ Nodes (fun q => Watch q N) (back p)

/-- The constructive direction will supply the full exposure test on
both rays at every mixed node; the same named bit is used in each
ray's own coordinates. -/
structure Rail (p : Ranking) (N : ℕ) (f : ℤ) : Prop extends Lane p N f where
  ordered : Sorted p N f
  tail : ∀ x y, Exposed p N x y → 0 ≤ 2*y-x → 0 ≤ 3*y-2*x → y%2 = f

def Tight (p : Ranking) (N : ℕ) : Prop :=
  Nodes (fun q => Mixed q N → ∃ f, Rail q N f ∧ Rail (back q) N f) p

theorem Loose.down (h : Loose p N) (hi : i = 0 ∨ i = 1) :
    Loose (child p i) N := by
  refine ⟨h.1.down hi, ?_⟩
  rw [back_child]
  exact h.2.down (by omega)

theorem Loose.mirror (h : Loose p N) : Loose (back p) N :=
  ⟨h.2, by rw [back_back]; exact h.1⟩

theorem Tight.mirror (h : Tight p N) : Tight (back p) N := by
  apply Nodes.mirror
  intro k r hr hu hm
  have h' := hm.mirror
  rw [back_back] at h'
  obtain ⟨f,hf,hg⟩ := h k r hr hu h'
  rw [back_back]
  exact ⟨f,hg,hf⟩

theorem Tight.watch (h : Tight p N) : Nodes (fun q => Watch q N) p := by
  intro k r hr hu
  have test (hh : Zone (zoom p k r) N 1 1) :=
    h k r hr hu ⟨⟨-1, by decide, hh _ (by decide) (by decide)⟩,
      ⟨0, le_rfl, hh _ (by decide) (by decide)⟩⟩
  constructor
  · intro hs
    have hc : Zone (zoom p k r) N 1 1 := by
      rcases hs with hs | hs <;> exact hs.trim (by decide) (by decide)
    obtain ⟨f,hf,_⟩ := test hc
    exact ⟨f,hf.toLane⟩
  · intro hs
    obtain ⟨f,hf,_⟩ := test (hs.trim (by decide) (by decide))
    exact ⟨f,hf.toLane,hf.ordered⟩

theorem Tight.loose (h : Tight p N) : Loose p N := ⟨h.watch,h.mirror.watch⟩

/-- Exact asymmetric boundary for the mixed-node test. -/
def Fits (a b : ℤ) : Prop :=
  a ≤ 9 ∨ b ≤ 9 ∨ (a = 10 ∧ b ≤ 14) ∨ (b = 10 ∧ a ≤ 14)

end Erdos195.Switch
