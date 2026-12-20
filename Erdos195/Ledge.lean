import Erdos195.SwitchSharp

/-!
# The order-free obstruction: charge only within a single half-line

The clocks can be indicators: none of the requirements below reads
a comparison between two old points. Even the two raw priority bits
at a common split do not have to be coordinated for the upper bound.
-/

namespace Erdos195.Switch.Ledge

variable {p : Ranking} {N : ℕ} {a b f y u v i : ℤ}

/-- Require only the nearer site and a payment within the ray.
The fourth site is allowed instead of the third. -/
def Bill (p : Ranking) (N : ℕ) (f : ℤ) : Prop :=
  ∀ x y, x%2 = f → y%2 ≠ f → 0 ≤ x → x < y → p y < N →
    p x < N ∧ (p (2*y-x) < N ∨ p (3*y-2*x) < N)

/-- The same law in child coordinates. -/
structure Sweep (p : Ranking) (N : ℕ) (f : ℤ) : Prop where
  bit : f = 0 ∨ f = 1
  fill : ∀ t : ℤ, child p (1-f) (t-1) < N → Zone (child p f) N 0 (2*t-2*f)

theorem Sweep.bill (h : Sweep p N f) : Bill p N f := by
  intro x y hx hy hz ht ho
  have hb := h.bit
  have hc : child p (1-f) (y/2+1-1) < N := by
    unfold child
    rwa [show 2*(y/2+1-1)+(1-f) = y by omega]
  have H := h.fill _ hc
  have h₁ := H (x/2) (by omega) (by omega)
  have h₂ := H ((2*y-x)/2) (by omega) (by omega)
  unfold child at h₁ h₂
  rw [show 2*(x/2)+f = x by omega] at h₁
  rw [show 2*((2*y-x)/2)+f = 2*y-x by omega] at h₂
  exact ⟨h₁,.inl h₂⟩

theorem Bill.sweep (h : Bill p N f) (hf : f = 0 ∨ f = 1) : Sweep p N f := by
  refine ⟨hf, ?_⟩
  intro t hy z hz hu
  let y := 2*(t-1)+(1-f)
  change p y < N at hy
  have hb : y%2 ≠ f := by unfold y; omega
  have he : z ≤ y-f := by unfold y; omega
  change p (2*z+f) < N
  by_cases hx : 2*z+f < y
  · exact (h _ _ (by omega) hb (by omega) hx hy).1
  let x := 2*y-(2*z+f)
  obtain ⟨_,hc | hd⟩ := h x y (by unfold x; omega) hb
    (by unfold x; omega) (by unfold x; omega) hy
  · rwa [show 2*y-x = 2*z+f by unfold x; omega] at hc
  · exact (h (2*z+f) _ (by omega) (by unfold x; omega) (by omega)
      (by unfold x; omega) hd).1

theorem Lane_sweep (h : Lane p N f) : Sweep p N f := ⟨h.bit,fun _ => h.double⟩

/-- Only test a ray with at least five consecutive initial points
and its opposite anchor present. -/
def Screen (p : Ranking) (N : ℕ) : Prop :=
  Nodes (fun q => Zone q N 1 5 → ∃ f, Sweep q N f) p

def Bare (p : Ranking) (N : ℕ) : Prop :=
  Screen p N ∧ Screen (back p) N

theorem loose_bare (w : Loose p N) : Bare p N := by
  have H {q : Ranking} (h : Nodes (fun r => Watch r N) q) : Screen q N := by
    intro k r hr hu hz
    obtain ⟨f,hf⟩ := (h k r hr hu).run (.inr hz)
    exact ⟨f, Lane_sweep hf⟩
  exact ⟨H w.1,H w.2⟩

theorem Bare.mirror (w : Bare p N) : Bare (back p) N :=
  ⟨w.2, by rw [back_back]; exact w.1⟩

theorem Bare.down (w : Bare p N) (hi : i = 0 ∨ i = 1) : Bare (child p i) N := by
  refine ⟨Nodes.down w.1 hi,?_⟩
  rw [back_child]
  exact Nodes.down w.2 (by omega)

theorem Screen.down (w : Screen p N) (hi : i = 0 ∨ i = 1) : Screen (child p i) N :=
  Nodes.down w hi

theorem Screen.use (w : Screen p N) (z : Zone p N a b) (ha : 1 ≤ a) (hb : 5 ≤ b) :
    ∃ f, Sweep p N f := Nodes.root w (z.trim ha hb)

theorem Sweep.project (h : Sweep p N f) (z : Zone p N a b)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hp : Peak (child p (1-f)) N u)
    (hv : v ≤ 2*u-2*f) : Zone (child p f) N ((a+f)/2) v := by
  obtain ⟨x,hx,hp⟩ := hp
  have hh : child p (1-f) (x+1-1) < N := by simpa using hp
  have := h.bit
  exact (z.down h.bit).join ((h.fill _ hh).trim le_rfl (by omega)) (by omega) le_rfl

theorem Sweep.push (h : Sweep p N f) (z : Zone p N a b) (ha : 0 ≤ a) (hb : 2 ≤ b)
    (hv : v ≤ 2*((b+f)/2)-2*f) :
    Zone (child p f) N ((a+f)/2) v := by
  have hf := h.bit
  apply h.project z ha (by omega) _ hv
  exact (z.down (by omega : 1-f = 0 ∨ 1-f = 1)).peak (by omega) (by omega) (by omega)

end Erdos195.Switch.Ledge
