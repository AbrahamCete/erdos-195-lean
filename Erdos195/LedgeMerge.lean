import Erdos195.LedgeLimit

/-!
# Assembly on the two parity children without temporal constraints

An indicator clock suffices. The resulting masks can subsequently
be read in arbitrary chronology; this part controls only membership.
-/

namespace Erdos195.Switch.Ledge

variable {p q : Ranking} {N M K L : ℕ} {a b t u f X : ℤ}

def Paired (p : Ranking) (N : ℕ) :=
  Mixed p N → ∃ f, Sweep p N f ∧ Sweep (back p) N f

/-- Use opposite raw preferences, at every mixed node. -/
def Solid (p : Ranking) (N : ℕ) := Nodes (fun q => Paired q N) p

theorem tight_solid (w : Tight p N) : Solid p N := by
  intro k r hr hu hm
  obtain ⟨f,h,g⟩ := w _ _ hr hu hm
  exact ⟨f,Lane_sweep h.toLane,Lane_sweep g.toLane⟩

namespace Solid

theorem mirror (w : Solid p N) : Solid (back p) N := by
  apply Nodes.mirror
  intro k r hr hu hm
  have H := hm.mirror
  rw [back_back] at H
  obtain ⟨f,h,g⟩ := w _ _ hr hu H
  rw [back_back]
  exact ⟨f,g,h⟩

theorem screen (w : Solid p N) : Screen p N := by
  intro k r hr hu hz
  obtain ⟨f,h,_⟩ := w _ _ hr hu ⟨⟨-1, by decide, hz _ le_rfl (by decide)⟩,
    ⟨0, le_rfl, hz _ (by decide) (by decide)⟩⟩
  exact ⟨f,h⟩

theorem bare (w : Solid p N) : Bare p N := ⟨w.screen,w.mirror.screen⟩

theorem of_children (h : Paired p N) (hs : ∀ i : ℤ, i = 0 ∨ i = 1 → Solid (child p i) N) :
    Solid p N := by
  intro k r hr hu
  cases k with
  | zero =>
    rw [pow_zero] at hu
    rwa [show zoom p 0 r = p by funext x; unfold zoom; rw [pow_zero]; congr 1; omega]
  | succ k =>
    rw [pow_succ] at hu
    have H := hs (r%2) (by omega) k (r/2) (by omega) (by omega)
    rw [show zoom (child p (r%2)) k (r/2) = zoom p (k+1) r by
      funext x
      simp only [child,zoom]
      congr 1
      rw [pow_succ]
      have : (2:ℤ)^k*2*x = 2*(2^k*x) := by ring
      omega] at H
    exact H

theorem transfer (w : Solid p N) (he : ∀ x, p x < N ↔ q x < M) : Solid q M := by
  have H {v u : Ranking} {f : ℤ} (hv : ∀ x, v x < N ↔ u x < M)
      (hf : Sweep v N f) : Sweep u M f := by
    refine ⟨hf.bit,?_⟩
    intro y hy z hz hu
    exact (hv _).mp (hf.fill _ ((hv _).mpr hy) _ hz hu)
  rintro k r hr hu ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩
  obtain ⟨g,hg,hg'⟩ := w k r hr hu ⟨⟨x,hx,(he _).mpr hx'⟩,y,hy,(he _).mpr hy'⟩
  exact ⟨g,H (fun _ => he _) hg,H (fun _ => he _) hg'⟩

end Solid

def Mask (a b : ℤ) := ∃ (p : Ranking) (K : ℕ), Box p 1 K ∧ Solid p 1 ∧ Zone p 1 a b

def braid (f : ℤ) (p q : Ranking) : Ranking :=
  fun x => if x%2 = f then p (x/2) else q (x/2)

namespace braid

theorem fast (hf : f = 0 ∨ f = 1) (p q : Ranking) : child (braid f p q) f = p := by
  funext x
  unfold child braid
  rw [ite_eq_left (by omega),show (2*x+f)/2 = x by omega]

theorem slow (hf : f = 0 ∨ f = 1) (p q : Ranking) :
    child (braid f p q) (1-f) = q := by
  funext x
  unfold child braid
  rw [ite_eq_right (by omega),show (2*x+(1-f))/2 = x by omega]

theorem join (hf : f = 0 ∨ f = 1)
    (hp : Solid p 1) (hq : Solid q 1) (hX : ∀ x, p x < 1 → -X ≤ x)
    (hY : Box q 1 K) (z : Zone p 1 t (2*(K:ℤ)+2)) (w : Zone q 1 a u)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (ha : 2*X-2*f ≤ a) : Solid (braid f p q) 1 := by
  apply Solid.of_children
  · intro _
    refine ⟨f,⟨hf,?_⟩,⟨hf,?_⟩⟩
    · intro y hy
      rw [slow hf] at hy
      rw [fast hf]
      have H := hY _ hy
      exact z.trim ht (by omega)
    · intro y hy
      rw [← back_child _ f] at hy
      have HH := back_child (braid f p q) (1-f)
      rw [show 1-(1-f) = f by omega, slow hf] at HH
      rw [← HH]
      rw [fast hf] at hy
      unfold back at hy
      have H := hX _ hy
      exact w.mirror.trim hu (by omega)
  · intro i hi
    by_cases h : i = f
    · rwa [h, fast hf]
    · rwa [show i = 1-f by omega, slow hf]

theorem bound (hp : Box p 1 M) (hq : Box q 1 K) :
    Box (braid f p q) 1 (2*(M+K)+1) := by
  intro x hx
  unfold braid at hx
  split at hx
  · have := hp _ hx
    omega
  · have := hq _ hx
    omega

theorem cover {n m : ℤ} (hf : f = 0 ∨ f = 1)
    (z : Zone p 1 t (2*(K:ℤ)+2)) (w : Zone q 1 a u) (hK : Box q 1 K)
    (ht : (n+f)/2 ≤ t) (ha : (n+1-f)/2 ≤ a)
    (hu : (m+f)/2 ≤ u) (hg : 0 ≤ a) : Zone (braid f p q) 1 n m := by
  have hm : u ≤ K+1 := by
    by_contra ht
    have := hK ((K:ℤ)+1) (w _ (by omega) (by omega))
    omega
  intro x hl hr
  unfold braid
  split
  · exact z _ (by omega) (by omega)
  · exact w _ (by omega) (by omega)

end braid

end Erdos195.Switch.Ledge
