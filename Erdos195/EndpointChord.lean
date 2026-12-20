import Erdos195.EndpointLocal

/-!
# An effective obstruction to two consecutive alternating meshes

Under the odd-step four guard, alternation at steps 1 and 2 would
place an entire interval of one parity before any nearby slow point.
-/

namespace Erdos195.Endpoint
open Chord

variable {p : Ranking} {x y L U : ℤ}

private theorem one : Dyadic 1 := ⟨0,by simp⟩

def toll (G : ℕ) : ℤ := 6*(G:ℤ)^2

theorem toll_nonneg (G : ℕ) : 0 ≤ toll G := by unfold toll; positivity

theorem bridge (hp : Function.Injective p) (h : Flat p L U 2)
    (h4 : Guard p L U 2) {G : ℕ} (hg : 0 < G)
    (hx : Core L U (toll G) x) (hy : Core L U (toll G) y)
    (ho : (y-x)%2 = 1) (ht : |y-x| ≤ (G:ℤ)) (hf : Fast p 1 x) : p x < p y := by
  have hh : toll G = 3*1*(G:ℤ)*↑(2*G:ℕ) := by unfold toll; push_cast; ring
  rw [hh] at hx hy
  exact sweep h hp h4 (by decide : (0:ℤ) < 1) one (by decide) (by omega)
    (by decide : (1:ℤ) ≤ 1) (h.unit hp (by decide) one.twice (by decide)) _
    _ _ (y-x) hx hy (by omega) ho ht (by omega) hf

theorem slow (hp : Function.Injective p) (h : Flat p L U 2)
    (h4 : Guard p L U 2) {T : ℕ} (ht : 0 < T)
    (hy : Core L U (toll (2*T) + 2*T) y) (hs : ¬ Fast p 1 y) : T ≤ p y := by
  let z (i : ℕ) := y + 2*(i:ℤ)+1
  have early (i : Fin T) : p (z i) < p y := by
    have hz : Core L U (toll (2*T)) (z i) := by
      unfold Core Band z at *
      omega
    have hc : Core L U (toll (2*T)) y := hy.relax (by omega)
    have hf := (h.toggle (by decide) one (by decide)
      (hc.band (toll_nonneg _)) (hz.band (toll_nonneg _))
      (show z i = y + 1*(2*(i:ℤ)+1) by unfold z; omega) (by omega)).mpr hs
    apply bridge hp h h4 (G := 2*T) (by omega) hz hc _ _ hf
    · unfold z; omega
    unfold z; rw [abs_le]; omega
  let g (i : Fin T) : Fin (p y) := ⟨p (z i), early i⟩
  have hi : Function.Injective g := by
    intro i j he
    have h' : z i = z j := hp (congrArg Fin.val he)
    unfold z at h'
    exact Fin.ext (by omega)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

/-- A rank-dependent radius in the coordinates of the chosen lattice. -/
def radius (p : Ranking) (x : ℤ) : ℤ :=
  let T := max (p x) (p (x+1)) + 1
  toll (2*T) + 2*T + 1

theorem radius_pos (p : Ranking) (x : ℤ) : 0 < radius p x := by
  unfold radius
  dsimp only
  have := toll_nonneg (2 * (max (p x) (p (x+1)) + 1))
  omega

theorem not_flat (hp : Function.Injective p)
    (hx : Core L U (radius p x) x) (h4 : Guard p L U 2) :
    ¬ Flat p L U 2 := by
  intro h
  let T := max (p x) (p (x+1)) + 1
  have h₀ : 0 < T := by unfold T; omega
  change Core L U (toll (2*T) + 2*T + 1) x at hx
  by_cases hf : Fast p 1 x
  · have hs : ¬ Fast p 1 (x+1) :=
      (h x 1 (hx.band (by have := toll_nonneg (2*T); omega)) (by decide) one (by decide)).mp hf
    have hc : Core L U (toll (2*T) + 2*T) (x+1) := by unfold Core Band at *; omega
    have := slow hp h h4 h₀ hc hs
    unfold T at this
    omega
  have := slow hp h h4 h₀ (hx.relax (by omega)) hf
  unfold T at this
  omega

end Erdos195.Endpoint
