import Erdos195.WindowJump
import Erdos195.ShortCalm

/-!
# A linear-size sample for the left phase

Four disjoint candidate intervals suffice: only three lines must
be protected (one at step 1 and two at step 2).
-/

namespace Erdos195.Direction.Tier
open Directional

variable {R : RelationZ} {L H B D : ℤ}

private theorem spoiled (w : Tier R L H) {a b : ℤ}
    (hl : L ≤ a) (hu : b ≤ H) (hc : ¬ Calm R a b) :
    ∃ x d : ℤ, a ≤ x ∧ x+2*d ≤ b ∧ 0 < d ∧ d ≤ 2 ∧ Jump R x d := by
  by_contra ht
  apply hc
  refine ⟨w.restrict hl hu,?_⟩
  intro x d hx hd hd' hx'
  exact ⟨fun h₀ h₁ => ht ⟨x,d,hx,hx',hd,hd',h₀,h₁⟩,
    fun hn => (w.either (hl.trans hx) hd (by omega) (hx'.trans hu)).resolve_right hn⟩

private def tag (x d : ℤ) : ℤ := if d = 1 then 0 else 1+x%2

private theorem diff (ha : Alone R B) {x y d e : ℤ}
    (hx : -B ≤ x) (hxy : x < y) (hy : y ≤ B) (hb : 2 ≤ B)
    (hd : 0 < d) (hd' : d ≤ 2) (he : 0 < e) (he' : e ≤ 2)
    (hj : Jump R x d) (hk : Jump R y e) : tag x d ≠ tag y e := by
  intro ht
  unfold tag at ht
  have heq : d = e := by split_ifs at ht <;> omega
  subst e
  apply hxy.ne (ha _ _ _ hx (by omega) (by omega) hy hd (by omega) (by omega) _ hj hk)
  split at ht
  · subst d; exact one_dvd _
  · rw [show d = 2 by omega]
    omega

theorem sample (w : Tier R L H) (hd : 0 < D)
    (hl : L ≤ -1750*D) (hu : 1750*D ≤ H) :
    ∃ a : ℤ, -25*D ≤ a ∧ a+5*D ≤ -2*D ∧ Calm R a (a+5*D) := by
  by_contra hn
  have h (a : ℤ) (ha : -25*D ≤ a) (ha' : a+5*D ≤ -2*D) :=
    w.spoiled (a := a) (b := a+5*D) (by omega) (by omega) (fun hc => hn ⟨a,ha,ha',hc⟩)
  obtain ⟨x,d,hx,hx',hd₀,hd₁,hj⟩ := h (-25*D) (by omega) (by omega)
  obtain ⟨y,e,hy,hy',he₀,he₁,hk⟩ := h (-19*D) (by omega) (by omega)
  obtain ⟨z,f,hz,hz',hf₀,hf₁,hm⟩ := h (-13*D) (by omega) (by omega)
  obtain ⟨u,g,hv,hv',hg₀,hg₁,hp⟩ := h (-7*D) (by omega) (by omega)
  have hc := w.alone (B := 25*D) (by omega) (by omega)
  have hb : 2 ≤ 25*D := by omega
  have h₀ := diff hc (by omega) (by omega) (by omega) hb hd₀ hd₁ he₀ he₁ hj hk
  have h₁ := diff hc (by omega) (by omega) (by omega) hb hd₀ hd₁ hf₀ hf₁ hj hm
  have h₂ := diff hc (by omega) (by omega) (by omega) hb hd₀ hd₁ hg₀ hg₁ hj hp
  have h₃ := diff hc (by omega) (by omega) (by omega) hb he₀ he₁ hf₀ hf₁ hk hm
  have h₄ := diff hc (by omega) (by omega) (by omega) hb he₀ he₁ hg₀ hg₁ hk hp
  have h₅ := diff hc (by omega) (by omega) (by omega) hb hf₀ hf₁ hg₀ hg₁ hm hp
  have bd (p r : ℤ) : 0 ≤ tag p r ∧ tag p r ≤ 2 := by unfold tag; split <;> omega
  have ax := bd x d
  have ay := bd y e
  have az := bd z f
  have au := bd u g
  omega

private theorem back (w : Tier R L H) (ha : Alone R B)
    {x d : ℤ} (hx : x ≤ B) (hd : 0 < d) (hd' : d ≤ B) (ho : d%2 = 1) (hL : L ≤ -B) (hH : B ≤ H)
    (hj : Jump R x d) (n : ℕ) (hl : -B ≤ x-2*d*n) :
    R (x-2*d*n) (x-2*d*n+d) := by
  induction n with
  | zero => simpa using hj.1
  | succ n ih =>
    rw [show x-2*d*((n+1:ℕ):ℤ) = x-2*d*n-2*d by push_cast; ring] at hl ⊢
    let a := x-2*d*n-d
    have hu : a < x := by
      have : 0 ≤ 2*d*(n:ℤ) := by positivity
      unfold a
      omega
    have hu' : a+d ≤ x := by
      have : 0 ≤ 2*d*(n:ℤ) := by positivity
      unfold a
      omega
    have hh : -B ≤ a-d := by unfold a; omega
    have hn : ¬R a (a+d) := by
      intro ht
      have hj' : Jump R a d := by
        unfold Jump
        rw [show a+d = x-2*d*n by unfold a; ring,
          show a+2*d = x-2*d*n+d by unfold a; ring]
        exact ⟨by simpa only [a,sub_add_cancel] using ht,ih (by omega)⟩
      exact hu.ne (ha a x d (by omega) (by omega) (by omega) hx hd hd' (by omega)
        ⟨2*(n:ℤ)+1,by unfold a; ring⟩ hj' hj)
    have he := w.either (a := a-d) (by omega) hd (by omega) (by omega)
    rw [show a-d+d = a by omega, show a-d+2*d = a+d by omega] at he
    rw [show x-2*d*n-2*d = a-d by unfold a; omega,sub_add_cancel]
    exact he.resolve_right hn

def PhaseOn (R : RelationZ) (D j : ℤ) := 0 ≤ j ∧ j < 2 ∧
  ∀ x d : ℤ, -D ≤ x → x ≤ D → 0 < d → d ≤ D → d%2 = 1 → Jump R x d → x%2 = j

theorem phase (w : Tier R L H) (hd : 0 < D)
    (hl : L ≤ -1750*D) (hu : 1750*D ≤ H) : ∃ j, PhaseOn R D j := by
  obtain ⟨a,ha,ha',hc⟩ := w.sample hd hl hu
  obtain ⟨j,h₀,h₁,hp⟩ := hc.parity
  refine ⟨j,h₀,h₁,?_⟩
  intro x d hx hx' he he' ho hj
  let n := ((x-(a+D))/(2*d)).toNat
  have hn : (n:ℤ) = (x-(a+D))/(2*d) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have hr := Int.emod_add_mul_ediv (x-(a+D)) (2*d)
  rw [← hn] at hr
  have hm := Int.emod_nonneg (x-(a+D)) (by omega : 2*d ≠ 0)
  have hm' := Int.emod_lt_of_pos (x-(a+D)) (by omega : 0 < 2*d)
  have hy := w.back (w.alone (B := 25*D) (by omega) (by omega))
    (by omega) he (by omega) ho (by omega) (by omega) hj n (by omega)
  have hy' := (hp _ (by omega) (by omega)).mp
    ((hc.chord he ho (by omega) (by omega) (by omega)).mp hy)
  rw [mul_assoc] at hy'
  omega

end Erdos195.Direction.Tier
