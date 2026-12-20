import Erdos195.StretchPhase

/-!
# The two-scale argument for complete rows

A final segment of a directional order invariant under reflection
about 1/2 and signed dilation by -3 about 1/2 is constant. Apply
this inside the opposite parity. Only left-end information is used.
-/

namespace Erdos195.Directional

variable {R : RelationZ} {j x d : ℤ}

private theorem far_edge (h : Directional R) (hp : Phase R j) (ho : d%2 = 1) :
    ∃ B : ℤ, ∀ y ≤ B, y%2 = j → R y (y+d) := by
  by_cases hd : 0 < d
  · obtain ⟨B,hB⟩ := hp.2.2 d hd ho
    exact ⟨B,fun y hy hj => (hB y hy).mpr hj⟩
  · obtain ⟨B,hB⟩ := hp.2.2 (-d) (by omega) (by omega)
    refine ⟨B,fun y hy hj => (h.reflect_edge hp hj ho).mpr ?_⟩
    simpa only [← sub_eq_add_neg] using (hB y hy).mpr hj

private def Copies (R : RelationZ) (j d e : ℤ) := e%2 = 1 ∧
  ∀ y : ℤ, y%2 = j → (R y (y+e) ↔ R y (y+d))

private theorem grow (h : Directional R) (hp : Phase R j)
    {e : ℤ} (hc : Copies R j d e) : Copies R j d (-(3*e)) := by
  refine ⟨by have := hc.1; omega,?_⟩
  intro y hy
  rw [← sub_eq_add_neg, ← h.reflect_edge hp hy (d := 3*e) (by have := hc.1; omega),
    h.triple_edge hp hy hc.1, hc.2 y hy]

/-- Reflection and signed dilation leave no nonconstant final segment. -/
theorem invariant_segment (h : Directional R) (A : ℤ → Prop)
    (up : ∀ u v, A u → R u v → A v)
    (mirror : ∀ u, A (1-u) ↔ A u)
    (stretch : ∀ u, A (2-3*u) ↔ A u) (u v : ℤ) (hu : A u) : A v := by
  by_contra hv
  obtain ⟨j,hp⟩ := h.phase
  obtain ⟨hu₀,hu₁⟩ := hp
  have hj : Phase R j := ⟨hu₀,hu₁⟩
  have hj' := hu₁.1
  obtain ⟨a,ha,ha',ha₀⟩ : ∃ a : ℤ, A a ∧ a%2 = j ∧ a ≤ 0 := by
    obtain ⟨b,hb,hb'⟩ : ∃ b : ℤ, A b ∧ b%2 = j := by
      by_cases hj : u%2 = j
      · exact ⟨u,hu,hj⟩
      · exact ⟨1-u,(mirror _).mpr hu,by omega⟩
    by_cases hn : b ≤ 0
    · exact ⟨b,hb,hb',hn⟩
    · exact ⟨2-3*b,(stretch _).mpr hb,by omega,by omega⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℤ, ¬A b ∧ b%2 ≠ j := by
    by_cases he : v%2 = j
    · exact ⟨1-v,mt (mirror _).mp hv,by omega⟩
    · exact ⟨v,hv,he⟩
  obtain ⟨B,hB⟩ := h.far_edge hj (d := b-a) (by omega)
  have amplify (n : ℕ) :
      ∃ s t : ℤ, s ≤ -(n:ℤ) ∧ s%2 = j ∧ A s ∧ ¬A t ∧ Copies R j (b-a) (t-s) := by
    induction n with
    | zero => exact ⟨a,b,by omega,ha',ha,hb,by omega,fun _ _ => Iff.rfl⟩
    | succ n ih =>
      obtain ⟨s,t,hs,hs',hs₁,ht,hc⟩ := ih
      refine ⟨2-3*(2-3*s),2-3*(2-3*t),by omega,by omega,
        (stretch _).mpr ((stretch _).mpr hs₁),mt (stretch _).mp (mt (stretch _).mp ht),?_⟩
      rw [show 2-3*(2-3*t)-(2-3*(2-3*s)) = -(3*(-(3*(t-s)))) by omega]
      exact h.grow hj (h.grow hj hc)
  obtain ⟨s,t,hs,hs',hs₁,ht,hc⟩ := amplify (-B).toNat
  have he := (hc.2 s hs').mpr (hB s (by omega) hs')
  exact ht (up s t hs₁ (by simpa using he))

/-- The comparison at a left-preferred integer is independent of the
other endpoint, provided it has opposite parity. -/
theorem complete_row (h : Directional R) (hp : Phase R j)
    (hx : x%2 = j) (ho : d%2 = 1) : R x (x+d) ↔ R x (x+1) := by
  let A (y : ℤ) := R x (x-1+2*y)
  have m (y : ℤ) : A (1-y) ↔ A y := by
    unfold A
    rw [show x-1+2*(1-y) = x-(2*y-1) by omega,show x-1+2*y = x+(2*y-1) by omega]
    exact (h.reflect_edge hp hx (by omega)).symm
  have s (y : ℤ) : A (2-3*y) ↔ A y := by
    unfold A
    rw [show x-1+2*(2-3*y) = x-3*(2*y-1) by omega,show x-1+2*y = x+(2*y-1) by omega,
      ← h.reflect_edge hp hx (d := 3*(2*y-1)) (by omega)]
    exact h.triple_edge hp hx (by omega)
  have t := (h.affine (x-1) (show (0:ℤ) < 2 by decide)).invariant_segment A
    (fun _ _ => h.trans) m s
  have iff' : A ((d+1)/2) ↔ A 1 := ⟨t _ _, t _ _⟩
  unfold A at iff'
  rwa [show x-1+2*((d+1)/2) = x+d by omega, show x-1+2*1 = x+1 by omega] at iff'

end Erdos195.Directional
