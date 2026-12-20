import Erdos195.RotorScene
import Mathlib.Tactic.Linarith

/-! # Synchronizing all finitely many starting comparisons -/

namespace Erdos195.Rotor

variable {p : Ranking} {k W : ℕ} {n J : ℤ}

/-- The feasible grid lies in the square `[0,540]²`. Require only
three comparisons per grid point; the fourth colour is used later. -/
theorem Pool.grid (hw : Pool k W) (hk : 0 < k)
    (A B C : ℤ → ℤ → ℤ → Prop)
    (h : ∀ t u, Pair t u → Try k W (A t u) ∧ Try k W (B t u) ∧ Try k W (C t u)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < W ∧ ∀ t u, Pair t u → A t u i ∧ B t u i ∧ C t u i := by
  let gate := fun (F : ℤ → ℤ → ℤ → Prop) (r : Box) (i : ℤ) =>
    Pair r.1.val r.2.val → F r.1.val r.2.val i
  have yes : Try k W (fun _ => True) := Try.trivial hk (by simp)
  have he (r : Box) : Try k W (gate A r) ∧ Try k W (gate B r) ∧
      Try k W (gate C r) ∧ Try k W (fun _ => True) := by
    by_cases ok : Pair r.1.val r.2.val
    · simpa only [gate,ok,true_implies] using And.intro (h _ _ ok).1
        ⟨(h _ _ ok).2.1,(h _ _ ok).2.2,yes⟩
    simp only [gate,ok,false_implies]
    exact ⟨yes,yes,yes,yes⟩
  obtain ⟨i,hi,hj,hs⟩ := hw.four (A := gate A) (B := gate B) (C := gate C)
    (D := fun _ _ => True) he
  refine ⟨i,hi,hj,fun t u ht => ?_⟩
  have bounds : 0 ≤ t ∧ t ≤ 540 ∧ 0 ≤ u ∧ u ≤ 540 := by unfold Pair at ht; omega
  have all := hs (⟨t.toNat,by omega⟩,⟨u.toNat,by omega⟩)
  simp only [gate,Int.toNat_of_nonneg bounds.1,Int.toNat_of_nonneg bounds.2.2.1,
    ht,true_implies] at all
  exact ⟨all.1,all.2.1,all.2.2.1⟩

namespace Scene

variable (f : Scene p k W n J)

abbrev First (u : ℤ) := p (f.A u) < p (-f.N)
abbrev Second (t u : ℤ) := p (f.B t u) < p (f.Y u)
abbrev Third (t u r : ℤ) := p (f.C t u r) < p (f.Z t u)

def Charged (i : ℤ) :=
  ∀ t u : ℤ, Pair t u →
    f.First (u*f.m+i) ∧ f.Second (t*f.m+i) (u*f.m+i) ∧
    f.Third (t*f.m+i) (u*f.m+i) (3*(t-u)*f.m+i)

theorem angle {t u i : ℤ} (h : Pair t u) (hi : 0 ≤ i) (hj : i < W) :
    Angle W f.m (t*f.m+i) (u*f.m+i) := by
  obtain ⟨a,b,c,d⟩ := h
  have hm : 0 ≤ f.m := by have := f.size; omega
  unfold Angle
  have h₁ := mul_le_mul_of_nonneg_right a hm
  have h₂ := mul_le_mul_of_nonneg_right b hm
  have h₃ := mul_le_mul_of_nonneg_right c hm
  have h₄ := mul_le_mul_of_nonneg_right d hm
  rw [sub_mul] at h₃
  rw [mul_assoc,sub_mul] at h₄
  omega

theorem hit (t u : ℤ) {i : ℤ} (hi : 0 ≤ i) (hj : i < W) :
    Hit W (t*f.m+i) (u*f.m+i) (3*(t-u)*f.m+i) := by
  rw [mul_assoc,sub_mul]
  unfold Hit
  omega

theorem charge : ∃ i : ℤ, 0 ≤ i ∧ i < W ∧ f.Charged i := by
  apply f.pool.grid f.pos (fun _ u i => f.First (u*f.m+i))
    (fun t u i => f.Second (t*f.m+i) (u*f.m+i))
    (fun t u i => f.Third (t*f.m+i) (u*f.m+i) (3*(t-u)*f.m+i))
  intro t u hu
  refine ⟨?_,?_,?_⟩
  · exact trial f.inj f.avoid (fun i => f.A (u*f.m+i)) (fun _ => -f.N) (-4) 0
      (by unfold Tilt; decide) (by intro i; unfold A; constructor <;> ring)
      (fun _ hi hj => f.winA (f.angle hu hi hj))
  · exact trial f.inj f.avoid (fun i => f.B (t*f.m+i) (u*f.m+i))
      (fun i => f.Y (u*f.m+i)) 12 8 (by unfold Tilt; decide)
      (by intro i; unfold B Y X; constructor <;> ring)
      (fun _ hi hj => f.winB (f.angle hu hi hj))
  exact trial f.inj f.avoid (fun i => f.C (t*f.m+i) (u*f.m+i) (3*(t-u)*f.m+i))
    (fun i => f.Z (t*f.m+i) (u*f.m+i)) (-4) 0 (by unfold Tilt; decide)
    (by intro i; unfold C Z; constructor <;> ring)
    (fun _ hi hj => f.winC (f.angle hu hi hj) (f.hit t u hi hj))

end Scene
end Erdos195.Rotor
