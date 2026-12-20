import Erdos195.Butterfly
import Erdos195.Binary

/-!
# Classification by a parity sandwich at every dyadic node

One parity consists of a spatial initial segment before the entire
other parity, and a final segment after it. Either segment may be empty.
This local requirement at all scales is necessary and sufficient.
-/

namespace Erdos195

def Sandwich (R : RelationZ) : Prop :=
  ∃ (j : ℤ) (A : ℤ → Prop), 0 ≤ j ∧ j < 2 ∧
    (∀ x y, x ≤ y → A y → A x) ∧
    ∀ x y : ℤ, x%2 = j → y%2 ≠ j → (R x y ↔ A x)

namespace Directional

variable {R : RelationZ}

private theorem lower (h : Directional R) {j : ℤ} (hp : Phase R j)
    {x : ℤ} (hx : x%2 = j) (n : ℕ) (he : R (x+2*n) (x+2*n+1)) :
    R x (x+1) := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    apply ih
    let y : ℤ := x+2*n
    have hu : R (y+2) (y+2+1) := by
      simpa only [Nat.cast_succ, mul_add, mul_one, ← add_assoc, y] using he
    have hr := (h.complete_row hp (x := y+2) (by unfold y; omega)
      (d := -1) (by decide)).mpr hu
    change R y (y+1)
    exact (h.either y (d := 1) (by decide)).resolve_right
      (h.asymm (by rwa [show y+2*1 = y+2 by omega,
        show y+1 = y+2+(-1) by omega]))

theorem sandwich (h : Directional R) : Sandwich R := by
  obtain ⟨j,hp⟩ := h.phase
  let A (x : ℤ) := ∃ z : ℤ, x ≤ z ∧ z%2 = j ∧ R z (z+1)
  refine ⟨j,A,hp.1,hp.2.1,?_,?_⟩
  · rintro x y hxy ⟨z,hz,hj,he⟩
    exact ⟨z,hxy.trans hz,hj,he⟩
  · intro x y hx hy
    have hh := h.complete_row hp hx (d := y-x) (by omega)
    rw [add_sub_cancel] at hh
    rw [hh]
    refine ⟨fun he => ⟨x,le_rfl,hx,he⟩,?_⟩
    rintro ⟨z,hz,hj,he⟩
    apply h.lower hp hx ((z-x)/2).toNat
    rwa [show x+2*(((z-x)/2).toNat:ℤ) = z by omega]

end Directional

namespace Sandwich

variable {R : RelationZ}

/-- At odd steps even the first two rises are determined by the two
endpoints, with the jump pointing out of the initial segment. -/
theorem jumps (h : Sandwich R) (hl : Line R) :
    ∃ (j : ℤ) (A : ℤ → Prop), 0 ≤ j ∧ j < 2 ∧
      (∀ x y, x ≤ y → A y → A x) ∧
      ∀ x d : ℤ, d%2 = 1 →
        (Directional.Jump R x d ↔ x%2 = j ∧ A x ∧ ¬ A (x+2*d)) := by
  obtain ⟨j,A,h₀,h₁,ha,hr⟩ := h
  refine ⟨j,A,h₀,h₁,ha,?_⟩
  intro x d ho
  unfold Directional.Jump
  by_cases hx : x%2 = j
  · rw [hr x (x+d) hx (by omega), hl.flip (by omega : x+2*d ≠ x+d),
      hr (x+2*d) (x+d) (by omega) (by omega)]
    simp [hx]
  · have hy : (x+d)%2 = j := by omega
    rw [hl.flip (by omega : x+d ≠ x), hr _ _ hy hx,
      hr (x+d) (x+2*d) hy (by omega)]
    simp [hx]

end Sandwich

/-- An exact normal form for directional orders on all the integers. -/
theorem directional_iff {R : RelationZ} (hl : Line R) :
    Directional R ↔ ∀ (k : ℕ) (r : ℤ),
      Sandwich (fun x y => R (r+2^k*x) (r+2^k*y)) := by
  constructor
  · exact fun h k r => (h.affine r (show (0:ℤ) < 2^k by positivity)).sandwich
  · intro hs
    have jump (x d : ℤ) (hd : d ≠ 0) (hj : Directional.Jump R x d) :
        0 < d ∧ ¬ R (x+2*d) (x+3*d) := by
      obtain ⟨k,r,a,b,_,_,hp,hx,hy⟩ := first_split 0 d (Ne.symm hd)
      let t := b-a
      have he : d = 2^k*t := by unfold t; rw [mul_sub]; omega
      have ho : t%2 = 1 := by unfold t; omega
      let S : RelationZ := fun u v => R (x+2^k*u) (x+2^k*v)
      have hl' : Line S := hl.pull (s := fun u => x+2^k*u)
        (fun _ _ h => mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) (add_left_cancel h))
      obtain ⟨j,A,_,_,ha,ht⟩ := (hs k x).jumps hl'
      have hj' : Directional.Jump S 0 t := by
        simpa only [Directional.Jump,S,mul_zero,add_zero,zero_add,← he,
          show (2:ℤ)^k*(2*t) = 2*d by rw [he]; ring] using hj
      obtain ⟨hj₀,h₀,hn⟩ := (ht 0 t ho).mp hj'
      have ht₀ : 0 < t := by
        by_contra ht₀
        exact hn (ha _ _ (by omega) h₀)
      refine ⟨by rw [he]; positivity,?_⟩
      intro hr
      have hj'' : Directional.Jump S t t := by
        unfold Directional.Jump S
        rw [show (2:ℤ)^k*(t+t) = 2*d by rw [he]; ring,
          show (2:ℤ)^k*(t+2*t) = 3*d by rw [he]; ring,← he]
        exact ⟨hj.2,hr⟩
      have := ((ht t t ho).mp hj'').1
      omega
    refine ⟨hl,?_,fun x d hd hy hz => (jump x d hd.ne' ⟨hy,hz⟩).2⟩
    intro x d hd hy hz
    have h₀ : Directional.Jump R (x+2*d) (-d) := by
      unfold Directional.Jump
      rw [show x+2*d+ -d = x+d by omega,show x+2*d+2*(-d) = x by omega]
      exact ⟨hy,hz⟩
    have := (jump _ _ (by omega) h₀).1
    omega

end Erdos195
