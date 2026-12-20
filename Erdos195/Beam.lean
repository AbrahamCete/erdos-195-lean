import Erdos195.Cascade

/-!
# Opposite priority at every node of a signed affine lattice

This part of the proof does not use a time order. Separate exceptions
at each node allow for the isolated reversed comparisons of clean rays.
-/

namespace Erdos195.Cascade

/-- A finite support in affine coordinates, measured on the original line. -/
structure Beam where
  S : Set ℤ
  finite : S.Finite
  u : ℤ → ℤ
  third : ∀ a b, u (2*b-a) = 2*u b-u a
  fourth : ∀ a b, u (3*b-2*a) = 3*u b-2*u a

namespace Beam

def seen (s : Beam) (k : ℕ) (r : ℤ) : Beam where
  S := {x | 2^k*x+r ∈ s.S}
  finite := s.finite.preimage (f := fun x => 2^k*x+r) (Function.Injective.injOn
    (by intro x y he; exact mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0) (add_right_cancel he)))
  u := viewMap s.u k r
  third a b := by
    unfold viewMap
    rw [show (2:ℤ)^k*(2*b-a)+r = 2*(2^k*b+r)-(2^k*a+r) by ring,s.third]
  fourth a b := by
    unfold viewMap
    rw [show (2:ℤ)^k*(3*b-2*a)+r = 3*(2^k*b+r)-2*(2^k*a+r) by ring,s.fourth]

def rev (s : Beam) : Beam where
  S := s.S
  finite := s.finite
  u x := -s.u x
  third a b := by rw [s.third]; ring
  fourth a b := by rw [s.fourth]; ring

theorem rev_rev (s : Beam) : s.rev.rev = s := by simp [rev]

theorem root (s : Beam) : s.seen 0 0 = s := by
  have hu : viewMap s.u 0 0 = s.u := by funext x; simp [viewMap]
  simp [seen,hu]

theorem nested (s : Beam) (k l : ℕ) (r t : ℤ) :
    (s.seen k r).seen l t = s.seen (k+l) (2^k*t+r) := by
  have he (x : ℤ) : (2:ℤ)^k*(2^l*x+t)+r = 2^(k+l)*x+(2^k*t+r) := by rw [pow_add]; ring
  have hu : viewMap (viewMap s.u k r) l t = viewMap s.u (k+l) (2^k*t+r) := by
    funext x
    simp only [viewMap,he]
  simp only [seen,Set.mem_ofPred_eq,he,hu]

/-- At most three exceptional first endpoints, and three last endpoints,
are allowed for the unordered four-way continuation rule. -/
def Block (s : Beam) : Prop :=
  ∃ (f : ℤ) (A B : Finset ℤ), 0 ≤ f ∧ f < 2 ∧ A.card ≤ 3 ∧ B.card ≤ 3 ∧
    ∀ a b, a ∈ s.S → b ∈ s.S → a%2 = f → b%2 ≠ f →
      s.u (2*a-b) < 0 → 0 < s.u (2*b-a) →
      2*b-a ∉ s.S → 3*b-2*a ∉ s.S → 2*a-b ∉ s.S → 3*a-2*b ∉ s.S →
      a ∈ A ∧ b ∈ B

def Opposite (s : Beam) : Prop := ∀ k r, (s.seen k r).Block

def Low (s : Beam) (T : ℕ) (k : ℕ) : Prop :=
  ∀ r : ℤ, ∃ a : ℤ, a ∈ s.S ∧ (s.u a).natAbs ≤ T ∧ ∃ i : ℤ, a = r+2^k*i

def High (s : Beam) (T : ℕ) (k : ℕ) : Prop :=
  ∀ r : ℤ, ∃ a : ℤ, a ∈ s.S ∧ 5*T < (s.u a).natAbs ∧ ∃ i : ℤ, a = r+2^k*i

variable {s : Beam} {T j k l : ℕ}

theorem Opposite.block (h : s.Opposite) : s.Block := by simpa [root] using h 0 0

theorem Opposite.seen (h : s.Opposite) (k : ℕ) (r : ℤ) : (s.seen k r).Opposite := by
  intro l t
  rw [nested]
  exact h _ _

theorem Opposite.rev (h : s.Opposite) : s.rev.Opposite := by
  intro k r
  obtain ⟨f,A,B,hf,hf',hA,hB,he⟩ := h k r
  refine ⟨1-f,B,A,by omega,by omega,hB,hA,?_⟩
  intro x y hx hy hu hv hl hr h₁ h₂ h₃ h₄
  have hl' : 0 < (s.seen k r).u (2*x-y) := neg_neg_iff_pos.mp hl
  have hr' : (s.seen k r).u (2*y-x) < 0 := neg_pos.mp hr
  exact (he y x hy hx (by omega) (by omega) hr' hl' h₃ h₄ h₁ h₂).symm

theorem Low.seen (h : s.Low T k) (r : ℤ) (hj : j+l ≤ k) :
    (s.seen j r).Low T l := by
  intro t
  obtain ⟨a,ha,hm,i,hi⟩ := h (2^j*t+r)
  obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hj
  have he : a = 2^j*(t+2^l*(z*i))+r := by rw [hi,hz,pow_add]; ring
  rw [he] at ha hm
  exact ⟨_,ha,hm,z*i,rfl⟩

theorem High.seen (h : s.High T k) (r : ℤ) (hj : j+l ≤ k) :
    (s.seen j r).High T l := by
  intro t
  obtain ⟨a,ha,hm,i,hi⟩ := h (2^j*t+r)
  obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hj
  have he : a = 2^j*(t+2^l*(z*i))+r := by rw [hi,hz,pow_add]; ring
  rw [he] at ha hm
  exact ⟨_,ha,hm,z*i,rfl⟩

theorem Low.rev (h : s.Low T k) : s.rev.Low T k := by
  intro r
  obtain ⟨a,ha,hm,hi⟩ := h r
  exact ⟨a,ha,by simpa [Beam.rev] using hm,hi⟩

theorem High.rev (h : s.High T k) : s.rev.High T k := by
  intro r
  obtain ⟨a,ha,hm,hi⟩ := h r
  exact ⟨a,ha,by simpa [Beam.rev] using hm,hi⟩

end Beam
end Erdos195.Cascade
