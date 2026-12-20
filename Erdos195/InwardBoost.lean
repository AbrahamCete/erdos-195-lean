import Erdos195.InwardChord

/-! # Amplification by a fixed small point and notation for two levels -/

namespace Erdos195.Inward.View

variable {v : View 0} {T j a b : ℤ}

theorem Light.reflect (h : v.Light T j) (ha : a%2 = j) (hb : b%2 ≠ j)
    (ht : T ≤ v.u (2*b-a)) (h₁ : v.u b < v.u (2*b-a))
    (h₂ : -v.u (2*b-a) ≤ v.u b) (he : v.p a < v.p b) :
    v.p (2*b-a) < v.p b := by
  have hc := v.third a b
  have hd := v.fourth a b
  have hr := h (2*b-a) (3*b-2*a) ht (by omega) (by omega) (by omega) (by omega)
  have hn := v.free _ _ he
  exact (v.line.total (by omega : b ≠ 2*b-a)).resolve_left (fun h' => hn h' hr)

/-- Eventual amplification inside one fixed view. -/
theorem Phase.boost (h : v.Phase j) :
    ∃ B : ℤ, ∀ b : ℤ, B ≤ v.u b → b%2 ≠ j →
      ∃ c : ℤ, c%2 = j ∧ v.p c < v.p b ∧ 3*v.u b ≤ 2*v.u c := by
  obtain ⟨T,ht⟩ := h.light
  obtain ⟨a,ha,i,rfl⟩ := v.unbounded j 2 1 (by decide)
  obtain ⟨U,hu⟩ := v.fence (v.p (j+2*i)+1)
  have hj := h.bit
  refine ⟨max (max T (U+1)) (2*v.u (j+2*i)),?_⟩
  intro b hb he
  have hp : v.p (j+2*i) < v.p b := by
    by_contra! hle
    have := hu b (by omega)
    omega
  have hc := v.third (j+2*i) b
  exact ⟨2*b-(j+2*i),by omega,ht.reflect (by omega) he
    (by omega) (by omega) (by omega) hp,by omega⟩

variable {K : ℕ}

def quarter (v : View K) (j : ℤ) := (v.down j).down 0

@[simp] theorem quarter_p (v : View K) (j x : ℤ) :
    (v.quarter j).p x = v.p (4*x+j) := by
  change v.p (2*(2*x+0)+j) = _
  congr 1; omega

@[simp] theorem quarter_u (v : View K) (j x : ℤ) :
    (v.quarter j).u x = v.u (4*x+j) := by
  change v.u (2*(2*x+0)+j) = _
  congr 1; omega

@[simp] theorem flip_p (v : View K) (x : ℤ) : v.flip.p x = v.p (-x) := rfl
@[simp] theorem flip_u (v : View K) (x : ℤ) : v.flip.u x = -v.u (-x) := rfl

theorem affine_choice (v : View K) (n : ℕ) (T r m : ℤ) (hm : 0 < m) :
    ∃ y : ℤ, n ≤ v.p y ∧ T ≤ v.u y ∧ ∃ i : ℤ, y = r+m*i := by
  obtain ⟨U,hu⟩ := v.fence n
  obtain ⟨x,hx,he⟩ := v.unbounded r m (max T (U+1)) hm
  refine ⟨x,?_,by omega,he⟩
  by_contra! hlt
  have := hu _ hlt
  omega

end Erdos195.Inward.View
