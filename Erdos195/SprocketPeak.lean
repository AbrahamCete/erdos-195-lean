import Erdos195.SprocketFront
import Erdos195.SprocketBack

/-!
# Two simultaneous fresh pairs at a renewal peak

Each conclusion compares four actual sites *and* the given time cut.
The first pair need not already be old. The second pair must be fresh.
-/

namespace Erdos195.Sprocket

structure Peak (q : Ranking) (T : ℕ) : Prop where
  old : ∀ i : ℤ, i.natAbs ≤ 1 → q i ≤ T
  wide : ∀ t h, Width t h → q (t-h) ≤ T → q t ≤ T → q (t+h) ≤ T → False

/-- A reversed first pair followed by an increasing fresh pair. -/
def First (q : Ranking) (T : ℕ) : Prop :=
  ∃ a b c d, Front a b c d ∧ q b < q a ∧ q a < q c ∧ q c < q d ∧ T < q c

/-- An increasing first pair followed by a reversed fresh pair. -/
def Last (q : Ranking) (T : ℕ) : Prop :=
  ∃ a b c d, Back a b c d ∧ q a < q b ∧ q b < q d ∧ q d < q c ∧ T < q d

def mark (q : Ranking) (T : ℕ) : Ranking :=
  fun i => if i = 64 then 2*T+1 else 2*q i

variable {q : Ranking} {T : ℕ}

theorem lower {i : ℤ} (e : i.natAbs ≤ 54) :
    mark q T i = 2*q i := by
  simp [mark, show i ≠ 64 by omega]

theorem upper : mark q T 64 = 2*T+1 := by simp [mark]

def frame (a : Function.Injective q) (b : Peak q T) : Frame where
  q := mark q T
  inj := by
    intro x y
    unfold mark
    split <;> split
    · omega
    · omega
    · omega
    · intro h
      exact a (by omega)
  seed := by
    intro i e
    rw [lower (by omega),upper]
    have := b.old i e
    omega
  wider := by
    intro t h e
    have ⟨_,_,_,x,y,z⟩ := e
    rw [lower x,lower y,lower z,upper]
    intro i j k
    exact b.wide t h e (by omega) (by omega) (by omega)

theorem Peak.front (a : Function.Injective q) (b : Peak q T) :
    ∃ x y z w, Front x y z w ∧ q x < q z ∧ q y < q z ∧ T < q z ∧ q z < q w := by
  by_contra n
  apply forceFront (frame a b)
  intro x y z w h
  have ⟨⟨u,v,r,s,_⟩,_⟩ := h
  change mark q T x < mark q T z → mark q T y < mark q T z →
    mark q T 64 < mark q T z → mark q T z < mark q T w → False
  rw [lower (show x.natAbs ≤ 54 by omega), lower (show y.natAbs ≤ 54 by omega),
    lower (show z.natAbs ≤ 54 by omega), lower (show w.natAbs ≤ 54 by omega), upper]
  intro i j k l
  exact n ⟨x,y,z,w,h,by omega,by omega,by omega,by omega⟩

theorem Peak.back (a : Function.Injective q) (b : Peak q T) :
    ∃ x y z w, Back x y z w ∧ q x < q y ∧ q y < q z ∧ T < q w ∧ q y < q w := by
  by_contra n
  apply forceBack (frame a b)
  intro x y z w h
  have ⟨⟨u,v,r,s,_⟩,_⟩ := h
  change mark q T x < mark q T y → mark q T y < mark q T z →
    mark q T 64 < mark q T w → mark q T y < mark q T w → False
  rw [lower (show x.natAbs ≤ 54 by omega), lower (show y.natAbs ≤ 54 by omega),
    lower (show z.natAbs ≤ 54 by omega), lower (show w.natAbs ≤ 54 by omega), upper]
  intro i j k l
  exact n ⟨x,y,z,w,h,by omega,by omega,by omega,by omega⟩

theorem Peak.opposite (a : Function.Injective q) (f : FourFree q) (b : Peak q T) :
    First q T ∧ Last q T := by
  constructor
  · obtain ⟨x,y,z,w,h,i,j,k,l⟩ := b.front a
    have ⟨⟨_,_,_,_,r,s,t⟩,_⟩ := h
    refine ⟨x,y,z,w,h,lt_of_le_of_ne (le_of_not_gt ?_) (a.ne t.symm),i,l,k⟩
    intro u
    have d := f x y u
    rw [show 2*y-x = z by omega, show 3*y-2*x = w by omega] at d
    exact d j l
  obtain ⟨x,y,z,w,h,i,j,k,l⟩ := b.back a
  have ⟨⟨_,_,_,_,r,s,t⟩,_⟩ := h
  refine ⟨x,y,z,w,h,i,l,lt_of_le_of_ne (le_of_not_gt ?_) (a.ne (by omega)),k⟩
  have d := f x y i
  rw [show 2*y-x = z by omega, show 3*y-2*x = w by omega] at d
  exact d j

end Erdos195.Sprocket
