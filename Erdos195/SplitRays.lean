import Erdos195.Bounds

/-!
# Separating internal and crossing constraints at the gap between −1 and 0

The two coordinate rays are x ↦ x and y ↦ −1−y.  A mixed progression has
one switch, and its step magnitude is the sum of the switch coordinates plus
one.  Its two comparisons *off* the switch are internal to the respective rays.
-/

namespace Erdos195.RayMerge

abbrev Ray := ℕ → ℕ

/-- Neither orientation of a four occurs within this ray. -/
def Clean (A : Ray) : Prop :=
  ∀ a b c d, a + c = b + b → b + d = c + c →
    A a < A b → A b < A c → A c < A d → False

/-- The order on the individual rays demands that x on A precede y on B. -/
def Ahead (A B : Ray) (x y : ℕ) : Prop :=
  let h := x + y + 1
  (A x < A (x+h) ∧ A (x+h) < A (x+2*h)) ∨
  (A x < A (x+h) ∧ B (y+h) < B y) ∨
  (B (y+2*h) < B (y+h) ∧ B (y+h) < B y)

/-- The given numerical ranks, now read on a common scale, satisfy all demands. -/
def Leads (A B : Ray) : Prop := ∀ x y, Ahead A B x y → A x < B y

def right (p : Ranking) : Ray := fun n => p n

def left (p : Ranking) : Ray := fun n => p (-1 - n)

def reflect (p : Ranking) : Ranking := fun z => p (-1 - z)

variable {p : Ranking}

theorem right_inj (hp : Function.Injective p) : Function.Injective (right p) := by
  intro x y he
  have := hp (show p x = p y from he)
  omega

theorem left_inj (hp : Function.Injective p) : Function.Injective (left p) := by
  intro x y he
  have := hp (show p (-1-x) = p (-1-y) from he)
  omega

theorem reflect_inj (hp : Function.Injective p) : Function.Injective (reflect p) := by
  intro x y he
  have := hp (show p (-1-x) = p (-1-y) from he)
  omega

theorem left_reflect (p : Ranking) : left (reflect p) = right p := by
  funext x
  simp [left, reflect, right]

theorem reflect_free (hf : FourFree p) : FourFree (reflect p) := by
  unfold FourFree reflect
  intro a b hab
  have h := hf (-1-a) (-1-b) hab
  rwa [show 2*(-1-b)-(-1-a) = -1-(2*b-a) by omega,
    show 3*(-1-b)-2*(-1-a) = -1-(3*b-2*a) by omega] at h

theorem clean (hf : FourFree p) : Clean (right p) := by
  intro a b c d ha hb
  have h := hf a b
  rw [show 2*(b:ℤ)-a = c by omega, show 3*(b:ℤ)-2*a = d by omega] at h
  exact h

private theorem chain (hf : FourFree p) {a b c d : ℤ}
    (h₁ : a+c = b+b) (h₂ : b+d = c+c) (hab : p a < p b) (hbc : p b < p c)
    (hcd : p c < p d) : False := by
  have h := hf a b hab
  rw [show 2*b-a = c by omega, show 3*b-2*a = d by omega] at h
  exact h hbc hcd

theorem leads (hp : Function.Injective p) (hf : FourFree p) : Leads (right p) (left p) := by
  intro x y h
  unfold Ahead at h
  unfold right left at h ⊢
  by_contra hn
  have hxy : p (-1-y) < p x := lt_of_le_of_ne (le_of_not_gt hn)
    (fun he => by have := hp he; omega)
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact chain hf (by omega) (by omega) hxy h₁ h₂
  · exact chain hf (by omega) (by omega) h₂ hxy h₁
  · exact chain hf (by omega) (by omega) h₁ h₂ hxy

private theorem rising (hr : Clean (right p)) (hl : Clean (left p))
    (hm : Leads (right p) (left p)) {a b c d : ℤ}
    (h₁ : a+c = b+b) (h₂ : b+d = c+c) (hs : a ≤ b)
    (hab : p a < p b) (hbc : p b < p c) (hcd : p c < p d) : False := by
  by_cases ha : 0 ≤ a
  · apply hr a.toNat b.toNat c.toNat d.toNat (by omega) (by omega)
    all_goals unfold right; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    · exact hab
    · exact hbc
    · exact hcd
  by_cases hd : d < 0
  · apply hl (-1-a).toNat (-1-b).toNat (-1-c).toNat (-1-d).toNat (by omega) (by omega)
    all_goals unfold left
    · rwa [show -1 - ((-1-a).toNat:ℤ) = a by omega, show -1 - ((-1-b).toNat:ℤ) = b by omega]
    · rwa [show -1 - ((-1-b).toNat:ℤ) = b by omega, show -1 - ((-1-c).toNat:ℤ) = c by omega]
    · rwa [show -1 - ((-1-c).toNat:ℤ) = c by omega, show -1 - ((-1-d).toNat:ℤ) = d by omega]
  by_cases hb : 0 ≤ b
  · let x := b.toNat
    let y := (-1-a).toNat
    have h := hm x y
    unfold Ahead left right at h
    dsimp only at h
    rw [show (↑(x+(x+y+1)):ℤ) = c by omega, show (↑(x+2*(x+y+1)):ℤ) = d by omega,
        show (x:ℤ) = b by omega, show -1 - (y:ℤ) = a by omega] at h
    exact (not_lt_of_ge (h (.inl ⟨hbc,hcd⟩)).le) hab
  by_cases hc : 0 ≤ c
  · let x := c.toNat
    let y := (-1-b).toNat
    have h := hm x y
    unfold Ahead left right at h
    dsimp only at h
    rw [show (↑(x+(x+y+1)):ℤ) = d by omega, show -1 - (↑(y+(x+y+1)):ℤ) = a by omega,
        show (x:ℤ) = c by omega, show -1 - (y:ℤ) = b by omega] at h
    exact (not_lt_of_ge (h (.inr (.inl ⟨hcd,hab⟩))).le) hbc
  let x := d.toNat
  let y := (-1-c).toNat
  have h := hm x y
  unfold Ahead left right at h
  dsimp only at h
  rw [show -1 - (↑(y+2*(x+y+1)):ℤ) = a by omega, show -1 - (↑(y+(x+y+1)):ℤ) = b by omega,
      show (x:ℤ) = d by omega, show -1 - (y:ℤ) = c by omega] at h
  exact (not_lt_of_ge (h (.inr (.inr ⟨hab,hbc⟩))).le) hcd

/-- A single cut suffices: internal avoidance and all individual crossing demands. -/
theorem split_iff (hp : Function.Injective p) :
    FourFree p ↔ Clean (right p) ∧ Clean (left p) ∧
      Leads (right p) (left p) ∧ Leads (left p) (right p) := by
  have he : right (reflect p) = left p := rfl
  constructor
  · intro hf
    exact ⟨clean hf, clean (reflect_free hf), leads hp hf,
      by simpa only [he, left_reflect] using leads (reflect_inj hp) (reflect_free hf)⟩
  rintro ⟨hr, hl, hm, hn⟩ a b hab hbc hcd
  rcases le_total a b with h | h
  · exact rising hr hl hm (by omega) (by omega) h hab hbc hcd
  apply rising (p := reflect p) (a := -1-a) (b := -1-b)
    (c := -1-(2*b-a)) (d := -1-(3*b-2*a)) hl
    (by rwa [left_reflect]) (by rwa [he, left_reflect]) (by omega) (by omega) (by omega)
  all_goals unfold reflect; simp only [sub_sub_cancel]
  · exact hab
  · exact hbc
  · exact hcd

end Erdos195.RayMerge
