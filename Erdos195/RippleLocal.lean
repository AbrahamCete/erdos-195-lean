import Erdos195.RippleMerge

/-!
# Finite-box form of the two-ray criterion

Only the two original orders in their respective boxes and the
absence of a fully supported crossing rectangle are used.
-/

namespace Erdos195.Ripple
open RayMerge

/-- Clean restricted to sites 0 through X inclusive. -/
def Internal (A : Ray) (X : ℕ) : Prop :=
  ∀ a b c d, a ≤ X → d ≤ X → a+c = b+b → b+d = c+c →
    A a < A b → A b < A c → A c < A d → False

def OnBox (p : Ranking) (X Y : ℕ) : Prop :=
  ∀ a b c d : ℤ, -1-Y ≤ a → a ≤ X → -1-Y ≤ d → d ≤ X →
    a+c = b+b → b+d = c+c → p a < p b → p b < p c → p c < p d → False

structure Fits (p : Ranking) (X Y : ℕ) : Prop where
  pos : Internal (right p) X
  neg : Internal (left p) Y
  ab : ∀ x y, Local (right p) (left p) X Y x y → right p x < left p y
  ba : ∀ y x, Local (left p) (right p) Y X y x → left p y < right p x

variable {A B C D : Ray} {X Y x y : ℕ} {p : Ranking}

theorem internal (h : Clean A) (X : ℕ) : Internal A X :=
  fun i j k l _ _ => h i j k l

theorem Internal.same (h : Internal A X) (s : Same A C) : Internal C X :=
  fun a b c d l r u v w z t =>
    h a b c d l r u v ((s a b).mpr w) ((s b c).mpr z) ((s c d).mpr t)

theorem Local.same (h : Local A B X Y x y) (a : Same A C) (b : Same B D) :
    Local C D X Y x y := by
  unfold Same at a b
  simpa only [Local,a,b] using h

theorem Fits.flip (h : Fits p X Y) : Fits (reflect p) Y X := by
  have t : right (reflect p) = left p := rfl
  constructor
  · exact h.neg
  · rw [left_reflect]; exact h.pos
  · rw [t,left_reflect]; exact h.ba
  · rw [t,left_reflect]; exact h.ab

theorem Fits.rise (h : Fits p X Y) {a b c d : ℤ} (l : -1-Y ≤ a) (r : d ≤ X)
    (u : a+c = b+b) (v : b+d = c+c) (inc : a ≤ b)
    (ab : p a < p b) (bc : p b < p c) (cd : p c < p d) : False := by
  by_cases a0 : 0 ≤ a
  · apply h.pos a.toNat b.toNat c.toNat d.toNat (by omega) (by omega) (by omega) (by omega)
    all_goals unfold right; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    · exact ab
    · exact bc
    · exact cd
  by_cases d0 : d < 0
  · apply h.neg (-1-a).toNat (-1-b).toNat (-1-c).toNat (-1-d).toNat
      (by omega) (by omega) (by omega) (by omega)
    all_goals unfold left
    · rwa [show -1 - ((-1-a).toNat:ℤ) = a by omega, show -1 - ((-1-b).toNat:ℤ) = b by omega]
    · rwa [show -1 - ((-1-b).toNat:ℤ) = b by omega, show -1 - ((-1-c).toNat:ℤ) = c by omega]
    · rwa [show -1 - ((-1-c).toNat:ℤ) = c by omega, show -1 - ((-1-d).toNat:ℤ) = d by omega]
  by_cases b0 : 0 ≤ b
  · let x := b.toNat
    let y := (-1-a).toNat
    have H := h.ab x y
    unfold Local right left at H
    dsimp only at H
    rw [show (↑(x+(x+y+1)):ℤ) = c by omega, show (↑(x+2*(x+y+1)):ℤ) = d by omega,
      show (x:ℤ) = b by omega,show -1-(y:ℤ) = a by omega] at H
    exact ab.not_ge (H ⟨by omega,by omega,.inl ⟨by omega,bc,cd⟩⟩).le
  by_cases c0 : 0 ≤ c
  · let x := c.toNat
    let y := (-1-b).toNat
    have H := h.ab x y
    unfold Local right left at H
    dsimp only at H
    rw [show (↑(x+(x+y+1)):ℤ) = d by omega, show -1-(↑(y+(x+y+1)):ℤ) = a by omega,
      show (x:ℤ) = c by omega,show -1-(y:ℤ) = b by omega] at H
    exact bc.not_ge (H ⟨by omega,by omega,.inr (.inl ⟨by omega,by omega,cd,ab⟩)⟩).le
  let x := d.toNat
  let y := (-1-c).toNat
  have H := h.ab x y
  unfold Local right left at H
  dsimp only at H
  rw [show -1-(↑(y+2*(x+y+1)):ℤ) = a by omega,show -1-(↑(y+(x+y+1)):ℤ) = b by omega,
    show (x:ℤ) = d by omega,show -1-(y:ℤ) = c by omega] at H
  exact cd.not_ge (H ⟨by omega,by omega,.inr (.inr ⟨by omega,ab,bc⟩)⟩).le

theorem Fits.free (h : Fits p X Y) : OnBox p X Y := by
  intro a b c d l l' r' r u v ab bc cd
  rcases le_total a b with i|i
  · exact h.rise l r u v i ab bc cd
  apply h.flip.rise (a := -1-a) (b := -1-b) (c := -1-c) (d := -1-d)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  all_goals unfold reflect; simp only [sub_sub_cancel]
  · exact ab
  · exact bc
  · exact cd

theorem local_order (ha : Function.Injective A) (hb : Function.Injective B)
    (a : Internal A X) (b : Internal B Y) (nk : ¬ Knot A B X Y) :
    ∃ p : Ranking, Function.Injective p ∧ Tracks A B p ∧ OnBox p X Y := by
  obtain ⟨p,h,t,u,v⟩ := merge_local ha hb nk
  exact ⟨p,h,t,Fits.free ⟨a.same t.1,b.same t.2,
    fun x y q => u x y (q.same t.1.symm t.2.symm),
    fun y x q => v y x (q.same t.2.symm t.1.symm)⟩⟩

end Erdos195.Ripple
