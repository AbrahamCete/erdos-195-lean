import Erdos195.Beacon

/-!
# Sealing a band by checking its two ends

In a band with alternating unit and double signs a shortest inverted
odd chord must reach the boundary. The argument does not charge a new
margin for each shortening.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {x y m L U G : ℤ}

theorem one : Dyadic 1 := ⟨0,by decide⟩
theorem two : Dyadic 2 := ⟨1,by decide⟩

/-- A direct advance is available at either of the two ends. -/
def Link (p : Ranking) (x y : ℤ) :=
  Fast p 1 x → (Fast p 2 x ∨ ¬Fast p 2 y) → p x < p y

theorem link (f : Flat p L U 2) (hx : Band L U x) (hy : Band L U y)
    (ht : Band L U (x+2*m)) (hu : Band L U (y-2*m)) (ho : m%2 = 1)
    (ha : Fast p 2 x → p x < p (x+2*m))
    (hb : Fast p 2 (y-2*m) → p (y-2*m) < p y)
    (hc : Fast p 1 (x+2*m) → p (x+2*m) < p y)
    (hd : Fast p 1 x → p x < p (y-2*m)) : Link p x y := by
  rintro h (he|he)
  · have h' := (f.preserve (by decide : (0:ℤ)<1) one (by decide) hx ht
      (show x+2*m = x+2*1*m by ring)).mpr h
    exact (ha he).trans (hc h')
  · have h' := (f.toggle (by decide : (0:ℤ)<2) two le_rfl hy hu
      (show y-2*m = y+2*(-m) by ring) (by omega)).mpr he
    exact (hd h).trans (hb h')

theorem reflect_guard (hp : Function.Injective p) (h4 : Guard p L U 2) (f : Flat p L U 2)
    (hx : Band L U x) (hy : Band L U y) (ha : Band L U (2*x-y)) (hb : Band L U (2*y-x))
    (ho : (y-x)%2 = 1) (hf : Fast p 1 x)
    (xy : Link p x y) (xa : Link p x (2*x-y)) (by' : Link p (2*y-x) y) : p x < p y := by
  by_cases h : Fast p 2 x ∨ ¬Fast p 2 y
  · exact xy hf h
  push Not at h
  have ea := (f.toggle (by decide : (0:ℤ)<2) two le_rfl hy ha
    (show 2*x-y = y+2*(x-y) by ring) (by omega)).not.mpr (not_not.mpr h.2)
  have eb := (f.toggle (by decide : (0:ℤ)<2) two le_rfl hx hb
    (show 2*y-x = x+2*(y-x) by ring) ho).mpr h.1
  have fb := (f.preserve (by decide : (0:ℤ)<1) one (by decide) hx hb
    (show 2*y-x = x+2*1*(y-x) by ring)).mpr hf
  rcases lt_or_gt_of_ne (hp.ne (show x ≠ y by omega)) with h'|h'
  · exact h'
  exact False.elim (h4 _ _ _ _ 1 (y-x) hb hy hx ha one (by decide)
    ho (by ring) rfl rfl (by' fb (.inl eb)) h' (xa hf (.inr ea)))

theorem reflect (hp : Function.Injective p) (h4 : FourFree p) (f : Flat p L U 2)
    (hx : Band L U x) (hy : Band L U y) (ha : Band L U (2*x-y)) (hb : Band L U (2*y-x))
    (ho : (y-x)%2 = 1) (hf : Fast p 1 x)
    (xy : Link p x y) (xa : Link p x (2*x-y)) (by' : Link p (2*y-x) y) : p x < p y := by
  exact reflect_guard hp (.of_free h4) f hx hy ha hb ho hf xy xa by'

private theorem small_link (hp : Function.Injective p) (f : Flat p L U 2)
    (hx : Band L U x) (hy : Band L U y) (ho : (y-x)%2 = 1) (hh : 1 < |y-x|)
    (ih : ∀ a b, Band L U a → Band L U b → (b-a)%2 = 1 → |b-a| < |y-x| →
      Fast p 1 a → p a < p b) : Link p x y := by
  let m : ℤ := if x < y then 1 else -1
  have hc : m%2 = 1 ∧ |m| ≤ 1 ∧
      Band L U (x+2*m) ∧ Band L U (y-2*m) ∧ |y-x-2*m| < |y-x| := by
    rcases hx with ⟨_,_⟩
    rcases hy with ⟨_,_⟩
    rw [abs_eq_max_neg] at hh
    simp only [Band,m,abs_eq_max_neg]
    split <;> omega
  obtain ⟨hm,he,ht,hu,hs⟩ := hc
  refine link f hx hy ht hu hm (f.unit hp (by decide : (0:ℤ)<2) two le_rfl _ _ m hx ht
    rfl hm he) (f.unit hp (by decide : (0:ℤ)<2) two le_rfl _ _ m hu hy (by ring)
    hm he) (ih _ _ ht hy (by omega) ?_) (ih _ _ hx hu (by omega) ?_)
  · rwa [show y-(x+2*m)=y-x-2*m by omega]
  · rwa [show y-2*m-x=y-x-2*m by omega]

/-- Every chord which starts close to an edge has been checked already. -/
def Ends (p : Ranking) (L U G : ℤ) :=
  ∀ x y, Band L U x → Band L U y → (y-x)%2 = 1 → |y-x| ≤ G →
    (x ≤ L+2*G ∨ U-2*G ≤ x) → Fast p 1 x → p x < p y

theorem fill_guard (hp : Function.Injective p) (h4 : Guard p L U 2) (f : Flat p L U 2)
    (e : Ends p L U G) : Across p L U 1 G := by
  suffices hh : ∀ n : ℕ, ∀ x y, Band L U x → Band L U y → (y-x)%2 = 1 →
      |y-x| ≤ G → |y-x| ≤ n → Fast p 1 x → p x < p y by
    intro x y z hx hy he ho hz hf
    rw [one_mul] at he
    have := hh (z.natAbs) x y hx hy (by omega)
    rw [show y-x=z by omega] at this
    exact this hz (by rw [abs_eq_max_neg]; omega) hf
  intro n
  induction n with
  | zero =>
    intro x y _ _ ho _ ht
    rw [abs_eq_max_neg] at ht
    omega
  | succ n ih =>
    intro x y hx hy ho hz ht hf
    by_cases h : x ≤ L+2*G ∨ U-2*G ≤ x
    · exact e x y hx hy ho hz h hf
    by_cases hs : |y-x| ≤ 1
    · exact f.unit hp (by decide : (0:ℤ)<1) one (by decide) x y (y-x)
        hx hy (by ring) ho hs hf
    have hh := abs_le.mp hz
    have ha : Band L U (2*x-y) := ⟨by omega,by omega⟩
    have hb : Band L U (2*y-x) := ⟨by omega,by omega⟩
    have shrink (a b : ℤ) (ia : Band L U a) (ib : Band L U b)
        (he : |b-a| = |y-x|) (ho' : (b-a)%2=1) : Link p a b := by
      apply small_link hp f ia ib ho' (by omega)
      exact fun _ _ i j o hlt => ih _ _ i j o (by omega) (by omega)
    apply reflect_guard hp h4 f hx hy ha hb ho hf (shrink _ _ hx hy rfl ho)
    · apply shrink _ _ hx ha _ (by omega)
      rw [show 2*x-y-x = -(y-x) by omega,abs_neg]
    · apply shrink _ _ hb hy _ (by omega)
      rw [show y-(2*y-x) = -(y-x) by omega,abs_neg]

theorem fill (hp : Function.Injective p) (h4 : FourFree p) (f : Flat p L U 2)
    (e : Ends p L U G) : Across p L U 1 G := by
  exact fill_guard hp (.of_free h4) f e

end Erdos195.Beacon
