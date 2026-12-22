import Erdos195.WharfSignal

/-! # A single signed frame and a uniform direction of the inversions -/

namespace Erdos195.Wharf
open Finset Erdos195.RayMerge

variable {p : Ranking} {D : Finset ℤ} {s t X Y : Finset ℕ}
    {z e : ℤ} {x y k n l m : ℕ} {b : Bool}

def axis (e : ℤ) (b : Bool) := if b then -e else e
def pole (z e : ℤ) (b : Bool) := if b then z-e else z

def lift (z e : ℤ) (b : Bool) (a : ℕ × ℕ) : ℤ × ℤ :=
  (pole z e b+axis e b*(endpoints b a).1,pole z e b+axis e b*(endpoints b a).2)

theorem axis_unit (h : e = 1 ∨ e = -1) (b : Bool) : axis e b = 1 ∨ axis e b = -1 := by
  rcases h with rfl|rfl <;> cases b <;> simp [axis]

theorem lift_inj (z : ℤ) (h : e = 1 ∨ e = -1) (b : Bool) : Function.Injective (lift z e b) := by
  have g : axis e b ≠ 0 := by have := axis_unit h b;omega
  intro a c t
  exact endpoints_inj b (Prod.ext (Int.ofNat_inj.mp (mul_left_cancel₀ g
    (add_left_cancel (congrArg Prod.fst t)))) (Int.ofNat_inj.mp (mul_left_cancel₀ g
    (add_left_cancel (congrArg Prod.snd t)))))

def Occurs (p : Ranking) (z e : ℤ) (s t : Finset ℕ) (b : Bool) (x y : ℕ) :=
  Event (ray p z e) (ray p (z-e) (-e)) (joint p z e) s t ∅ ∅ ∅ 2 b x y

theorem Frame.read (c : Frame p D z e s t) (h : Function.Injective p)
    (w : Occurs p z e s t b x y) :
    Signal p D (axis e b) (lift z e b (x,y)).1 (lift z e b (x,y)).2 := by
  obtain ⟨i,j,g,f,v⟩ := w
  obtain ⟨u,u'⟩ := f.2.2 0 (by decide)
  obtain ⟨a,a'⟩ := f.2.2 1 (by decide)
  simp only [union_empty] at u u' a a'
  cases b
  · have ne : ray p (z-e) (-e) y ≠ ray p z e x := by
      apply h.ne
      rcases c.sign with rfl|rfl <;> omega
    exact c.signal i j u a u' a' (lt_of_le_of_ne (le_of_not_gt g) ne) v
  apply c.flip.signal j i u' a' u a
  · simpa only [sub_neg_eq_add,sub_add_cancel,neg_neg] using
      (show ray p z e x < ray p (z-e) (-e) y from g)
  exact v

theorem signed (h : Dock p D ∅ ∅ ∅ 2 k n m) :
    ∃ z e s t X Y b, Frame p D z e s t ∧
      Board (ray p z e) (ray p (z-e) (-e)) (joint p z e) s t ∅ ∅ ∅ 2 k n
        (tax 2 (2*k) ∅ ∅ ∅) X Y b := by
  obtain ⟨z,_,_,_,d⟩ := h
  have c : Frame p D z 1 (above D z) (below D z) :=
    ⟨Or.inl rfl,fun _ => by simpa [one_mul] using above_mem (D:=D) (z:=z) (x:=_),
      fun i => by rw [below_mem,show z-1+(-1)*(i:ℤ) = z+(-1-i) by ring]⟩
  have g : right (shift p z) = ray p z 1 := by funext x;simp [right,shift,ray]
  have u : left (shift p z) = ray p (z-1) (-1) := by funext x;unfold left shift ray;congr 1;ring
  rw [g,u] at d
  rcases d with ⟨X,Y,b,V⟩|⟨X,Y,b,V⟩
  · exact ⟨_,_,_,_,X,Y,b,c,V⟩
  refine ⟨_,_,_,_,X,Y,b,c.flip,?_⟩
  unfold joint
  simpa only [sub_neg_eq_add,sub_add_cancel,neg_neg] using V

end Erdos195.Wharf
