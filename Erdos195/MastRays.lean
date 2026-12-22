import Erdos195.MastWindow

/-! # All four outer positions around a wide seam -/

namespace Erdos195.Mast
open Erdos195.Keel

open Erdos195.RayMerge

/-- At the near ray, the two positions are a+h and a+2h; at the far ray,
one must also account for the reflected residue d−1−z. -/
def slot (q : ℕ) (u : Bool) (a h : ℕ) :=
  if u then q*h-a-1 else a+q*h

def Sights (K N q : ℕ) (u : Bool) := ∀ {r}, Chart r →
  ∃ a h : ℕ, Frame K N a h ∧ r (slot q u a h+h) (slot q u a h)

def Rich (K N : ℕ) := ∀ q : ℕ, 0 < q → q ≤ 2 → ∀ u, Sights K N q u

variable {K N M a h d z q : ℕ} {u : Bool}

private theorem length {x y e : ℕ} (p : 0 < e)
    (thin : (4*(K+1)+4)*e < x) (wide : x ≤ 2*(y-x)+e) :
    (K+1)*(2*e+1) ≤ 2*(y-x) := by
  have b := Nat.le_mul_of_pos_right (K+1) p
  rw [add_mul,mul_assoc] at thin
  rw [mul_add,mul_one,mul_left_comm]
  omega

theorem sights (K q : ℕ) (u : Bool) (p : 0 < q) (e : q ≤ 2) :
    ∃ N : ℕ, 0 < N ∧ Sights K N q u := by
  obtain ⟨H,hp,w⟩ := arc q (4*(K+1)+4) u (by omega) p e
  refine ⟨12*H,by omega,?_⟩
  intro r hr
  obtain ⟨x,y,g,le,edge⟩ := w (hr.zoom (t := 2) (by decide))
  have lt := g.ascend (by omega)
  let h := 2*(y-x)
  have f : q*h = 2*(q*y-q*x) := by unfold h;rw [mul_left_comm,Nat.mul_sub]
  have b : q*y ≤ 2*y := Nat.mul_le_mul_right _ e
  have c : q*(y-x) ≤ 2*(y-x) := Nat.mul_le_mul_right _ e
  rw [Nat.mul_sub] at c
  have a : q*x ≤ q*y := Nat.mul_le_mul_left _ lt.le
  obtain ⟨_,g⟩ := g
  rw [add_mul,one_mul] at g
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte] at g
  · let d := q*x+x-q*y
    have z := length (x := x) (y := y) (e := d) (by unfold d;omega) g.2 (by unfold d;omega)
    refine ⟨2*d,h,⟨by unfold d;omega,z,by unfold d h;omega⟩,?_⟩
    rw [show slot q false (2*d) h=x*2 by simp only [slot,Bool.false_eq_true,↓reduceIte];unfold d;omega,
      show x*2+h=y*2 by unfold h;omega]
    exact edge
  let d := q*y-(q*x+x)
  have z := length (x := x) (y := y) (e := d) (by unfold d;omega) g.2 (by unfold d;omega)
  refine ⟨2*d-1,h,⟨by unfold d;omega,le_trans (Nat.mul_le_mul_left _ (by omega)) z,
    by unfold d h;omega⟩,?_⟩
  rw [show slot q true (2*d-1) h=x*2 by simp only [slot,↓reduceIte];unfold d;omega,
    show x*2+h=y*2 by unfold h;omega]
  exact edge

theorem Sights.mono (f : Sights K N q u) (le : N ≤ M) : Sights K M q u := by
  intro r hr
  obtain ⟨a,h,⟨l,u,v⟩,e⟩ := f hr
  exact ⟨a,h,⟨l,u,v.trans le⟩,e⟩

theorem rich (K : ℕ) : ∃ N : ℕ, 0 < N ∧ Rich K N := by
  obtain ⟨A,p,f⟩ := sights K 1 false (by decide) (by decide)
  obtain ⟨B,_,g⟩ := sights K 1 true (by decide) (by decide)
  obtain ⟨C,_,h⟩ := sights K 2 false (by decide) (by decide)
  obtain ⟨D,_,i⟩ := sights K 2 true (by decide) (by decide)
  refine ⟨A+B+C+D,by omega,?_⟩
  intro q hq hq' u
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;> cases u
  · exact f.mono (by omega)
  · exact g.mono (by omega)
  · exact h.mono (by omega)
  exact i.mono (by omega)

theorem Sights.ray (f : Sights K N q u) {A : Ray} (ha : Function.Injective A)
    (ca : RayMerge.Clean A) (s : Bool) (z : ℕ) (hd : 0 < d) :
    ∃ a h : ℕ, Frame K N a h ∧
      Sign s (A (z+slot q u a h*d)) (A (z+(slot q u a h+h)*d)) := by
  apply f (r := fun i j => Sign s (A (z+j*d)) (A (z+i*d)))
  refine (chart (A := fun i => A (z+i)) ?_ ?_ s).zoom hd
  · intro i j e
    exact Nat.add_left_cancel (ha e)
  intro i j k l x y
  exact ca _ _ _ _ (by omega) (by omega)

end Erdos195.Mast
