import Erdos195.BeaconHop

/-!
# One clean screen

The screen has width linear in the desired odd chord length. Only
the first three meshes need be flat there. For shorter child chords
we use induction, not a simultaneous flatness assumption at deeper
meshes.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {G Q b l c L U : ℤ} {K : ℕ}

def Reach (p : Ranking) (b G : ℤ) := ∀ x y, (y-x)%2 = 1 → |y-x| ≤ G →
  Flat p (x-b*b*G) (x+b*b*G) 2 → Fast p 1 x → p x < p y

def Clean (p : Ranking) (L U : ℤ) :=
  Flat p L U 2 ∧ ∀ x, Band L U x → ¬Turn p 4 x

theorem clip (f : Flat p L U 2) {a z : ℤ} (ha : L ≤ a) (hz : z ≤ U) :
    Flat p a z 2 := fun _ _ h => f _ _ (h.shrink ha hz)

theorem Clean.child_range (h : Clean p L U) (x H : ℤ)
    (hl : L ≤ x-2*H) (hu : x+2*H ≤ U) :
    Flat (child p x) (-H) H 2 := by
  have inside (y : ℤ) (hy : Band (-H) H y) : Band L U (2*y+x) := by
    obtain ⟨_,_⟩ := hy
    exact ⟨by omega,by omega⟩
  have push (y d : ℤ) (ht : Turn (child p x) d y) : Turn p (2*d) (2*y+x) := by
    unfold Turn Fast child at ht
    rw [show 2*(y+d)+x=2*y+x+2*d by ring, show 2*(y+d+d)+x=2*y+x+2*d+2*d by ring] at ht
    exact ht
  apply flat_of
  · intro y hy ht
    have hc := h.1 _ 2 (inside _ hy) (by decide) two le_rfl
    have hu : Turn p 2 (2*y+x) := push _ _ ht
    unfold Turn at hu
    tauto
  · exact fun y hy ht => h.2 _ (inside _ hy) (push _ _ ht)

private theorem child_screen (h : Budget p K) (hg : 1 ≤ G) (hb : 64 ≤ b)
    (hc : Clean p (c-19*b*G) (c+19*b*G))
    (ih : ∀ q z, 1 ≤ z → z < G → Budget q K → Reach q b z) :
    ∃ Q : ℤ, 1 ≤ Q ∧ G ≤ 2*b*Q ∧ Across p (c-13*b*G) (c+13*b*G) 2 Q := by
  have hbg := mul_pos (by omega : 0 < b) (by omega : 0 < G)
  by_cases ht : G ≤ b
  · have f := clip hc.1 (a := c-13*b*G) (z := c+13*b*G) (by linarith) (by linarith)
    exact ⟨1,le_rfl,by linarith,f.unit h.inj (by decide) two le_rfl⟩
  let Q := G/b
  have hq : 1 ≤ Q := (Int.le_ediv_iff_mul_le (by omega : 0 < b)).mpr (by omega)
  have he : b*Q ≤ G := by rw [mul_comm]; exact Int.ediv_mul_le _ (by omega)
  have hq' : Q < G := by nlinarith
  have hh : G ≤ 2*b*Q := by
    have hr : G < (Q+1)*b := (Int.ediv_lt_iff_lt_mul
      (by omega : 0 < b)).mp (by unfold Q; omega)
    nlinarith
  refine ⟨Q,hq,hh,?_⟩
  intro x y z hx _ e hz ht hf
  have hr := mul_le_mul_of_nonneg_left he (by omega : 0 ≤ b)
  have f := hc.child_range x (b*b*Q)
    (by have := hx.1; linarith) (by have := hx.2; linarith)
  have t := ih _ Q hq hq' (h.down x) 0 z (by simpa using hz) (by simpa using ht)
    (by simpa using f) (by simpa [Fast,child,add_comm] using hf)
  simpa only [child,mul_zero,zero_add,show 2*z+x=y by omega] using t

theorem screen (h : Budget p K) (hg : 1 ≤ G) (hb : 64 ≤ b)
    (hc : Clean p (c-19*b*G) (c+19*b*G))
    (ih : ∀ q z, 1 ≤ z → z < G → Budget q K → Reach q b z) :
    Across p (c-4*G) (c+4*G) 1 G := by
  obtain ⟨Q,hq,he,child⟩ := child_screen h hg hb hc ih
  have hbg := mul_le_mul_of_nonneg_right hb (by omega : 0 ≤ G)
  have f := clip hc.1 (a := c-13*b*G) (z := c+13*b*G) (by linarith) (by linarith)
  let n := (4*b).toNat
  have hn : (n:ℤ) = 4*b := Int.toNat_of_nonneg (by omega)
  have core (x : ℤ) (hx : Band (c-4*G) (c+4*G) x) :
      Core (c-13*b*G) (c+13*b*G) (3*1*G*n) x := by
    obtain ⟨_,_⟩ := hx
    rw [hn]
    exact ⟨by linarith,by linarith⟩
  intro x y z hx hy e hz ht hf
  apply sweep f h.inj (.of_free h.free) (by decide : (0:ℤ)<1) one le_rfl hg hq
    child n x y z (core _ hx) (core _ hy) e hz ht _ hf
  rw [hn]
  linarith

end Erdos195.Beacon
