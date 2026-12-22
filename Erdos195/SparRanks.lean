import Erdos195.SparDuel

/-! # Positive distances and the reflected ray -/

namespace Erdos195.Spar
open Erdos195.Keel Erdos195.Mast Erdos195.Boom

open Erdos195.RayMerge

/-- Only indices at positive distance from the origin are used. -/
def view (F : ℕ → ℕ) (s : Bool) :=
  axis (fun i j => Sign s (F (j+1)) (F (i+1)))

def nearSite (d z x : ℕ) := z+x*d
def farSite (d z y : ℕ) := y*d-(z+1)

variable {F A B : Ray} {s : Bool} {d z x y : ℕ}

theorem viewed (h : Function.Injective (fun i => F (i+1))) (s : Bool) : Track (view F s) := by
  apply axis_order
  cases s <;> simp only [Sign,Bool.false_eq_true,↓reduceIte]
  · exact ⟨fun a b => lt_trans a b,fun a b => lt_asymm a b,
      fun ne => lt_or_gt_of_ne (h.ne ne)⟩
  exact ⟨fun a b => lt_trans b a,fun a b => lt_asymm b a,
    fun ne => lt_or_gt_of_ne (h.ne ne.symm)⟩

theorem sign (a : view F s x y) (p : 0 < x) (q : 0 < y) : Sign s (F y) (F x) := by
  rw [view,axis_iff p q,Nat.sub_add_cancel p,Nat.sub_add_cancel q] at a
  exact a

theorem nearView (h : Function.Injective A) (p : 0 < d) (z : ℕ) (s : Bool) :
    Track (view (fun i => A (nearSite d z i)) s) := by
  apply viewed
  intro i j e
  have v := h e
  unfold nearSite at v
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right p (Nat.add_left_cancel v))

theorem farView (h : Function.Injective B) (p : z < d) (s : Bool) :
    Track (view (fun i => B (farSite d z i)) s) := by
  apply viewed
  intro i j e
  have v := h e
  unfold farSite at v
  rw [add_mul,add_mul,one_mul] at v
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<d) (by omega)

theorem distance (p : z < d) (q : 0 < y) :
    nearSite d z x + farSite d z y + 1 = (x+y)*d := by
  have := Nat.le_mul_of_pos_left d q
  unfold nearSite farSite
  rw [add_mul];omega

theorem nearThreat (h : Threat (view (fun i => A (nearSite d z i)) s) x y)
    (p : z < d) (a : 0 < x) (b : 0 < y) :
    let X := nearSite d z x
    let Y := farSite d z y
    let T := X+Y+1
    Sign s (A (X+T)) (A X) ∧ Sign s (A (X+2*T)) (A (X+T)) := by
  dsimp only
  rw [distance p b]
  have u := sign h.1 a (by omega)
  have v := sign h.2 (by omega) (by omega)
  simpa only [nearSite,add_mul,mul_assoc,add_assoc] using And.intro u v

theorem farThreat (h : Threat (view (fun i => B (farSite d z i)) s) y x)
    (p : z < d) (a : 0 < x) (b : 0 < y) :
    let X := nearSite d z x
    let Y := farSite d z y
    let T := X+Y+1
    Sign s (B (Y+T)) (B Y) ∧ Sign s (B (Y+2*T)) (B (Y+T)) := by
  dsimp only
  rw [distance p b]
  have u := sign h.1 b (by omega)
  have v := sign h.2 (by omega) (by omega)
  have := Nat.le_mul_of_pos_left d b
  have e : farSite d z (y+(y+x)) = farSite d z y+(x+y)*d := by
    unfold farSite;rw [add_mul,add_comm y x];omega
  have f : farSite d z (y+2*(y+x)) = farSite d z y+2*((x+y)*d) := by
    unfold farSite;rw [add_mul,mul_assoc,add_comm y x];omega
  rw [e] at u
  rw [e,f] at v
  exact ⟨u,v⟩

end Erdos195.Spar
