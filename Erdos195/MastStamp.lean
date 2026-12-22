import Erdos195.MastRays

/-! # All three mixed demands in one comparison word -/

namespace Erdos195.Mast
open Erdos195.Keel

open Erdos195.RayMerge

/-- Five comparisons in left-to-right spatial order; omit the one across
the seam. The first four already describe both directions of Ahead. -/
abbrev Stamp := Bool × Bool × Bool × Bool × Bool

def far (w : Stamp) := w.1
def left (w : Stamp) := w.2.1
def radial (w : Stamp) := w.2.2.1
def right (w : Stamp) := w.2.2.2.1
def tip (w : Stamp) := w.2.2.2.2

def outer (q : ℕ) (u : Bool) (w : Stamp) :=
  if u then if q=1 then left w else far w
  else if q=1 then right w else tip w

def Match (s : Bool) (w : Stamp) :=
  (radial w = s ∧ right w = s) ∨ (radial w = s ∧ left w = s) ∨
    (far w = s ∧ left w = s)

def Read (A B : Ray) (x y : ℕ) (w : Stamp) :=
  let t := x+y+1
  Sign (far w) (B (y+2*t)) (B (y+t)) ∧ Sign (left w) (B (y+t)) (B y) ∧
  Sign (radial w) (A x) (A (x+t)) ∧ Sign (right w) (A (x+t)) (A (x+2*t)) ∧
  Sign (tip w) (A (x+2*t)) (A (x+3*t))

def word (A B : Ray) (x y : ℕ) : Stamp :=
  let t := x+y+1
  (decide (B (y+2*t) < B (y+t)),decide (B (y+t) < B y),decide (A x < A (x+t)),
    decide (A (x+t) < A (x+2*t)),decide (A (x+2*t) < A (x+3*t)))

variable {A B : Ray} {s : Bool} {x y : ℕ} {w : Stamp}

theorem read (ha : Function.Injective A) (hb : Function.Injective B) (x y : ℕ) :
    Read A B x y (word A B x y) := by
  have cmp (a b : ℕ) (ne : a ≠ b) : Sign (decide (a < b)) a b := by
    simp only [Sign,decide_eq_true_eq]
    split <;> omega
  unfold Read word far left radial right tip
  dsimp only
  exact ⟨cmp _ _ (hb.ne (by omega)),cmp _ _ (hb.ne (by omega)),cmp _ _ (ha.ne (by omega)),
    cmp _ _ (ha.ne (by omega)),cmp _ _ (ha.ne (by omega))⟩

theorem sign_cut {a b : ℕ} (h : Sign s a b) : (s=true ↔ a<b) ∧ (s=false ↔ b<a) := by
  cases s <;> simp only [Sign,Bool.false_eq_true,↓reduceIte] at h <;> simp <;> omega

theorem Read.arrow (h : Read A B x y w) : Match s w ↔ Arrow A B s x y := by
  obtain ⟨b,c,d,e,_⟩ := h
  cases s <;> simp only [Match,Arrow,Ahead,Bool.false_eq_true,↓reduceIte,
    (sign_cut b).1,(sign_cut b).2,(sign_cut c).1,(sign_cut c).2,
    (sign_cut d).1,(sign_cut d).2,(sign_cut e).1,(sign_cut e).2,add_comm y x]
  tauto

theorem Read.lock (h : Read A B x y w) (g : NoCross A B) (v : Across A B (!s) x y) :
    ¬ Match s w := by
  intro e
  have q := h.arrow.mp e
  cases s <;> simp only [Across,Arrow,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,↓reduceIte] at v q
  · exact noCross_iff.mp g _ _ v q.demand
  exact noCross_iff.mp g _ _ q.demand v

theorem Read.tail (h : Read A B x y w) (ca : RayMerge.Clean A) (e : radial w = right w) :
    tip w = !(radial w) := by
  obtain ⟨_,_,a,b,c⟩ := h
  rw [←e] at b
  cases v : radial w <;> cases u : tip w <;>
    simp only [u,v,Sign,Bool.false_eq_true,Bool.not_false,Bool.not_true,↓reduceIte]
      at a b c ⊢
  · exact ca _ _ _ _ (by omega) (by omega) c b a
  exact False.elim (ca _ _ _ _ (by omega) (by omega) a b c)

end Erdos195.Mast
