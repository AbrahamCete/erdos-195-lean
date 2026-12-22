import Erdos195.CrestRow

/-! # Price a straddling triple using the relative resolution only -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {p : Ranking} {X T n j d B s : ℕ} {E : Finset ℕ}

/-- An absolute number of rows suffices. No divisibility of their
length by the tested mesh is needed. -/
theorem toll (v : Net p X T d (X/4) E)
    (hp : Function.Injective p) (h4 : Span.Protected p X)
    (he : X=n*4194304) (hd : 0 < d) (hw : n ≤ d*2^j) :
    2*count (tick p blank T) (2*X) (2*X) ≤ count (tick p blank T) (4*X) (4*X) +
      4*4194304*(6*4194304*(d*(j+1)+j^2*E.card)) := by
  subst X
  apply double
  intro i l hi hl
  let c := d*(j+1)+j^2*E.card
  apply transfer (c := fun _ => c) _ (by simp [c]) hi hl
  intro u hu
  have hh := Nat.mul_le_mul_left n hu.le
  have h := row v hp h4 (a := 2*(n*4194304)+n*u) (by omega) (by omega)
    (by omega) hd hw
  simpa only [c,mul_add,mul_one,add_assoc] using h

theorem transversal (h : Dip p T X B) (v : Net p X T d (X/4) E)
    (hp : Function.Injective p) (h4 : Span.Protected p X)
    (hx : 0 < X) (hb : 0 < B) (he : X=n*4194304)
    (hd : 0 < d) (hw : n ≤ d*2^j) :
    X < 2^39*B*(d*(j+1)+j^2*E.card) := by
  have g := (tested p T hx hb).mp h
  have k := Nat.mul_le_mul_right B (toll v hp h4 he hd hw)
  have := Nat.mul_pos hb (Nat.mul_pos hd (Nat.succ_pos j))
  linarith only [g,k,this, Nat.zero_le (B*(j^2*E.card))]

theorem pack_at (h : Dip p T X B) (hp : Function.Injective p)
    (h4 : Span.Protected p X) (hx : 0 < X) (hb : 0 < B) (he : X=n*4194304)
    (hd : 0 < d) (hw : n ≤ d*2^j)
    (e : 2^39*B*(d*(j+1)+j^2*(E.card+3*s)) ≤ X) :
    ∃ S : Finset Tile, S.card=s+1 ∧ Pack S E (Shot p X T d (X/4)) := by
  let A := 2^39*B*j^2
  have hu : A*(E.card+3*s) ≤ X-2^39*B*(d*(j+1)) := by
    unfold A
    rw [mul_add,←mul_assoc _ (j^2)] at e
    omega
  apply pack _ hu
  intro R g
  by_contra hn
  have v : Net p X T d (X/4) R := by
    intro x t h'
    by_contra no
    exact hn ⟨_,h',clear_iff.mpr no⟩
  have hh := transversal h v hp h4 hx hb he hd hw
  unfold A at g
  rw [mul_add,←mul_assoc _ (j^2)] at hh e
  omega

end Erdos195.Crest
