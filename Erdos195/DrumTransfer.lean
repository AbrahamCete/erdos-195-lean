import Erdos195.DrumEdge
import Erdos195.DrumBeat
import Erdos195.DrumNear
import Erdos195.DrumWide
import Erdos195.DrumThird

/-!
# Doubling preserves a pulse; tripling contracts separated turns

These statements apply to arbitrary strict linear orders of the
integers. Properness is used only later, to exclude a pulse.
-/

namespace Erdos195.Drum

def pull (R : RelationZ) (x d : ℤ) : RelationZ :=
  fun i j => R (x+i*d) (x+j*d)

def Quiet (R : RelationZ) := ∀ x d : ℤ, d ≠ 0 → ¬Pulse R x d ∧ ¬Pulse (dual R) x d

variable {R : RelationZ} {m x d y n : ℤ}

theorem center_pull : Center (pull R x d) y n ↔ Center R (x+y*d) (n*d) := by
  unfold Center pull
  rw [show x+(y-n)*d=x+y*d-n*d by ring, show x+(y+n)*d=x+y*d+n*d by ring]

theorem center_neg (l : Line R) (hd : d ≠ 0) : Center R x (-d) ↔ Center R x d := by
  unfold Center
  rw [sub_neg_eq_add,← sub_eq_add_neg]
  rw [l.flip (show x ≠ x+d by omega),l.flip (show x-d ≠ x by omega)]
  tauto

theorem pulse_pull : Pulse (pull R x d) y n ↔ Pulse R (x+y*d) (n*d) := by
  have E : x+(y+n)*d=x+y*d+n*d := by ring
  have W : x+(y-n)*d=x+y*d-n*d := by ring
  have L (k : ℤ) : x+(y-k*n)*d=x+y*d-k*(n*d) := by ring
  have H (k : ℤ) : x+(y+k*n)*d=x+y*d+k*(n*d) := by ring
  constructor <;> intro p
  · obtain ⟨e,w,l,r,a,b⟩ := p
    rw [center_pull,center_pull,L,L] at a
    rw [center_pull,center_pull,H,H] at b
    unfold pull at e w l r
    rw [E] at e; rw [W] at w; rw [L] at l; rw [H] at r
    exact ⟨e,w,l,r,a,b⟩
  · obtain ⟨e,w,l,r,a,b⟩ := p
    rw [← L,← L,← center_pull,← center_pull] at a
    rw [← H,← H,← center_pull,← center_pull] at b
    rw [← E] at e; rw [← W] at w; rw [← L] at l; rw [← H] at r
    exact ⟨e,w,l,r,a,b⟩

theorem Spaced.view (p : Spaced R m) (x : ℤ) (hd : d ≠ 0) : Spaced (pull R x d) m := by
  refine ⟨⟨fun h => p.asymm h,fun a b => p.trans a b,?_⟩,?_⟩
  · intro i j h
    exact p.total (fun e => h (mul_right_cancel₀ hd (add_left_cancel e)))
  · intro a h k hh hk hu ha hb
    rw [center_pull] at ha hb
    rw [show x+(a+k*h)*d=x+a*d+k*(h*d) by ring] at hb
    exact p.separate _ _ _ (mul_ne_zero hh hd) hk hu ha hb

theorem Spaced.reverse (p : Spaced R m) : Spaced (dual R) m := by
  refine ⟨p.toLine.rev,?_⟩
  intro x d n hd hn hu a b
  exact p.separate _ _ _ hd hn hu ((dual_center p.toLine hd).mp a)
    ((dual_center p.toLine hd).mp b)

theorem Quiet.view (p : Quiet R) (x : ℤ) (hd : d ≠ 0) : Quiet (pull R x d) := by
  intro y n hn
  obtain ⟨a,b⟩ := p (x+y*d) (n*d) (mul_ne_zero hn hd)
  exact ⟨fun e => a (pulse_pull.mp e),fun e => b ((pulse_pull (R := dual R)).mp e)⟩

theorem Quiet.reverse (p : Quiet R) : Quiet (dual R) :=
  fun x d hd => ⟨(p x d hd).2,(p x d hd).1⟩

private theorem unit (p : Spaced R 4) (q : Pulse R 0 1) :
    R 0 4 ∧ (Center R 4 2 ∨ Center R 6 2) := by
  constructor
  · by_contra hn
    exact rejectEdge ⟨R,p,q,hn⟩
  · by_contra! hn
    exact rejectBeat ⟨R,p,q,hn⟩

private theorem right (p : Spaced R 4) (hd : d ≠ 0) (q : Pulse R x d) :
    R x (x+4*d) ∧ (Center R (x+4*d) (2*d) ∨ Center R (x+6*d) (2*d)) := by
  have qc : Pulse (pull R x d) 0 1 := pulse_pull.mpr (by simpa using q)
  have := unit (p.view x hd) qc
  rw [center_pull,center_pull] at this
  simpa [pull] using this

theorem Pulse.neg (q : Pulse R x d) (l : Line R) (hd : d ≠ 0) : Pulse R x (-d) := by
  obtain ⟨a,b,c,e,ll,r⟩ := q
  exact ⟨by simpa [sub_eq_add_neg] using b,by simpa using a,
    by simpa using e,by simpa [sub_eq_add_neg] using c,
    by simpa [center_neg l hd] using r,by simpa [center_neg l hd,sub_eq_add_neg] using ll⟩

/-- The anchor x stays fixed at every doubling. -/
theorem Spaced.double (p : Spaced R 4) (hd : d ≠ 0) (q : Pulse R x d) :
    Pulse (dual R) x (2*d) := by
  obtain ⟨he,hr⟩ := right p hd q
  obtain ⟨hw,hl⟩ := right p (neg_ne_zero.mpr hd) (q.neg p.toLine hd)
  have z : 2*d ≠ 0 := by omega
  refine ⟨q.high,q.low,?_,?_,?_,?_⟩
  · rw [show 2*(2*d)=4*d by ring]
    simpa [dual,sub_eq_add_neg] using hw
  · rw [show 2*(2*d)=4*d by ring]
    exact he
  · rw [dual_center p.toLine z,dual_center p.toLine z,
      show 2*(2*d)=4*d by ring,show 3*(2*d)=6*d by ring]
    rw [show 2*(-d) = -(2*d) by ring,center_neg p.toLine z,center_neg p.toLine z] at hl
    simpa [sub_eq_add_neg] using hl
  · rw [dual_center p.toLine z,dual_center p.toLine z,
      show 2*(2*d)=4*d by ring,show 3*(2*d)=6*d by ring]
    exact hr

end Erdos195.Drum
