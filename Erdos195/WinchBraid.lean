import Erdos195.WinchLink

/-!
# An infinite alternating sequence of concrete mixed demands

The next step is a multiple of the previous one, at least twice as
large. Each cut can independently be moved forward beyond an arbitrary
specified floor. Choosing zero always straddles the preceding target
rank exactly.
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Erdos195.Ferry

structure Point (B A : Ray) where
  src : ℕ
  dst : ℕ
  tooth : Tooth B A src dst

variable {B A : Ray}

def Point.step (p : Point B A) := p.dst + p.src + 1

def Over (T : ℕ) (p : Point B A) (q : Point A B) :=
  Link B A p.src p.dst (max (A p.dst) T) q.src q.dst

theorem Point.pass (p : Point B A) (a : Function.Injective A)
    (b : Function.Injective B) (c : Clean B) (T : ℕ) :
    ∃ q : Point A B, Over T p q := by
  obtain ⟨s,t,e⟩ := p.tooth.link a b c (le_max_left _ T)
  exact ⟨⟨s,t,e.hook.tooth⟩,e⟩

theorem Over.motion {T : ℕ} {p : Point B A} {q : Point A B} (h : Over T p q) :
    p.dst ≤ q.src ∧ p.src+p.step ≤ q.dst ∧
      p.step ∣ q.step ∧ 2*p.step ≤ q.step :=
  ⟨h.source,h.target,h.hook.mesh,h.grow⟩

theorem Over.straddle {T : ℕ} {p : Point B A} {q : Point A B} (h : Over T p q) :
    A q.src ≤ max (A p.dst) T ∧ max (A p.dst) T < A (q.src+q.step) := by
  have v := h.hook.fresh
  exact ⟨h.hook.old,by rwa [show q.src+q.step = 2*q.src+q.dst+1 by unfold Point.step; omega]⟩

theorem Over.align {T : ℕ} {p : Point B A} {q : Point A B} (h : Over T p q)
    (c : NoCross A B) : A q.src < A p.dst ∨ B p.src < B q.dst :=
  Link.align h p.tooth c

/-- Two explicit strands; the intermediate and successor indices are
not chosen independently. The whole sequence starts at a prescribed
direct 2+2 push satisfying the angular bounds. -/
theorem braid (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (d : Clean B) (p : Point B A) (U V : ℕ → ℕ) :
    ∃ P : ℕ → Point B A, ∃ Q : ℕ → Point A B, P 0 = p ∧
      ∀ n, Over (U n) (P n) (Q n) ∧ Over (V n) (Q n) (P (n+1)) := by
  let f (n : ℕ) (r : Point B A) := Classical.choose (r.pass a b d (U n))
  let g (n : ℕ) (s : Point A B) := Classical.choose (s.pass b a c (V n))
  let P (n : ℕ) : Point B A := Nat.rec (motive := fun _ => Point B A) p (fun i r => g i (f i r)) n
  exact ⟨P,fun n => f n (P n),rfl,fun n =>
    ⟨Classical.choose_spec ((P n).pass a b d (U n)),
      Classical.choose_spec ((f n (P n)).pass b a c (V n))⟩⟩

theorem start (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (z : ℕ) :
    ∃ p : Point B A, z ≤ p.src ∧ z+1 ∣ p.step := by
  obtain ⟨j,x,h⟩ := from_pair a b c
    (show Span z (z+1) from ⟨by omega,by omega,by omega⟩)
  exact ⟨⟨j,x,h.tooth⟩,h.start,h.mesh⟩

end Erdos195.Winch
