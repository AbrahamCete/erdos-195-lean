import Erdos195.RayStep

/-! # Reflection interchanges the nonnegative and strictly negative integers. -/

namespace Erdos195.Ray

def rev (x : ℤ) := -x-1

@[simp] theorem rev_rev (x) : rev (rev x) = x := by unfold rev; omega

def Tape.revTape (t : Tape) : Tape where
  p x := t.p (rev x)
  n := t.n
  bound x := t.bound _
  inj := by
    intro x y hx he
    simpa using congrArg rev (t.inj hx he)

@[simp] theorem Tape.rev_rev (t : Tape) : t.revTape.revTape = t := by
  cases t
  simp [revTape]

theorem Grows.revTape {t u : Tape} (g : Grows t u) : Grows t.revTape u.revTape :=
  ⟨g.mono, fun x => g.old (rev x), fun x => g.new (rev x)⟩

@[simp] theorem Tape.p_rev (t : Tape) (x : ℤ) : t.revTape.p (rev x) = t.p x := by
  simp [revTape]

@[simp] theorem Tape.seen_rev (t : Tape) (x : ℤ) : t.revTape.Seen (rev x) ↔ t.Seen x := by
  simp [Seen, revTape]

end Erdos195.Ray
