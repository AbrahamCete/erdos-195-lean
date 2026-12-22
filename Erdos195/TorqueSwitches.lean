import Erdos195.TorquePulse
import Erdos195.TorquePanel0
import Erdos195.TorquePanel1
import Erdos195.TorquePanel2
import Erdos195.TorquePanel3
import Erdos195.TorquePanel4

/-!
# An exact power of two shared by opposite switches

In particular the two step lengths are odd multiples of the same
element of {1,2,4,8}, not just numbers of the same parity.
-/

namespace Erdos195.Torque
open Sprocket

def Lock (p : Ranking) (T : ℕ) : Prop :=
  ∃ v ∈ ([1,2,4,8] : List ℤ), Pulse p T v ∧ Pulse p T (-v)

variable {p : Ranking} {T : ℕ}

private theorem oriented (a : Function.Injective p) (f : FourFree p) (b : Peak p T)
    (m : ¬ Pulse p T 1) : Lock p T := by
  have c := exposed a b f test0
  have d := exposed a b f test1
  have e := exposed a b f test2
  have g := exposed a b f test3
  have h := exposed a b f test4
  simp [or_and_right,exists_or,m] at c d e g h
  by_cases q : Pulse p T 2
  · by_cases s : Pulse p T (-2)
    · exact ⟨2,by decide,q,s⟩
    have r := e.resolve_left s
    by_cases t : Pulse p T (-4)
    · exact ⟨4,by decide,r,t⟩
    exact ⟨8,by decide,(g.resolve_left t).resolve_left s,
      h.resolve_right (fun k => k.elim t s)⟩
  exact ⟨4,by decide,c.resolve_left q,d.resolve_right q⟩

theorem switches (a : Function.Injective p) (f : FourFree p) (b : Peak p T) :
    Lock p T := by
  by_cases u : Pulse p T 1
  · by_cases v : Pulse p T (-1)
    · exact ⟨1,by decide,u,v⟩
    obtain ⟨k,s,t,w⟩ :=
      oriented (flip_inj a) (flip_free f) (flip_peak b) (fun l => v l.flip)
    exact ⟨k,s,by simpa using w.flip,t.flip⟩
  exact oriented a f b u

end Erdos195.Torque
