import Erdos195.FoamPassage

/-! # A single class supports arbitrary finite common-landing patterns -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

/-- All offsets of the class up to an arbitrary bound occur jointly.
The universal quantifier is outside the heavy-set assertion. -/
def Fan (A : ℕ → ℕ) (k M q : ℕ) :=
  ∀ Q : ℕ, Heavy (fun m => ∃ T, Gather A k M Q q T m)

variable {s : Finset ℕ} {k D q r m M L Q T : ℕ} {P : ℕ → Prop} {A f : ℕ → ℕ}

theorem Fan.same (h : Fan A k M q) (e : r%M = q%M) : Fan A k M r := by
  intro Q
  unfold Gather
  rw [e]
  exact h Q

theorem Fan.zoom {N : ℕ} (h : Fan A k M q) (d : M ∣ N) : Fan A k N q := by
  intro Q
  apply (h Q).mono
  rintro m ⟨T,a,z⟩
  refine ⟨T,a,fun r h e => z r h ?_⟩
  rw [←Nat.mod_mod_of_dvd r d,←Nat.mod_mod_of_dvd q d,e]

theorem transfer (p : 0 < k) (v : k ≤ 2)
    (w : Heavy (fun n => ∃ T m, Parent k q m n ∧ Gather A k M Q q T m)) :
    Heavy (fun m => ∃ T, Gather A k M Q q T m) := by
  apply (w.late 1).push (fun n m => Parent k q m n) _ (q+2)
  · rintro n ⟨l,T,m,o,h⟩
    refine ⟨m,o,?_,?_,T,h⟩
    · obtain ⟨_,_,_,_⟩ := o;omega
    obtain ⟨t,a,e,z⟩ := o
    have := Nat.mul_le_mul_left q l
    rw [mul_one] at this
    rw [add_mul]
    interval_cases k <;> omega
  rintro i j t ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  interval_cases k <;> omega

theorem Field.fan (g : Field s k D P f) (p : 0 < k) (v : k ≤ 2)
    (a : Function.Injective A) : ∃ q ∈ s, Fan A k ((k+1)*D) q := by
  by_contra! no
  have bad (q : ℕ) (b : q ∈ s) : ∃ Q : ℕ, Thin (fun m => ∃ T, Gather A k ((k+1)*D) Q q T m) := by
    by_contra! e
    exact no q b e
  choose! Q h using bad
  let W := s.sup Q+s.sup id
  have light (q : ℕ) (b : q ∈ s) :
      Thin (fun n => ∃ T m, Parent k q m n ∧ Gather A k ((k+1)*D) W q T m) := by
    by_contra z
    apply (transfer p v z)
    refine (h q b).mono ?_
    rintro m ⟨T,w,r⟩
    exact ⟨T,w,fun i l => r i (l.trans ((le_sup (f := Q) b).trans (Nat.le_add_right ..)))⟩
  apply Cable.heavy (steep p v) (g.proj.inj a) (Q := W+2*D) _ (Thin.union s _ light)
  intro L
  obtain ⟨T,w⟩ := g.response p v (by unfold W;omega : s.sup id ≤ W) A L
  refine ⟨T*D,(w T le_rfl).weaken ?_⟩
  rintro n ⟨_,q,o,m,t,z⟩
  exact ⟨q,o,T,m,t,z⟩

end Erdos195.Foam
