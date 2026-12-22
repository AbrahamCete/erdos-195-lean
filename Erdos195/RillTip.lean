import Erdos195.RillLadder

/-! # A binary change freezes its left class down to the last tested bit -/

namespace Erdos195.Rill

variable {R : RelationZ} {A : ℤ → Prop} {n d : ℕ} {a : ℤ}

theorem jump_down (hj : Jump R (a-2) 2 ∨ Jump R a 2) :
    ∃ b, (b=a/2-1 ∨ b=a/2) ∧ Jump (Sub R (a%2) 2) b 1 := by
  rcases hj with h|h
  · refine ⟨_,.inl rfl,?_⟩
    simp only [Jump,Sub,show a%2+2*(a/2-1)=a-2 by omega,
      show a%2+2*(a/2-1+1)=a-2+2 by omega,
      show a%2+2*(a/2-1+2*1)=a-2+2*2 by omega]
    exact h
  refine ⟨_,.inr rfl,?_⟩
  simp only [Jump,Sub,show a%2+2*(a/2)=a by omega,
    show a%2+2*(a/2+1)=a+2 by omega,show a%2+2*(a/2+2*1)=a+2*2 by omega]
  exact h

theorem Exposed.freeze (h : Exposed R n d A) (v : Ladder Rules R n) (hd : d ≤ n)
    (ha : -2 ≤ a) (hu : a < 2^n) (hj : Jump R a 1) (le : ∀ x, A x → x ≤ a+1) :
    Cover A d 1 := by
  induction d generalizing R n a A with
  | zero => exact Cover.zero A
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hw : Bit (a%2) := by unfold Bit; omega
      have hh (x : ℤ) (hx : A x) : x ≤ a ∧ x%2 = a%2 :=
        v.top.before ha hu hj (h x hx).1 (le x hx) (h x hx).2.2.first
      have he : Cover (child A (1-a%2)) d 0 := by
        apply Cover.empty
        intro x hx
        have := (hh (2*x+(1-a%2)) hx).2;omega
      obtain ⟨b,hb,hb'⟩ := jump_down (v.top.carry ha hu hj)
      have hh' := hu
      rw [pow_succ] at hh'
      refine Cover.split hw (ih (h.down hw) (v.down hw) (by omega)
        (by omega) (by omega) hb' ?_) he
      intro x hx
      have := (hh (2*x+a%2) hx).1
      omega

/-- Only one branch can split freely. A jump on the parent row
forces another jump, at the same seam, in the other branch. -/
theorem Exposed.words (h : Exposed R n d A) (v : Ladder Rules R n) (hd : d ≤ n) :
    Cover A d (d+1) := by
  induction d generalizing R n A with
  | zero => exact Cover.zero A
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      by_cases hw : ∃ a : ℤ, 0 ≤ a ∧ a < 2^(n+1) ∧ Jump R a 1
      · obtain ⟨a,ha,hu,hj⟩ := hw
        have hb : Bit (a%2) := by unfold Bit;omega
        have hb' : Bit (1-a%2) := by unfold Bit;omega
        have he (x : ℤ) (hx : child A (a%2) x) : 2*x+a%2 ≤ a := by
          obtain ⟨_,hu',hn⟩ := h (2*x+a%2) hx
          by_cases hl : a+1 < 2*x+a%2
          · have := v.top.after (by omega) hu hj hu' hl hn.first;omega
          exact (v.top.before (by omega) hu hj (by omega) (by omega) hn.first).1
        obtain ⟨b,hb₁,hb₂⟩ := jump_down (v.top.carry (by omega) hu hj)
        rw [pow_succ] at hu
        have hc := (h.down hb).freeze (v.down hb) (by omega) (by omega) (by omega) hb₂
          (fun x hx => by have := he x hx;omega)
        exact (Cover.split hb hc (ih (h.down hb') (v.down hb') (by omega))).mono (by omega)
      by_cases hv : ∃ x, A x
      · obtain ⟨x,hx⟩ := hv
        obtain ⟨hl,hu,hn⟩ := h x hx
        have hb : Bit (x%2) := by unfold Bit;omega
        have he : Cover (child A (1-x%2)) d 0 := by
          apply Cover.empty
          intro y hy
          obtain ⟨hl',hu',hn'⟩ := h (2*y+(1-x%2)) hy
          rcases lt_or_ge x (2*y+(1-x%2)) with ho|ho
          · obtain ⟨a,ha,hb,hj⟩ := v.top.between hl hu' ho hn.first hn'.first (by omega)
            exact hw ⟨a,by omega,by omega,hj⟩
          obtain ⟨a,ha,hb,hj⟩ :=
            v.top.between hl' hu (by omega) hn'.first hn.first (by omega)
          exact hw ⟨a,by omega,by omega,hj⟩
        exact (Cover.split hb (ih (h.down hb) (v.down hb) (by omega)) he).mono (by omega)
      exact (Cover.empty (not_exists.mp hv) _).mono (by omega)

end Erdos195.Rill
