import Erdos195.CrestLink

/-! # A robust row estimate on an unaligned mesh -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {p : Ranking} {X T a n d D j : ℕ} {E : Finset ℕ}

private theorem choose (hd : 0 < d) (hn : d < n) :
    ∃ j : ℕ, 2*n ≤ d*2^j ∧ d*2^j < 4*n := by
  have g : ∃ j : ℕ, 2*n ≤ d*2^j :=
    ⟨2*n,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hd)⟩
  let i := Nat.find g
  have hi : 2*n ≤ d*2^i := Nat.find_spec g
  have hp : i ≠ 0 := by intro e;rw [e,pow_zero] at hi;omega
  have h := Nat.find_min g (show i-1 < i by omega)
  refine ⟨i,hi,?_⟩
  rw [show i=i-1+1 by omega,pow_succ,←mul_assoc]
  omega

theorem charge (v : Net p X T D (X/4) E)
    (hp : Function.Injective p) (h4 : Span.Protected p X)
    (lo : 2*X ≤ a) (hi : a ≤ 8*X) (room : 4194304*n ≤ X) :
    Charged p T a n D E := by
  intro d c dv hd hn f g
  obtain ⟨i,h₁,h₂⟩ := choose hd hn
  obtain ⟨⟨x,u,_,ox,_⟩,_⟩ := f.pair (by omega)
  let r := (x-a)%d
  have hr : r < d := Nat.mod_lt _ hd
  have he : c%d=(a+r)%d := by
    have hc : x%d=c%d := Nat.ModEq.of_dvd (dvd_mul_right d 2) ox
    rw [←hc]
    unfold r
    rw [Nat.add_mod_mod,Nat.add_sub_of_le u]
  have hw : Net p X T D ((guard 0+1)*(d*2^i)) E := by
    intro x t h
    obtain ⟨z₀,z₁,z₂,z₃,z₄,z₅⟩ := h
    rw [show guard 0=151200 by decide] at z₃
    apply v x t
    exact ⟨z₀,z₁,z₂,by dsimp at z₃ ⊢;omega,z₄,z₅⟩
  have q := hw.waiver hp h4 (a := a) (by omega) hi
    (by rw [show guard 0=151200 by decide];omega)
  have no : ¬Patch (sub p (↑(a+r:ℕ)) d) T 0 (2^i) :=
    fun h => link hd h₁ h hr he f g
  obtain ⟨z,hz⟩ := q d i r dv hd rfl hr no
  obtain ⟨z₀,z₁⟩ := mem_filter.mp hz
  exact card_pos.mpr ⟨z,mem_filter.mpr ⟨(mem_filter.mp z₀).1,z₁.trans he.symm⟩⟩

theorem row (v : Net p X T D (X/4) E)
    (hp : Function.Injective p) (h4 : Span.Protected p X)
    (lo : 2*X ≤ a) (hi : a ≤ 8*X) (room : 4194304*n ≤ X)
    (hd : 0 < D) (hw : n ≤ D*2^j) :
    count (tick p blank T) a n ≤ count (tick p blank T) (a+n) n +
      D*(j+1) + j^2*E.card :=
  (charge v hp h4 lo hi room).row hd hw

end Erdos195.Crest
