import Erdos195.SwellPool

/-! # Transport from and to an individual short edge -/

namespace Erdos195.Swell
open Erdos195.Span Flare

def Reached (m x y : ℤ) := 0 ≤ x ∧ x < y ∧ y-x ≤ 16*start*m

def Opp (q x y : ℤ) := ∃ z, z%2 = 1 ∧ y = x+q*z

abbrev Tiny (q : ℤ) := q=1 ∨ q=2

variable {p : Ranking} {x y m q : ℤ}

private theorem tiny (hq : Tiny q) : Dy q ∧ q ≤ 4*Q := by
  rcases hq with rfl|rfl
  · exact ⟨⟨0,rfl⟩,by decide⟩
  exact ⟨⟨1,by decide⟩,by decide⟩

private theorem scale (hq : Tiny q) (hl : Reached m x y) (ho : Opp q x y) :
    ∃ z, z%2=1 ∧ y=x+q*z ∧ 0 < z ∧ z ≤ 16*start*m := by
  obtain ⟨z,hz,he⟩ := ho
  have hp := (tiny hq).1.pos
  have hh : 0 < z := pos_of_mul_pos_right (show 0 < q*z by have := hl.2.1;omega) hp.le
  exact ⟨z,hz,he,hh,(le_mul_of_one_le_left hh.le (show 1 ≤ q from hp)).trans
    (by have := hl.2.2;omega)⟩

theorem Purse.signal (w : Purse p m) (hq : Tiny q) (hl : Reached m x y) (ho : Opp q x y)
    (hx : p x < p (x+q)) {g : ℤ} (hg : 0 < g) (he : g%2 = 0) (hb : g ≤ 18)
    (hy : p (y-q*g) < p y) : p x < p y := by
  obtain ⟨z,hz,he',hp,hu⟩ := scale hq hl ho
  have hv := w.long (a := x) (by have := hl.1;have := w.pos;omega) (tiny hq).1 (tiny hq).2
  have := hv.arrive (x := 0) (by decide) hp (by omega) (by omega) hg he hb
    (by simpa [Rise,lane] using hx) (by
      unfold lane;rw [mul_sub,←add_sub_assoc,←he'];exact hy)
  simpa only [lane,mul_zero,add_zero,←he'] using this

theorem Purse.echo (w : Purse p m) (hq : Tiny q) (hl : Reached m x y) (ho : Opp q x y)
    (hy : p (y-q) < p y) {g : ℤ} (hg : 0 < g) (he : g%2 = 0) (hb : g ≤ 18)
    (hx : p x < p (x+q*g)) : p x < p y := by
  obtain ⟨z,hz,he',hp,hu⟩ := scale hq hl ho
  have hv := w.long (a := x) (by have := hl.1;have := w.pos;omega) (tiny hq).1 (tiny hq).2
  have := hv.leave (x := 0) (by decide) hp (by omega) (by omega) hg he hb
    (by simpa [lane] using hx) (by
      unfold lane;rw [mul_sub,mul_one,←add_sub_assoc,←he'];exact hy)
  simpa only [lane,mul_zero,add_zero,←he'] using this

private theorem stride {a b : ℤ} (hq : Tiny q)
    (h₁ : Opp q x a) (h₂ : Opp q x b) (hl : a < b) (hu : b-a < 16) :
    ∃ g, 0 < g ∧ g%2 = 0 ∧ g ≤ 18 ∧ b-a = q*g := by
  obtain ⟨i,hi,he⟩ := h₁
  obtain ⟨j,hj,hf⟩ := h₂
  refine ⟨j-i,?_,by omega,?_,by rw [mul_sub];omega⟩ <;> rcases hq with rfl|rfl <;> omega

/-- Among sites aligned with an outgoing edge, two nearby ones cannot
both be earlier than its start. -/
theorem Purse.tooSoon (w : Purse p m) (hq : Tiny q)
    (hx : p x < p (x+q)) {a b : ℤ} (ha : Reached m x a) (hb : Reached m x b)
    (h₁ : Opp q x a) (h₂ : Opp q x b) (hl : a < b) (hu : b-a < 16)
    (ht : p a < p x) (ht' : p b < p x) : False := by
  obtain ⟨g,hg,he,hg',eq⟩ := stride hq h₁ h₂ hl hu
  have hp := ha.1
  have hs := ha.2.1
  have hh := (w.base.band.patch (a-(b-a)) (by omega)).either (a := a-(b-a))
    (by omega) (by omega : 0 < b-a) (by omega)
  rw [sub_add_cancel,show a-(b-a)+2*(b-a)=b by omega] at hh
  rcases hh with h|h
  · exact not_lt.mpr ht.le (w.signal hq ha h₁ hx hg he hg' (by rwa [←eq]))
  exact not_lt.mpr ht'.le (w.signal hq hb h₂ hx hg he hg' (by rwa [←eq,sub_sub_cancel]))

theorem Opp.rev (h : Opp q x y) : Opp q y x := by
  obtain ⟨z,hz,hz'⟩ := h
  exact ⟨-z,by omega,by rw [mul_neg];omega⟩

/-- The dual estimate at a terminal incoming edge. -/
theorem Purse.tooLate (w : Purse p m) (hq : Tiny q)
    (hy : p (y-q) < p y) {a b : ℤ} (ha : Reached m a y) (hb : Reached m b y)
    (h₁ : Opp q y a) (h₂ : Opp q y b) (hl : a < b) (hu : b-a < 16)
    (ht : p y < p a) (ht' : p y < p b) : False := by
  obtain ⟨g,hg,he,hg',eq⟩ := stride hq h₁ h₂ hl hu
  have hp := ha.1
  have hh := (w.base.band.patch a (by omega)).either (a := a)
    (by omega) (by omega : 0 < b-a) (by omega)
  rw [show a+(b-a)=b by omega,show a+2*(b-a)=b+(b-a) by omega] at hh
  rcases hh with h|h
  · exact not_lt.mpr ht.le (w.echo hq ha h₁.rev hy hg he hg' (by rwa [←eq,add_sub_cancel]))
  exact not_lt.mpr ht'.le (w.echo hq hb h₂.rev hy hg he hg' (by rwa [←eq]))

end Erdos195.Swell
