import Erdos195.AperturePulse
import Erdos195.SurgeLock

/-!
# Sending a rise to a reflected interval

The anchor is allowed to be deep in the same tail as the centre.
Four candidate centres suffice to arrange all three strict edges,
without knowing any of the comparisons between the four lists.
-/

namespace Erdos195.Flare
open Direction Tide

abbrev Earlier (p : Ranking) : RelationZ := fun x y => p x < p y
abbrev Rise (p : Ranking) (x : ℤ) := p x < p (x+1)

/-- Only increasing fours, and only from this anchor, enter the relay. -/
def Guard (p : Ranking) (a : ℤ) :=
  ∀ b : ℤ, a < b → p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

/-- All widths below are in progression units. -/
structure Run (p : Ranking) (O : ℤ) (n : ℕ) : Prop where
  band : Corridor (Earlier p) O (1024*2^n)
  inj : Function.Injective p

variable {p : Ranking} {a b O x y : ℤ} {n : ℕ}

private theorem spare (f g h : ℤ → ℕ) (hf : Function.Injective f)
    (hg : Function.Injective g) (hh : Function.Injective h) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 3 ∧
      (∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ f j < f i) ∧
      (∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ g j < g i) ∧
      (∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ h j < h i) := by
  let S := Finset.Icc (0:ℤ) 3
  have hs : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl,by decide⟩⟩
  obtain ⟨r,hr,h₁⟩ := Finset.exists_min_image S f hs
  obtain ⟨s,hs',h₂⟩ := Finset.exists_min_image S g hs
  obtain ⟨t,ht,h₃⟩ := Finset.exists_min_image S h hs
  obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({r,s,t} : Finset ℤ)) (t := S) (by
      have ha := Finset.card_insert_le r ({s,t} : Finset ℤ)
      have hb := Finset.card_insert_le s ({t} : Finset ℤ)
      simp [S, Int.card_Icc] at ha hb ⊢
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  obtain ⟨hi,h₄,h₅,h₆⟩ := hi
  have h₇ := Finset.mem_Icc.mp hi
  exact ⟨i,h₇.1,h₇.2,⟨r,(Finset.mem_Icc.mp hr).1,(Finset.mem_Icc.mp hr).2,
    lt_of_le_of_ne (h₁ i hi) (hf.ne (Ne.symm h₄))⟩,
    ⟨s,(Finset.mem_Icc.mp hs').1,(Finset.mem_Icc.mp hs').2,
    lt_of_le_of_ne (h₂ i hi) (hg.ne (Ne.symm h₅))⟩,
    ⟨t,(Finset.mem_Icc.mp ht).1,(Finset.mem_Icc.mp ht).2,
    lt_of_le_of_ne (h₃ i hi) (hh.ne (Ne.symm h₆))⟩⟩

theorem Run.either (w : Run p O n) (ho : O ≤ x) : Rise p x ∨ Rise p (x+1) := by
  have ht : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have := (w.band.patch x ho).either (a := x) (by omega) (by decide : (0:ℤ) < 1)
    (by omega)
  simpa only [Rise,Earlier,show x+1+1=x+2*1 by ring] using this

/-- The travel distance is independent of the width used for local
calculations. Only even neighbours up to distance 18 are needed. -/
structure Access (p : Ranking) (O : ℤ) (n : ℕ) (D : ℤ) : Prop extends Run p O n where
  arrive : ∀ {x y g : ℤ}, O ≤ x → x < y → y-x ≤ D → x%2 ≠ y%2 →
    0 < g → g%2 = 0 → g ≤ 18 → Rise p x → p (y-g) < p y → p x < p y
  leave : ∀ {x y g : ℤ}, O ≤ x → x < y → y-x ≤ D → x%2 ≠ y%2 →
    0 < g → g%2 = 0 → g ≤ 18 → p x < p (x+g) → p (y-1) < p y → p x < p y

/-- The original one-orientation comparison still gives quadratic reach. -/
theorem Run.access (w : Run p O n) : Access p O n (2^n*2^n) where
  toRun := w
  arrive := fun hx hxy hd he hg hp hu =>
    w.band.arriving hx hxy hd he hg hp (mul_le_mul_of_nonneg_right (by omega) (by positivity))
  leave := fun hx hxy hd he hg hp hu =>
    w.band.leaving hx hxy hd he hg hp (mul_le_mul_of_nonneg_right (by omega) (by positivity))

variable {reach : ℤ}

theorem Access.link (w : Access p O n reach) (ho : O ≤ x) (hl : x < y)
    (hd : y-x ≤ reach) (hp : x%2 ≠ y%2) (hr : Rise p x) {z : ℤ}
    (hz : p z < p y) (he : z%2 = y%2) (ha : y-z ≤ 18) (hb : z-y ≤ 18) :
    p x < p y := by
  have h₁ : (1:ℤ) ≤ 2^n := one_le_pow₀ (by decide)
  have h₂ (g : ℤ) (hg : 0 < g) (hg' : g ≤ 18) (he' : g%2 = 0)
      (hu : p (y-g) < p y) : p x < p y :=
    w.arrive ho hl hd hp hg he' hg' hr hu
  by_cases h : z < y
  · exact h₂ (y-z) (by omega) ha (by omega) (by rwa [show y-(y-z)=z by omega])
  have : z ≠ y := by rintro rfl; omega
  apply h₂ (z-y) (by omega) hb (by omega)
  have hh := (w.band.patch y (by omega)).either (a := y-(z-y)) (by omega)
    (by omega : 0 < z-y) (by omega)
  rw [show y-(z-y)+(z-y)=y by omega,show y-(z-y)+2*(z-y)=z by omega] at hh
  exact hh.resolve_right (w.band.asymm hz)

/-- Four consecutive rises of one parity near b, and an opposite rise
near a (or an old anchor there), send the first parity towards 2b-a. -/
theorem Access.echo (w : Access p O n reach) (ha : Guard p a) (ho : O ≤ b) (hl : a < b)
    (hd : b-a+6 ≤ reach) (hp : a%2 ≠ b%2)
    (he : (O ≤ a ∧ Rise p a) ∨ ∀ i : ℤ, 0 ≤ i → i ≤ 3 → p a < p (b+2*i))
    (hr : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → Rise p (b+2*i)) :
    ∃ z, 2*b-a+1 ≤ z ∧ z ≤ 2*b-a+13 ∧ z%2 = b%2 ∧ Rise p z := by
  let B (i : ℤ) := b+2*i
  let C (i : ℤ) := 2*(b+2*i)-a
  let D (i : ℤ) := 3*(b+2*i)-2*a
  obtain ⟨i,hi,hu,⟨j,hj,hj',hj''⟩,⟨k,hk,hk',hk''⟩,⟨l,hl',hl'',hl'''⟩⟩ :=
    spare (fun i => p (B i)) (fun i => p (C i)) (fun i => p (D i))
      (fun _ _ h => by have := w.inj h; unfold B at this; omega)
      (fun _ _ h => by have := w.inj h; unfold C at this; omega)
      (fun _ _ h => by have := w.inj h; unfold D at this; omega)
  have h₁ : p a < p (B i) := by
    rcases he with ⟨ho',he⟩|he
    · exact w.link ho' (by unfold B; omega) (by unfold B; omega) (by unfold B; omega)
        he hj'' (by unfold B; omega) (by unfold B; omega) (by unfold B; omega)
    · exact he i hi hu
  have h₂ : p (B i) < p (C i) :=
    w.link (by unfold B; omega) (by unfold B C; omega) (by unfold B C; omega)
      (by unfold B C; omega) (hr i hi hu) hk'' (by unfold C; omega)
      (by unfold C; omega) (by unfold C; omega)
  have h₃ : ¬ Rise p (C i) := by
    intro ht
    exact ha (B i) (by unfold B; omega) h₁ h₂
      (w.link (x := C i) (y := D i) (by unfold C; omega) (by unfold C D; omega)
        (by unfold C D; omega) (by unfold C D; omega) ht hl''' (by unfold D; omega)
        (by unfold D; omega) (by unfold D; omega))
  exact ⟨C i+1,by unfold C; omega,by unfold C; omega,by unfold C; omega,
    (w.either (by unfold C; omega)).resolve_left h₃⟩

end Erdos195.Flare
