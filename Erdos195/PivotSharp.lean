import Erdos195.PivotCertificate
import Erdos195.Sharp

/-!
# Sharp radius of the abstract two-lane test

The witness here is a projected clock, not a rank on the original
stencil. It shows the precise limitation of this projection without
the additional mixed-offset inequalities of the full problem.
-/

namespace Erdos195.Pivot

/-- A two-lane model with no a priori radius cap. -/
structure Model where
  time : ℤ → ℕ → ℕ
  old : ℤ → Prop
  mark : ℤ → Prop
  inside : ∀ i, i.natAbs ≤ 12 → old i
  distinct : ∀ i u j v, u ≤ 1 → v ≤ 1 → (i ≠ j ∨ u ≠ v) → time i u ≠ time j v
  start : ∀ i u v, i ≠ 0 → u ≤ 1 → v ≤ 1 → time 0 v < time i u
  prior : ∀ i u j v, u ≤ 1 → v ≤ 1 → time i u < time j v → old j → old i
  agree : ∀ i j, old i → old j → time i 0 < time j 0 → time i 1 < time j 1
  closed : ∀ i j, time i 0 < time j 0 → time j 0 < time (2*j-i) 0 → old (2*j-i) →
      old (3*j-2*i) ∧ time (3*j-2*i) 0 < time (2*j-i) 0
  send : ∀ i j, i ≠ j → old j →
    time i 0 < time j 1 → ¬old (2*j-i) → ¬old (3*j-2*i) → mark (2*j-i)
  take : ∀ i j, i ≠ j → old j →
    time i 1 < time j 0 → ¬old (2*j-i) → ¬old (3*j-2*i) → ¬mark (3*j-2*i)

theorem Model.large (f : Model) : ∃ i : ℤ, f.old i ∧ 60 ≤ i.natAbs := by
  by_contra hn
  exact impossible {
    time := f.time, old := f.old, mark := f.mark
    inside := f.inside
    outside := fun i hi _ ho => hn ⟨i,ho,hi⟩
    distinct := f.distinct
    start := fun i u v h _ => f.start i u v h
    prior := fun i u j v _ _ => f.prior i u j v
    agree := fun i j _ _ => f.agree i j
    closed := fun i j _ _ _ => f.closed i j
    send := fun i j _ _ => f.send i j
    take := fun i j _ _ => f.take i j }

namespace Witness

/-- Encode a lane by the low bit, including at negative columns. -/
def word : List ℤ :=
  [0, 1, 24, 72, -20, -16, -120, 4, -8, 80, 40, 20, 64, 25, 32,
   73, -96, -100, -48, -24, 12, 16, -4, 8, -19, -15, -119, -60, -12, 5,
   -7, 81, 41, 21, 65, 33, -95, -99, -47, -23, 13, 17, -3, 9, -59,
   -11, 23, -9, -17, -13, -5, -21, 51, 22, 11, 19, 15, -10, -18, -14,
   -6, 3, -1, 7, -22, 50, 10, 18, 14, 2, -2, 6]

def live : List ℤ :=
  [-60, -50, -48, -30, -24, -12, -11, -10, -9, -8, -7, -6, -5, -4,
   -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10,
   11, 12, 16, 20, 25, 32, 36, 40]

def time (i : ℤ) (u : ℕ) := Radius.fromWord word (2*i+u)

def flag (i : ℤ) : Bool :=
  if i%2 = 0 then decide (i ∉ ([-222,-216,-180,-174,-168,-162,-150,-144,-114,
    -78,-74,96,102,108,120] : List ℤ))
  else decide (i ∈ ([-13,13,15] : List ℤ))

theorem status {i : ℤ} {u : ℕ} (hu : u ≤ 1) : time i u < word.length ↔ i ∈ live := by
  unfold time
  rw [Radius.fromWord_old]
  have hw : ∀ x ∈ word, x/2 ∈ live := by decide +kernel
  have hl : ∀ i ∈ live, 2*i ∈ word ∧ 2*i+1 ∈ word := by decide +kernel
  constructor
  · intro hm
    simpa only [show (2*i+u)/2 = i by omega] using hw _ hm
  · intro hm
    rcases (show u = 0 ∨ u = 1 from by omega) with rfl | rfl
    · simpa only [Nat.cast_zero,add_zero] using (hl i hm).1
    · simpa only [Nat.cast_one] using (hl i hm).2

private theorem prior {i j : ℤ} {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1)
    (ht : time i u < time j v) (hj : j ∈ live) : i ∈ live :=
  (status hu).mp (ht.trans ((status hv).mpr hj))

private theorem first (i : ℤ) (u v : ℕ) (hn : i ≠ 0) (hu : u ≤ 1) (hv : v ≤ 1) :
    time 0 v < time i u := by
  by_cases hi : i ∈ live
  · have h : ∀ i ∈ live, i ≠ 0 → time 0 1 < time i 0 ∧ time 0 1 < time i 1 := by
      decide +kernel
    have hl : time 0 v ≤ time 0 1 := by
      rcases (show v = 0 ∨ v = 1 from by omega) with rfl | rfl <;> decide
    exact hl.trans_lt (by
      rcases (show u = 0 ∨ u = 1 from by omega) with rfl | rfl
      · exact (h i hi hn).1
      · exact (h i hi hn).2)
  exact ((status hv).mpr (by decide : (0:ℤ) ∈ live)).trans_le
    (le_of_not_gt (fun h => hi ((status hu).mp h)))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 9600000 in
private theorem pairs : ∀ i ∈ live, ∀ j ∈ live,
    (time i 0 < time j 0 → time i 1 < time j 1) ∧
    (time i 0 < time j 0 → time j 0 < time (2*j-i) 0 → (2*j-i) ∈ live →
      (3*j-2*i) ∈ live ∧ time (3*j-2*i) 0 < time (2*j-i) 0) ∧
    (time i 0 < time j 1 → (2*j-i) ∉ live → (3*j-2*i) ∉ live → flag (2*j-i) = true) ∧
    (time i 1 < time j 0 → (2*j-i) ∉ live → (3*j-2*i) ∉ live → ¬flag (3*j-2*i) = true) := by
  decide +kernel

def model : Model where
  time := time
  old := fun i => i ∈ live
  mark := fun i => flag i = true
  inside := by
    intro i hi
    have h : ∀ n ∈ List.range 25, (n:ℤ)-12 ∈ live := by decide +kernel
    simpa only [show ((i+12).toNat:ℤ)-12 = i by omega] using
      h (i+12).toNat (List.mem_range.mpr (by omega))
  distinct := by
    intro i u j v hu hv hn he
    have h := Radius.fromWord_inj word (show Radius.fromWord word (2*i+u) =
      Radius.fromWord word (2*j+v) from he)
    omega
  start := first
  prior := fun _ _ _ _ => prior
  agree := fun i j hi hj => (pairs i hi j hj).1
  closed := by
    intro i j h g hc
    have hj := prior (by decide) (by decide) g hc
    have hi := prior (by decide) (by decide) h hj
    exact (pairs i hi j hj).2.1 h g hc
  send := fun i j _ hj h => (pairs i (prior (by decide) (by decide) h hj) j hj).2.2.1 h
  take := fun i j _ hj h => (pairs i (prior (by decide) (by decide) h hj) j hj).2.2.2 h

end Witness

theorem sharp : IsLeast {R : ℕ | ∃ f : Model, ∀ i : ℤ, f.old i → i.natAbs ≤ R} 60 := by
  refine ⟨⟨Witness.model,?_⟩,?_⟩
  · change ∀ i ∈ Witness.live, i.natAbs ≤ 60
    decide +kernel
  · rintro R ⟨f,h⟩
    obtain ⟨i,hi,hl⟩ := f.large
    exact hl.trans (h i hi)

end Erdos195.Pivot
