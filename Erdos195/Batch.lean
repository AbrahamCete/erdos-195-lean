import Erdos195.Tape

/-!
# A finite saturation with external markers

For a fixed finite collection of markers of absolute value at most M, the
positive ray needs downward closure to 2b + M at smaller finite rank, and
only to b at equal rank. The offset in the weight absorbs the extra M.
-/

namespace Erdos195.Ray

structure Saturated (e : Preference) (M K : ℕ) (F : Set ℤ) : Prop where
  finite : F.Finite
  nonneg : ∀ b ∈ F, 0 ≤ b
  smaller : ∀ b ∈ F, ∀ z, 0 ≤ z → z ≤ 2*b + M → index e K z < index e K b → z ∈ F
  equal : ∀ b ∈ F, ∀ z, 0 ≤ z → z ≤ b → index e K z = index e K b → z ∈ F

theorem finite_batch (e : Preference) (M K R : ℕ) :
    ∃ F, Saturated e M K F ∧ ∀ z : ℤ, 0 ≤ z → z.natAbs ≤ R → z ∈ F := by
  classical
  let w (b : ℤ) := 2 ^ index e K b * (b.natAbs + M)
  let W := (Finset.range (R+1)).sup (fun x => w x)
  let F := {b : ℤ | 0 ≤ b ∧ w b ≤ W}
  have hw (b : ℤ) : b.natAbs ≤ w b :=
    le_trans (Nat.le_add_right _ M) (Nat.le_mul_of_pos_left _ (by positivity))
  refine ⟨F, ⟨?_, fun _ hb => hb.1, ?_, ?_⟩, ?_⟩
  · apply (Set.finite_Icc (0:ℤ) (W:ℤ)).subset
    intro b hb
    exact ⟨hb.1, by have := (hw b).trans hb.2; omega⟩
  · intro b hb z hz hz' hi
    have hl : z.natAbs + M ≤ 2*(b.natAbs+M) := by omega
    have hr := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hi)
    rw [pow_succ] at hr
    refine ⟨hz, le_trans ?_ hb.2⟩
    calc
      w z ≤ 2 ^ index e K z * (2*(b.natAbs+M)) := Nat.mul_le_mul_left _ hl
      _ = 2 ^ index e K z * 2 * (b.natAbs+M) := (mul_assoc _ _ _).symm
      _ ≤ w b := Nat.mul_le_mul_right _ hr
  · intro b hb z hz hz' hi
    refine ⟨hz, le_trans ?_ hb.2⟩
    unfold w
    rw [hi]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro z hz hR
    have hm : z.natAbs ∈ Finset.range (R+1) := Finset.mem_range.mpr (by omega)
    have h : w (z.natAbs : ℤ) ≤ W := Finset.le_sup (f := fun x : ℕ => w x) hm
    exact ⟨hz, by rwa [Int.natAbs_of_nonneg hz] at h⟩

/-- External (negative) values are only allowed as first terms, and only
those belonging to A are active. A marker can arrive after any batch. -/
def Scope (t : Tape) (A : Set ℤ) (M : ℕ) : Prop :=
  ∀ x, t.Seen x → 0 ≤ x ∨ x ∈ A → x.natAbs ≤ M

def Reversed (t : Tape) (e : Preference) (c d : ℤ) : Prop :=
  t.p d < t.p c ∨ (¬t.Seen c ∧ code e d < code e c)

/-- An ordered triple ending on the internal ray must increase in value;
in addition its fourth point is either earlier or assigned priority. -/
structure Stable (A : Set ℤ) (t : Tape) (e : Preference) : Prop where
  down : ∀ x y, t.Seen x → 0 ≤ y → y < x → ¬t.Seen y → code e x < code e y
  pair : ∀ a b, a ∈ A → t.p a < t.p b → t.Seen b → 0 ≤ b → 0 ≤ 2*b-a →
    t.p (2*b-a) < t.p b ∨ (b < 2*b-a ∧ Reversed t e (2*b-a) (3*b-2*a))

/-- A batch may use any new high preferences which favour the active old
representatives and reverse at the end. Low preferences are unchanged. -/
structure Step (A : Set ℤ) (t u : Tape) (e : Preference) (M K : ℕ) (F : Set ℤ)
    (q z : Preference) extends Adds t u F q where
  scope : Scope t A M
  depth : 2*M < 2^K
  sat : Saturated e M K F
  low : ∀ k, k < K → q k = e k ∧ z k = e k
  flip : ∀ k, K ≤ k → ∀ r, z k r = 1 - q k r
  marked : ∀ k, K ≤ k → ∀ x y, t.Seen x → x ∈ A → Split k x y → code q x < code q y

abbrev StandardStep (A : Set ℤ) (t u : Tape) (e : Preference) (M K : ℕ) (F : Set ℤ) :=
  Step A t u e M K F (current e M K) (nextPref e M K)

theorem standard_step {A : Set ℤ} {t u : Tape} {e : Preference} {M K : ℕ} {F : Set ℤ}
    (h : Adds t u F (current e M K)) (hs : Scope t A M)
    (hd : 2*M < 2^K) (hf : Saturated e M K F) : StandardStep A t u e M K F := by
  refine ⟨h,hs,hd,hf,?_,?_,?_⟩
  · intro k hk
    constructor <;> funext r <;> simp [current, nextPref, hk]
  · intro k hk r
    simp [nextPref, not_lt.mpr hk]
  · intro k hk x y hx ha s
    exact s.central hk e (hs _ hx (.inr ha)) hd

namespace Step

variable {A : Set ℤ} {t u : Tape} {e : Preference} {M K : ℕ} {F : Set ℤ}
    {q f : Preference} (h : Step A t u e M K F q f) {b z : ℤ} {k : ℕ}

include h

theorem member (hb : u.Seen b) (hnb : ¬t.Seen b) : b ∈ F :=
  ((h.atEnd _).mp hb).resolve_left hnb

theorem prior (hb : u.Seen b) (hnb : ¬t.Seen b) (hz : z ∈ F)
    (hlt : code q z < code q b) : u.p z < u.p b := by
  by_cases ho : t.Seen z
  · rw [h.old _ ho]
    exact lt_of_lt_of_le ho (h.new _ hnb)
  · exact (h.sorted _ _ ((h.atEnd _).mpr (.inr hz)) ho hb hnb).mpr hlt

theorem low_prior (hb : u.Seen b) (hnb : ¬t.Seen b) (hz : 0 ≤ z) (hz' : z ≤ 2*b+M)
    (s : Split k z b) (hk : k < K) (hlt : code e z < code e b) : u.p z < u.p b :=
  h.prior hb hnb (h.sat.smaller b (h.member hb hnb) z hz hz' (s.index_lt hk hlt))
    ((s.congr (h.low k hk).1).mpr hlt)

theorem low_reverse (hn : ¬t.Seen b) (hz : 0 ≤ z) (hz' : z ≤ 2*b+M)
    (s : Split k z b) (hk : k < K) (hlt : code e z < code e b) :
    Reversed u f b z := by
  by_cases hb : u.Seen b
  · exact .inl (h.low_prior hb hn hz hz' s hk hlt)
  · exact .inr ⟨hb, (s.congr (h.low k hk).2).mpr hlt⟩

theorem near {x y : ℤ} (hx : x.natAbs ≤ M) (hy : y.natAbs ≤ M)
    (s : Split k x y) : k < K :=
  s.low (lt_of_le_of_lt (by omega) h.depth)

end Step
end Erdos195.Ray
