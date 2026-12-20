import Erdos195.ArmFrame

/-!
# The matching order

On either parity there are four layers E, X, F, N, in this order.
E is the central interval minus X, F the outermost part, N the rest.
The two parities have different left cutoffs. The eight layers are
interleaved, with binary order alternating between layers of one bit.
-/

namespace Erdos195.Arm.Build

/-- Layer number within a parity. -/
def layer (t b m x : ℤ) : ℤ :=
  if -b ≤ x ∧ x < 0 then 1
  else if -m < x ∧ x < t then 0
  else if x ≤ -2*m+b ∨ 2*t ≤ x then 2 else 3

/-- Interleave the four layers of the two parities. -/
def slot (fast : Bool) (l : ℤ) : ℤ :=
  if fast then (if l < 2 then 1+l else 2+l)
  else if l < 2 then 3*l else 4+l

def cutoff (t j x : ℤ) := if x%2 = j then gate t j else 2*t+1

def level (t b j x : ℤ) := layer t b (cutoff t j x) x

def row (t b j x : ℤ) := slot (decide (x%2 = j)) (level t b j x)

/-- A binary order putting s first. -/
def anchor (s : ℤ) : Preference := fun k _ => s / 2^k

def cmp (s l a c : ℤ) : Prop :=
  if l%2 = 0 then code (anchor s) a < code (anchor s) c
  else code (anchor s) c < code (anchor s) a

def order (t b j : ℤ) : RelationZ := fun a c => row t b j a < row t b j c ∨
  row t b j a = row t b j c ∧ cmp (gate t j-2*b) (level t b j a) a c

variable {t b m j a c d s i l : ℤ}

theorem layer_range (t b m x : ℤ) : 0 ≤ layer t b m x ∧ layer t b m x ≤ 3 := by
  unfold layer; split_ifs <;> omega

theorem level_range (t b j x : ℤ) : 0 ≤ level t b j x ∧ level t b j x ≤ 3 :=
  layer_range _ _ _ _

theorem row_cases (t b j x : ℤ) :
    (x%2 = j ∧ ((level t b j x < 2 ∧ row t b j x = 1+level t b j x) ∨
      (2 ≤ level t b j x ∧ row t b j x = 2+level t b j x))) ∨
    (x%2 ≠ j ∧ ((level t b j x < 2 ∧ row t b j x = 3*level t b j x) ∨
      (2 ≤ level t b j x ∧ row t b j x = 4+level t b j x))) := by
  by_cases e : x%2 = j
  · left; refine ⟨e,?_⟩
    simp [row,slot,e]; omega
  · right; refine ⟨e,?_⟩
    simp [row,slot,e]; omega

theorem same_level (e : row t b j a = row t b j c) : level t b j a = level t b j c := by
  have := row_cases t b j a
  have := row_cases t b j c
  have := level_range t b j a
  have := level_range t b j c
  omega

private theorem cmp_line (s l : ℤ) : Line (cmp s l) := by
  unfold cmp
  by_cases e : l%2 = 0
  · simp only [e,↓reduceIte]
    exact ⟨fun h => lt_asymm h,fun h k => h.trans k,
      fun h => lt_or_gt_of_ne ((code_injective (anchor s)).ne h)⟩
  · simp only [e,↓reduceIte]
    exact ⟨fun h => lt_asymm h,fun h k => k.trans h,
      fun h => lt_or_gt_of_ne ((code_injective (anchor s)).ne h.symm)⟩

theorem line (t b j : ℤ) : Line (order t b j) := by
  refine ⟨?_,?_,?_⟩
  · rintro x y (p|⟨p,h⟩) (q|⟨q,k⟩) <;> try omega
    rw [← same_level p] at k
    exact (cmp_line _ _).asymm h k
  · rintro x y z (p|⟨p,h⟩) (q|⟨q,k⟩) <;> try exact .inl (by omega)
    rw [← same_level p] at k
    exact .inr ⟨p.trans q,(cmp_line _ _).trans h k⟩
  · intro x y he
    rcases lt_trichotomy (row t b j x) (row t b j y) with h|h|h
    · exact .inl (.inl h)
    · rcases (cmp_line (gate t j-2*b) (level t b j x)).total he with r|r
      · exact .inl (.inr ⟨h,r⟩)
      · exact .inr (.inr ⟨h.symm,by rwa [← same_level h]⟩)
    · exact .inr (.inl h)

theorem mono (h : order t b j a c) : row t b j a ≤ row t b j c :=
  h.elim le_of_lt (fun p => p.1.le)

theorem levels (h : order t b j a c) (e : a%2 = c%2) : level t b j a ≤ level t b j c := by
  have := mono h
  have := row_cases t b j a
  have := row_cases t b j c
  omega

theorem same (h : order t b j a c) (e : a%2 = c%2)
    (f : level t b j a = level t b j c) : cmp (gate t j-2*b) (level t b j a) a c := by
  have eq : row t b j a = row t b j c := by unfold row; rw [f,e]
  exact (h.resolve_left (by omega)).2

theorem first (h : cmp s 0 a s) : False := by
  change code (anchor s) a < code (anchor s) s at h
  obtain ⟨i,_,g⟩ := h
  change key (anchor s) a i < key (anchor s) s i at g
  rw [show key (anchor s) s i = false by simp [key,anchor]] at g
  cases hq : key (anchor s) a i <;> rw [hq] at g <;> contradiction

theorem clean {x y z : ℤ} (h : cmp s l x y) (k : cmp s l y z)
    (e : z = 2*y-x) : False := by
  unfold cmp at *
  split at h <;> rename_i hl <;> simp only [hl,↓reduceIte] at k
  · exact binary_no_three h (by rwa [← e])
  · exact binary_no_three k (by rwa [show 2*y-z = x by omega])

/-- First and last comparisons of a four-term progression cannot be
oppositely oriented in a single binary order. -/
theorem clash {x y z w : ℤ} (h : cmp s i x y) (k : cmp s l z w)
    (e : z = 2*y-x) (f : w = 2*z-y) (r : i%2 ≠ l%2) : False := by
  have n : x ≠ y := fun he => (cmp_line _ _).asymm h (by simpa only [he] using h)
  have q : cmp s i w z := by
    unfold cmp at *
    split_ifs at * <;> first | assumption | omega
  rcases (cmp_line s i).total (by omega : y ≠ z) with p|p
  · exact clean h p e
  · exact clean q p (by omega)

end Erdos195.Arm.Build
