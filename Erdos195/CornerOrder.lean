import Erdos195.CornerLift
import Erdos195.CornerExcess

/-!
# An order for the converse

The middle spatial block uses a reversed binary order. Both wings
use the same unreversed order, but swap every adjacent *forward*
pair of spatial gap greater than the middle block length.
-/

namespace Erdos195.Corner

def Clean (R : RelationZ) (L H : ℤ) := ∀ a b c : ℤ,
  L ≤ a → a < H → L ≤ c → c < H → c = 2*b-a → R a b → R b c → False

namespace Build

def wing (t : ℤ) : RelationZ := Reorder (pref t)
  (fun x y => t < y-x ∧ Neighbours (pref t) x y)

def block (t x : ℤ) : ℤ := if x < 0 then 1 else if x < t then 0 else 2

def row (t i : ℤ) : RelationZ := fun a b =>
  if i = 0 then code (pref t) b < code (pref t) a else wing t a b

def order (t : ℤ) : RelationZ := fun a b => block t a < block t b ∨
  block t a = block t b ∧ row t (block t a) a b

variable {a b c t i : ℤ}

private theorem linear (t i : ℤ) : Line (row t i) := by
  by_cases e : i = 0
  · subst i
    exact ⟨fun h => lt_asymm h,fun h k => k.trans h,
      fun h => lt_or_gt_of_ne ((code_injective (pref t)).ne h.symm)⟩
  · unfold row; simp only [e,↓reduceIte]
    exact reorder_line (fun _ _ h => h.2)

theorem line (t : ℤ) : Line (order t) := by
  refine ⟨?_,?_,?_⟩
  · rintro x y (p|⟨p,h⟩) (q|⟨q,k⟩) <;> try omega
    rw [← p] at k
    exact (linear _ _).asymm h k
  · rintro x y z (p|⟨p,h⟩) (q|⟨q,k⟩) <;> try exact .inl (by omega)
    rw [← p] at k
    exact .inr ⟨p.trans q,(linear _ _).trans h k⟩
  · intro x y he
    rcases lt_trichotomy (block t x) (block t y) with h|h|h
    · exact .inl (.inl h)
    · rcases (linear t (block t x)).total he with r|r
      · exact .inl (.inr ⟨h,r⟩)
      · exact .inr (.inr ⟨h.symm,by rwa [← h]⟩)
    · exact .inr (.inl h)

theorem same (h : order t a b) (he : block t a = block t b) : row t (block t a) a b :=
  (h.resolve_left (by omega)).2

theorem mono (h : order t a b) : block t a ≤ block t b :=
  h.elim le_of_lt (fun p => p.1.le)

theorem middle (h : order t a b) (ha : block t a = 0) (hb : block t b = 0) :
    code (pref t) b < code (pref t) a := by
  simpa [row,ha] using same h (ha.trans hb.symm)

theorem side (h : order t a b) (he : block t a = block t b) (ha : block t a ≠ 0) :
    wing t a b := by simpa [row,ha] using same h he

theorem short (h : wing t a b) (hd : a-b ≤ t) :
    code (pref t) a < code (pref t) b := by
  rcases h with h|h
  · exact h.1
  · exact (not_lt_of_ge hd h.1).elim

theorem normal (h : wing t a b) (ht : 0 ≤ t) (hd : t < b-a) :
    code (pref t) a < code (pref t) b ∧ ¬Neighbours (pref t) a b := by
  rcases h with h|h
  · exact ⟨h.1,fun hn => h.2 ⟨hd,hn⟩⟩
  · have := h.1; omega

theorem cases_block (x t : ℤ) :
    (block t x = 0 ∧ 0 ≤ x ∧ x < t) ∨ (block t x = 1 ∧ x < 0) ∨
    (block t x = 2 ∧ t ≤ x ∧ 0 ≤ x) := by unfold block; split_ifs <;> omega

theorem row_clean (h : order t a b) (k : order t b c)
    (he : block t a = block t b) (hf : block t b = block t c)
    (hc : c = 2*b-a) (hd : a-b ≤ t) : False := by
  by_cases e : block t a = 0
  · have h₀ := middle h e (by omega)
    have h₁ := middle k (by omega) (by omega)
    exact binary_no_three h₁ (by rwa [show 2*b-c = a by omega])
  · have h₀ := short (side h he e) hd
    have h₁ := short (side k hf (by omega)) (by omega)
    exact binary_no_three h₀ (by rwa [← hc])

end Build
end Erdos195.Corner
