import Erdos195.CornerClean

/-!
# Exact diagonal threshold, with matching three-free rows below it
-/

namespace Erdos195.Corner

open Direction

/-- All three rows are free of triples in *both* directions. -/
def Perfect (R : RelationZ) (t s : ℤ) := Stage R t s s ∧ Clean R 0 t ∧
  Clean R (-t-s) 0 ∧ Clean R t (2*t+s)

variable {R : RelationZ} {t s : ℤ}

theorem Perfect.not_inward (h : Perfect R t s) : ¬∃ a d, Inward R t s a d := by
  rintro ⟨a,d,ha,hd,hu,hi,hj⟩
  exact h.2.2.2 _ _ _ (by omega) hu ha (by omega) (by omega) hi hj

/-- The order itself is independent of the excess s up to the threshold. -/
theorem sharp_lower (ht : 8 ≤ t) (hs : s < excess t) : Perfect (Build.order t) t s := by
  have he : s ≤ 8-2*(t%2) := by unfold excess at hs; omega
  exact ⟨(Build.stage ht (s := 8-2*(t%2)) rfl).crop he he,Build.clean ht (by omega)⟩

/-- The first forbidden common excess is seven at odd t and nine at
even t. Above threshold only the last wing, in only one orientation,
needs to be assumed clean. Below it even all three rows can be clean. -/
theorem sharp (ht : 1000*buffer ≤ t) (s : ℤ) :
    (∃ R, Stage R t s s ∧ ¬∃ a d, Inward R t s a d) ↔ s < excess t := by
  constructor
  · rintro ⟨R,h,hn⟩
    by_contra! hs
    obtain ⟨a,d,ha,hd,hu,hi,hj⟩ := h.sharp_upper ht hs hs
    exact hn ⟨a,d,ha,hd,by omega,hi,hj⟩
  · intro hs
    have hh := buffer_large
    have h := sharp_lower (by omega : 8 ≤ t) hs
    exact ⟨_,h.1,h.not_inward⟩

theorem perfect_iff (ht : 1000*buffer ≤ t) (s : ℤ) :
    (∃ R, Perfect R t s) ↔ s < excess t := by
  have hh := buffer_large
  exact ⟨fun ⟨R,h⟩ => (sharp ht s).mp ⟨R,h.1,h.not_inward⟩,
    fun hs => ⟨_,sharp_lower (by omega) hs⟩⟩

end Erdos195.Corner
