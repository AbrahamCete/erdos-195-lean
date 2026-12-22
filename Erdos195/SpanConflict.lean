import Erdos195.SpanGuard

/-! # The two kinds of digit conflict -/

namespace Erdos195.Span.Rapid

variable {w : Rapid} {u v u' v' y z y' z' b a l d : ℤ}

private theorem digit (h : w.Aim u v y z) (h' : w.Aim u' v' y' z')
    (ht : Tile a (2*l) (2*d)) (hj : Tile (a+2*l) (2*l) (2*d))
    (hk : Tile a (2*(2*l)) d) (hu : Split a (2*l) (-u) (-u')) :
    y%(2*d) ≠ y'%(2*d) ∧ y%d = y'%d := by
  have hh := h.left
  have hh' := h'.left
  unfold Band at hh hh'
  constructor
  · rcases hu with g|g
    · exact (h.floor.locate ht (by constructor <;> omega)).separate
        (h'.floor.locate hj (by constructor <;> omega)) ht hj le_rfl
    · exact ((h'.floor.locate ht (by constructor <;> omega)).separate
        (h.floor.locate hj (by constructor <;> omega)) ht hj le_rfl).symm
  · exact (h.floor.locate hk (by unfold Split at hu; constructor <;> omega)).same
      (h'.floor.locate hk (by unfold Split at hu; constructor <;> omega)) hk

theorem conflict (f : w.Escape u v) (f' : w.Escape u' v') (hs : 2*u+v = 2*u'+v')
    (ha : Tile a (2*l) (2*d)) (ha' : Tile (a+2*l) (2*l) (2*d))
    (h₀ : Tile a (2*(2*l)) d) (ht : Tile b l (2*(2*d))) (hb : 0 ≤ b)
    (hj : Tile (b+l) l (2*(2*d))) (hk : Tile b (2*l) (2*d))
    (hu : Split a (2*l) (-u) (-u')) (hv : Visits v b l) (hv' : Visits v' b l) : False := by
  obtain ⟨y,z,h,hc⟩ := f
  obtain ⟨y',z',h',hc'⟩ := f'
  obtain ⟨hy,hy'⟩ := digit h h' ha ha' h₀ hu
  have hz : z ≡ z' [ZMOD 2*(2*d)] := (h.roof.locate ht hv).same (h'.roof.locate ht hv') ht
  have he : (2*y-z)%(2*d) = (2*y'-z')%(2*d) :=
    (Int.ModEq.mul_left' (c := 2) (show y ≡ y' [ZMOD d] from hy')).sub
      (hz.of_dvd (dvd_mul_left _ _))
  have hn : (2*y-z)%(2*(2*d)) ≠ (2*y'-z')%(2*(2*d)) := by
    intro he'
    have hh := (show 2*y-z ≡ 2*y'-z' [ZMOD 2*(2*d)] from he').add hz
    rw [sub_add_cancel,sub_add_cancel] at hh
    exact hy (Int.ModEq.mul_left_cancel' (by decide : (2:ℤ) ≠ 0) hh)
  rcases lt_or_gt_of_ne (show w.p (2*y-z) ≠ w.p (2*y'-z') from
    fun h => hn (congrArg (· % (2*(2*d))) (w.board.inj h))) with hlt | hgt
  · exact h'.ban h hc' hs.symm ht hj hk hv' hb he hn hlt
  · exact h.ban h' hc hs ht hj hk hv hb he.symm hn.symm hgt

/-- Left rescues cannot both hold on an axis crossing either of the
two digit cuts. The line labels are written in odd units. -/
theorem clash (f : w.Escape u v) (f' : w.Escape u' v') (h : 2*u+v = 2*u'+v')
    (hh : (Split (-256) 128 (-u) (-u') ∧ 128 < v ∧ v < 192 ∧ 128 < v' ∧ v' < 192) ∨
      (Split (-192) 16 (-u) (-u') ∧ 112 < v ∧ v < 120 ∧ 112 < v' ∧ v' < 120)) :
    False := by
  rcases hh with ⟨hs,hv,hv'⟩ | ⟨hs,hv,hv'⟩
  · apply conflict (d := 16) (l := 64) (a := -256) (b := 128) f f' h
      _ _ _ _ (by decide) _ _ hs _ _
    all_goals
      constructor
      all_goals first | decide | (refine ⟨4,?_⟩; decide) | (refine ⟨5,?_⟩; decide) | (refine ⟨6,?_⟩; decide) | omega
  · apply conflict (d := 128) (l := 8) (a := -192) (b := 112) f f' h
      _ _ _ _ (by decide) _ _ hs _ _
    all_goals
      constructor
      all_goals first | decide | (refine ⟨7,?_⟩; decide) | (refine ⟨8,?_⟩; decide) | (refine ⟨9,?_⟩; decide) | omega

end Erdos195.Span.Rapid
