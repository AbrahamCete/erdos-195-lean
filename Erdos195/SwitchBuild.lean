import Erdos195.SwitchTile

/-!
# Width nine with an arbitrary opposite demand, and the corner (10,14)

Choose the slow tile first. Its actual positive cost may be very large.
The fast tile is selected second, at a uniform negative cost. This
one-sided bound, not a simultaneous limit of finite solutions, is what
permits the induction.
-/

namespace Erdos195.Switch

def Can (n m : ℤ) := ∃ T : Tile, T.Covers n m

/-- All right widths can be produced using the same left ceiling. -/
def Uniform (n X : ℤ) := ∀ m : ℤ, 0 ≤ m → ∃ T : Tile, T.Covers n m ∧ T.Neg X

variable {n m t a f X Y D : ℤ}

theorem Can.trim (h : Can n m) {u v} (hu : u ≤ n) (hv : v ≤ m) : Can u v := by
  obtain ⟨T,ht⟩ := h
  exact ⟨T,fun x hl hr => ht x (by omega) (by omega)⟩

namespace Uniform

theorem graft (hf : f = 0 ∨ f = 1) (ht : 0 ≤ t) (hX : 0 ≤ X)
    (ht' : (n+f)/2 ≤ t) (ha : (n+1-f)/2 ≤ a) (ha' : 2*X-2*f ≤ a)
    (hF : Uniform t X) (hm : 0 ≤ m) {S : Tile} (hs : S.Covers a ((m+f)/2)) :
    ∃ T : Tile, T.Covers n m ∧ ∀ Y D, S.Neg Y → 2*X-f ≤ D → 2*Y-1+f ≤ D → T.Neg D := by
  obtain ⟨Y,hy⟩ := S.upper
  let b := max ((m+1-f)/2) (2*Y-2*f+X)
  obtain ⟨F,hp,hn⟩ := hF b (by unfold b; omega)
  have hh := Tile.joinRoot hf hX hp hn hs hy ht (by omega) ha' (fun _ => le_max_right _ _)
  exact ⟨Tile.join hf F S hh,Tile.covered hf hh hp hs ht' le_rfl ha (le_max_left _ _),
    fun _ _ g h₁ h₂ => Tile.bound hf hh hn g h₁ h₂⟩

theorem step (hf : f = 0 ∨ f = 1) (ht : 0 ≤ t) (hX : 0 ≤ X)
    (ht' : (n+f)/2 ≤ t) (ha : (n+1-f)/2 ≤ a) (ha' : 2*X-2*f ≤ a)
    (h₁ : 2*X-f ≤ D) (h₂ : 2*Y-1+f ≤ D)
    (hF : Uniform t X) (hS : Uniform a Y) : Uniform n D := by
  intro m hm
  obtain ⟨S,hs,hy⟩ := hS ((m+f)/2) (by omega)
  obtain ⟨T,hp,hb⟩ := graft hf ht hX ht' ha ha' hF hm hs
  exact ⟨T,hp,hb _ _ hy h₁ h₂⟩

theorem zero : Uniform 0 0 := by
  intro m _
  obtain ⟨h,h',_⟩ := Tile.leaf_all 0 m (.inl rfl)
  exact ⟨_,h,h'⟩

private theorem seed (m : ℤ) (hm : 0 ≤ m) :
    ∃ T : Tile, T.Covers 1 m ∧ T.Neg 1 := by
  by_cases he : m = 0
  · subst m
    obtain ⟨h,h',_⟩ := Tile.leaf_all 1 0 (.inr rfl)
    exact ⟨_,h,h'⟩
  obtain ⟨S,hs,hy⟩ := seed ((m+0)/2) (by omega)
  obtain ⟨T,hp,hb⟩ := graft (n := 1) (f := 0) (.inl rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) zero hm hs
  exact ⟨T,hp,hb _ 1 hy (by decide) (by decide)⟩
termination_by m.toNat
decreasing_by omega

theorem one : Uniform 1 1 := seed

theorem two : Uniform 2 2 := by
  apply step (f := 1) _ _ _ _ _ _ _ _ one one <;> decide

theorem three : Uniform 3 3 := by
  apply step (f := 0) _ _ _ _ _ _ _ _ one two <;> decide

theorem four : Uniform 4 4 := by
  apply step (f := 1) _ _ _ _ _ _ _ _ two two <;> decide

theorem five : Uniform 5 7 := by
  apply step (f := 0) _ _ _ _ _ _ _ _ two four <;> decide

theorem six : Uniform 6 8 := by
  apply step (f := 1) _ _ _ _ _ _ _ _ three four <;> decide

theorem seven : Uniform 7 15 := by
  apply step (f := 0) _ _ _ _ _ _ _ _ three six <;> decide

theorem eight : Uniform 8 16 := by
  apply step (f := 1) _ _ _ _ _ _ _ _ four six <;> decide

theorem nine : Uniform 9 31 := by
  apply step (f := 0) _ _ _ _ _ _ _ _ four eight <;> decide

/-- A single use needs no upper bound on the slow tile. -/
theorem lift (hf : f = 0 ∨ f = 1) (ht : 0 ≤ t) (hX : 0 ≤ X)
    (ht' : (n+f)/2 ≤ t) (ha : (n+1-f)/2 ≤ a) (ha' : 2*X-2*f ≤ a)
    (hm : 0 ≤ m) (hF : Uniform t X) (hS : Can a ((m+f)/2)) : Can n m := by
  obtain ⟨S,hs⟩ := hS
  obtain ⟨T,hp,_⟩ := graft hf ht hX ht' ha ha' hF hm hs
  exact ⟨T,hp⟩

end Uniform

/-- One positive point costs no uniform negative bound. The fast
child retains it, and the other child can stay entirely negative. -/
theorem single (n : ℤ) (hn : 0 ≤ n) : Can n 1 := by
  by_cases he : n = 0
  · subst n
    exact ⟨_,(Tile.leaf_all 0 1 (.inl rfl)).1⟩
  obtain ⟨F,hp⟩ := single (n/2) (by omega)
  obtain ⟨X,hX,hx⟩ := F.lower
  let a := max ((n+1)/2) (2*X)
  obtain ⟨hs,_,hy⟩ := Tile.leaf_all a 0 (.inr rfl)
  have hr := Tile.joinRoot (f := 0) (.inl rfl) hX hp hx hs hy (by omega)
    (by decide) (by unfold a; omega) (by omega)
  exact ⟨_,Tile.covered (.inl rfl) hr hp hs (by omega) (by decide)
    (by unfold a; omega) (by decide)⟩
termination_by n.toNat
decreasing_by omega

theorem corner : Can 10 14 := by
  have h₁ : Can 16 3 := by
    apply Uniform.lift (f := 0) _ _ _ _ _ _ _ Uniform.eight (single 32 (by decide)) <;> decide
  have h₂ : Can 12 7 := by
    apply Uniform.lift (f := 0) _ _ _ _ _ _ _ Uniform.six h₁ <;> decide
  apply Uniform.lift (f := 1) _ _ _ _ _ _ _ Uniform.five h₂ <;> decide

theorem assemble (h : Fits n m) (hn : 0 ≤ n) (hm : 0 ≤ m) : Can n m ∨ Can m n := by
  rcases h with h | h | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · obtain ⟨T,ht,_⟩ := Uniform.nine m hm
    exact .inl (Can.trim ⟨T,ht⟩ h le_rfl)
  · obtain ⟨T,ht,_⟩ := Uniform.nine n hn
    exact .inr (Can.trim ⟨T,ht⟩ h le_rfl)
  · exact .inl (corner.trim le_rfl h)
  · exact .inr (corner.trim le_rfl h)

end Erdos195.Switch
