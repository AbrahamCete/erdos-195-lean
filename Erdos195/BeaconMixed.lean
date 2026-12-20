import Erdos195.BeaconSelect
import Erdos195.BeaconTriple

/-! # Two centre parities in one temporal direction at a common node -/

namespace Erdos195.Beacon

variable {p : Ranking} {x y i j : ℤ}

theorem Select.safe (h : Select p i j) (hp : Function.Injective p)
    (he : i ≠ j)
    (hx : x%2=i) (hy : y%2≠i) (lt : x < y) : Safe p x y := by
  constructor
  · intro hm
    rcases lt_or_gt_of_ne (hp.ne (show 2*y-x ≠ y by omega)) with ht|ht
    · exact ht
    · exact False.elim (hy ((h x y (by omega) hm ht).1 lt))
  · intro hm
    rcases lt_or_gt_of_ne (hp.ne (show 2*x-y ≠ x by omega)) with ht|ht
    · exact ht
    · have := (h y x (by omega) hm ht).2 lt
      omega

theorem no_choice (hp : Function.Injective p) : ¬AtNodes Choice p := by
  intro h
  obtain ⟨k,r,hk⟩ := separate hp (V := 1) (R := 4) le_rfl le_rfl
  have sub : AtNodes Choice (zoom p k r) := by
    intro l b
    rw [show zoom (zoom p k r) l b = zoom p (k+l) (2^k*b+r) by
      funext a; unfold zoom; congr 1; ring]
    exact h _ _
  obtain ⟨a,b,ha,_,t⟩ := sub.root
  have inj := zoom_inj hp k r
  have ne : a ≠ b := fun he => no_same inj sub ha (he.symm ▸ t)
  obtain ⟨_,_,lt,hx,hy,_,hn⟩ := hk a ha
  exact hn (t.safe inj ne hx hy lt)

/-- An ordered triple described by first and middle point. -/
def Arm (p : Ranking) (x y : ℤ) := x%2 ≠ y%2 ∧ p x < p y ∧ p y < p (2*y-x)

theorem mixed (hp : Function.Injective p) :
    ∃ (k : ℕ) (r a b c e : ℤ),
      Arm (zoom p k r) a b ∧ Arm (zoom p k r) c e ∧ b%2 ≠ e%2 ∧
        ((a < b ∧ c < e) ∨ (b < a ∧ e < c)) := by
  by_contra! h
  apply no_choice hp
  intro k r
  let q := zoom p k r
  have general (P : ℤ → ℤ → Prop)
      (g : ∀ a b c e, P a b → P c e → (a < b ∧ c < e) ∨ (b < a ∧ e < c)) :
      ∃ i : ℤ, (0 ≤ i ∧ i < 2) ∧ ∀ a b, Arm q a b → P a b → b%2=i := by
    by_cases he : ∃ a b, Arm q a b ∧ P a b
    · obtain ⟨x,y,hx,hy⟩ := he
      refine ⟨y%2,⟨by omega,by omega⟩,?_⟩
      intro a b ha hb
      by_contra hn
      have hh := h k r a b x y ha hx hn
      have := g a b x y hb hy
      omega
    · exact ⟨0,by decide,fun a b ha hb => False.elim (he ⟨a,b,ha,hb⟩)⟩
  obtain ⟨a,ha,f⟩ := general (· < ·) (fun _ _ _ _ u v => .inl ⟨u,v⟩)
  obtain ⟨b,hb,g⟩ := general (· > ·) (fun _ _ _ _ u v => .inr ⟨u,v⟩)
  exact ⟨a,b,ha,hb,fun _ _ e u v => ⟨f _ _ ⟨e,u,v⟩,g _ _ ⟨e,u,v⟩⟩⟩

end Erdos195.Beacon
