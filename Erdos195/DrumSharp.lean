import Erdos195.Binary
import Erdos195.DrumContract

/-!
# Sharpness without the order-type hypothesis

The residue priorities 2,4,0,1,3 (on 0,1,2,3,4) followed by
any binary order give spacing five, with turns repeating on
every line whose mesh is not divisible by five.
-/

namespace Erdos195.Drum

namespace Pentagon

def label (r : ℤ) : ℤ :=
  if r = 0 then 2 else if r = 1 then 4 else if r = 2 then 0 else if r = 3 then 1 else 3

def first (x : ℤ) := label (x%5)

def order (e : Preference) : RelationZ := fun x y =>
  first x < first y ∨ first x = first y ∧ code e x < code e y

theorem linear (e : Preference) : Line (order e) := by
  constructor
  · rintro x y (a|⟨a,b⟩) (c|⟨c,d⟩)
    · exact lt_asymm a c
    · exact a.ne c.symm
    · exact c.ne a.symm
    · exact lt_asymm b d
  · rintro x y z (a|⟨a,b⟩) (c|⟨c,d⟩)
    · exact Or.inl (lt_trans a c)
    · exact Or.inl (c ▸ a)
    · exact Or.inl (a.symm ▸ c)
    · exact Or.inr ⟨a.trans c,lt_trans b d⟩
  · intro x y h
    rcases lt_trichotomy (first x) (first y) with l|m|g
    · exact Or.inl (Or.inl l)
    · rcases lt_or_gt_of_ne ((code_injective e).ne h) with u|u
      · exact Or.inl (Or.inr ⟨m,u⟩)
      · exact Or.inr (Or.inr ⟨m.symm,u⟩)
    · exact Or.inr (Or.inl g)

def target (s : ℤ) := if s = 1 ∨ s = 4 then (3:ℤ) else 4

private theorem table (r s : ℤ) (hr : 0 ≤ r ∧ r < 5) (hs : 0 < s ∧ s < 5) :
    label ((r-s)%5) ≠ label r ∧ label r ≠ label ((r+s)%5) ∧
    ((label ((r-s)%5) < label r ↔ label r < label ((r+s)%5)) ↔ r = target s) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl|rfl|rfl|rfl|rfl <;>
    rcases (by omega : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4) with rfl|rfl|rfl|rfl <;> decide

theorem centers (e : Preference) {x d : ℤ} (hd : d ≠ 0) :
    Center (order e) x d ↔ d%5 ≠ 0 ∧ x%5 = target (d%5) := by
  have hm : first (x-d) = label ((x%5-d%5)%5) := by unfold first; rw [Int.sub_emod]
  have hp : first (x+d) = label ((x%5+d%5)%5) := by unfold first; rw [Int.add_emod]
  by_cases h : d%5 = 0
  · have a : first (x-d) = first x := by rw [hm,h]; simp [first]
    have b : first (x+d) = first x := by rw [hp,h]; simp [first]
    simp only [Center,order,a,b,lt_self_iff_false, true_and, false_or, h, ne_eq,
      not_true_eq_false, false_and, iff_false]
    intro p
    rcases lt_or_gt_of_ne ((code_injective e).ne (by omega : x-d ≠ x)) with u|u
    · have v := p.mp u
      rw [show x+d=2*x-(x-d) by omega] at v
      exact binary_no_three u v
    · have v := lt_of_not_ge (fun w => lt_asymm u (p.mpr
        (lt_of_le_of_ne w ((code_injective e).ne (by omega : x ≠ x+d)))))
      rw [show x-d=2*x-(x+d) by omega] at u
      exact binary_no_three v u
  · obtain ⟨u,v,w⟩ := table (x%5) (d%5) (by omega) (by omega)
    simp only [Center,order,hm,hp]
    simp only [first,u,v,false_and,or_false,w,h,ne_eq,
      not_false_eq_true,true_and]

theorem spaced (e : Preference) : Spaced (order e) 5 := by
  refine ⟨linear e,?_⟩
  intro x d n hd hn hm a b
  obtain ⟨h,hx⟩ := (centers e hd).mp a
  have hy := ((centers e hd).mp b).2
  rw [Int.add_emod,Int.mul_emod,hx] at hy
  rcases (by omega : n=1 ∨ n=2 ∨ n=3 ∨ n=4) with rfl|rfl|rfl|rfl <;>
    rcases (by omega : d%5=1 ∨ d%5=2 ∨ d%5=3 ∨ d%5=4) with h'|h'|h'|h' <;>
      rw [h'] at hy <;> revert hy <;> decide

theorem pulse (e : Preference) : Pulse (order e) 0 1 := by
  refine ⟨Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),Or.inl (by decide),
    Or.inl ?_,Or.inr ?_⟩ <;> rw [centers e (by decide)] <;> decide

end Pentagon

/-- Spacing five is attainable with a periodic set of unit turns,
and even with a pulse. Such an order cannot have type omega. -/
theorem sharp : ∃ R, Spaced R 5 ∧ Pulse R 0 1 ∧ ∀ x : ℤ, Center R x 1 ↔ x%5 = 3 := by
  let e : Preference := fun _ _ => 0
  refine ⟨_,Pentagon.spaced e,Pentagon.pulse e,?_⟩
  intro x
  rw [Pentagon.centers e (by decide)]
  exact and_iff_right (by decide)

end Erdos195.Drum
