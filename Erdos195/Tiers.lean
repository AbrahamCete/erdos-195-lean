import Erdos195.Gate

/-!
# Four tiers within a terminal cell

An ordinary bit comparison is used on even tiers and its reverse on
odd tiers. Labels 8 and 9 refer to the unprocessed positive and
negative tails. Their relative order is never used.
-/

namespace Erdos195.Thin

def tier (v : ℕ) (x : ℤ) : ℕ :=
  if x < 0 then 9 else if x ≤ 5*(v:ℤ) then 2 else if x ≤ 9*(v:ℤ) then 3
  else if x ≤ 13*(v:ℤ) then 0 else if x ≤ 19*(v:ℤ) then 1 else 8

theorem tier_here {v : ℕ} {x : ℤ} (hx : 0 ≤ x) (hu : x ≤ 19*(v:ℤ)) :
    tier v x ≤ 3 := by unfold tier; split_ifs <;> omega

theorem tier_neg {v : ℕ} {x : ℤ} (hx : x < 0) : tier v x = 9 := by
  simp [tier,hx]

theorem tier_pos {v : ℕ} {x : ℤ} (hx : 19*(v:ℤ) < x) : tier v x = 8 := by
  unfold tier
  split_ifs <;> omega

private def Zone (v : ℕ) (x : ℤ) (t : ℕ) :=
  (t=0 ∧ 9*(v:ℤ) < x ∧ x ≤ 13*(v:ℤ)) ∨
  (t=1 ∧ 13*(v:ℤ) < x ∧ x ≤ 19*(v:ℤ)) ∨
  (t=2 ∧ 0 ≤ x ∧ x ≤ 5*(v:ℤ)) ∨
  (t=3 ∧ 5*(v:ℤ) < x ∧ x ≤ 9*(v:ℤ)) ∨
  (t=8 ∧ 19*(v:ℤ) < x) ∨ (t=9 ∧ x < 0)

private theorem zones (v : ℕ) (x : ℤ) : Zone v x (tier v x) := by
  unfold Zone tier
  split_ifs <;> omega

/-- Spin zero means that the unmodified bit preference orders x before y. -/
def Edge (v s : ℕ) (x y : ℤ) :=
  tier v x < tier v y ∨ (tier v x = tier v y ∧ tier v x % 2 = s)

def Escape (v s : ℕ) (a b : ℤ) :=
  9*(v:ℤ) < a ∧ 2*v < (b-a).natAbs ∧
  ((3*b-2*a < -3*(v:ℤ) ∧ s = 1) ∨ (19*(v:ℤ) < 3*b-2*a ∧ s = 0))

set_option maxHeartbeats 6000000 in
theorem escape {v s : ℕ} {a b : ℤ} (hs : s ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 19*(v:ℤ)) (hb : 0 ≤ b) (hb' : b ≤ 19*(v:ℤ))
    (h₁ : Edge v s a b) (h₂ : Edge v (1-s) b (2*b-a))
    (h₃ : Edge v s (2*b-a) (3*b-2*a)) : Escape v s a b := by
  have := zones v a
  have := zones v b
  have := zones v (2*b-a)
  have := zones v (3*b-2*a)
  unfold Zone Edge at *
  unfold Escape
  omega

end Erdos195.Thin
