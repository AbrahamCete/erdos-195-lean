import Erdos195.GaleTag

/-! # A one-sided ratio-two obstruction using only rising fours -/

namespace Erdos195.Gale

/-- All indices are between 1 and 20. This does not ask for opposite
rays or for restrictions on the falling progressions. -/
theorem twenty (p : Ranking) (h : Function.Injective p)
    (jump : ∀ a b : ℤ, 1 ≤ a → 2*a ≤ b → b ≤ 20 → p a < p b)
    (avoid : ∀ a b c d : ℤ, 1 ≤ a → a < b → a+c = 2*b → b+d = 2*c →
      d ≤ 20 → p a < p b → p b < p c → p c < p d → False) : False := by
  have clash {a b : ℤ} (hne : a ≠ b) (bad : p a < p b → False) : p b < p a :=
    lt_of_le_of_ne (le_of_not_gt bad) (h.ne hne).symm
  have end' {a b c d : ℤ} (g : 1 ≤ a ∧ a < b ∧ a+c=2*b ∧ b+d=2*c ∧ d ≤ 20)
      (e : p a < p b) (f : p b < p c) : p d < p c :=
    clash (by omega) (avoid a b c d g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2 e f)
  have mid {a b c d : ℤ} (g : 1 ≤ a ∧ a < b ∧ a+c=2*b ∧ b+d=2*c ∧ d ≤ 20)
      (e : p a < p b) (f : p c < p d) : p c < p b :=
    clash (by omega) (fun u => avoid a b c d g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2 e u f)
  have j (a b : ℤ) (e : 1 ≤ a ∧ 2*a ≤ b ∧ b ≤ 20) := jump a b e.1 e.2.1 e.2.2
  rcases lt_or_gt_of_ne (h.ne (by decide : (8:ℤ) ≠ 13)) with q|q
  · have a : p 18 < p 13 := end' (by decide) (j 3 8 (by decide)) q
    have b : p 9 < p 5 :=
      mid (by decide) (j 1 5 (by decide)) ((j 9 18 (by decide)).trans a)
    have c : p 7 < p 5 :=
      end' (by decide) (j 1 3 (by decide)) ((j 3 9 (by decide)).trans b)
    have d : p 7 < p 4 :=
      mid (by decide) (j 1 4 (by decide)) (c.trans (j 5 10 (by decide)))
    have e : p 6 < p 5 := end' (by decide) ((j 3 7 (by decide)).trans d)
      ((j 4 9 (by decide)).trans b)
    have f : p 19 < p 14 :=
      end' (by decide) (j 4 9 (by decide)) (b.trans (j 5 14 (by decide)))
    have g : p 20 < p 14 :=
      end' (by decide) (j 2 8 (by decide)) ((j 8 19 (by decide)).trans f)
    exact avoid 2 6 10 14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (j 2 6 (by decide)) (e.trans (j 5 10 (by decide))) ((j 10 20 (by decide)).trans g)
  · have a : p 6 < p 4 :=
      mid (by decide) (j 2 4 (by decide)) ((j 6 13 (by decide)).trans q)
    have b : p 11 < p 8 :=
      end' (by decide) (j 2 5 (by decide)) ((j 5 13 (by decide)).trans q)
    exact avoid 1 6 11 16 (by decide) (by decide) (by decide) (by decide) (by decide)
      (j 1 6 (by decide)) (a.trans (j 4 11 (by decide))) (b.trans (j 8 16 (by decide)))

end Erdos195.Gale
