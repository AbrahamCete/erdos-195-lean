import Erdos195.RayLimit

/-!
# Localizing every residual progression

A positive second point cannot arrive in a later paired stage than
the first. A delayed binary comparison would be executed by the very
next right batch, since both of its arguments are then inside the target.
-/

namespace Erdos195.Ray.Chain

variable {T : ℕ} {g : ℕ → ℕ} (c : Chain T g)

theorem reflects {i : ℕ} {a b : ℤ} (hb : (c.s i).t.Seen b) (h : c.rank a < c.rank b) :
    (c.s i).t.Seen a ∧ (c.s i).t.p a < (c.s i).t.p b := by
  let j := i + a.natAbs
  have g' := (c.later (show i ≤ j+1 by unfold j; omega)).1
  rw [c.fixed (c.covers j a (by unfold j; omega)), c.fixed (g'.seen hb)] at h
  exact g'.earlier hb h

theorem entry {i : ℕ} {x : ℤ} (h : ¬(c.s i).t.Seen x) :
    ∃ j, i ≤ j ∧ ¬(c.s j).t.Seen x ∧ (c.s (j+1)).t.Seen x := by
  classical
  have hx : ∃ k, (c.s k).t.Seen x := ⟨_,c.covers _ _ le_rfl⟩
  have ht := Nat.find_spec hx
  have hi : i < Nat.find hx := by
    by_contra! hle
    exact h ((c.later hle).1.seen ht)
  refine ⟨Nat.find hx - 1,by omega,Nat.find_min hx (by omega),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hx)]

theorem no_delay {j : ℕ} {a b : ℤ} (ha : a < 0) (hoa : (c.s j).t.Seen a)
    (hb : 0 ≤ b) (hsb : (c.s (j+1)).t.Seen b) (hnb : ¬(c.s j).t.Seen b)
    (h₁ : c.rank a < c.rank b) (h₂ : c.rank b < c.rank (2*b-a))
    (h₃ : c.rank (2*b-a) < c.rank (3*b-2*a)) : False := by
  have hsa := (c.grows j).seen hoa
  have h := (c.stage j).delay a b ha hoa hb hsb hnb (c.reflects hsb h₁).2
  have hnc : ¬(c.s (j+1)).t.Seen (2*b-a) := by
    intro hc
    have hu := (c.reflects hc h₂).2
    have hd := (h.resolve_left (not_lt.mpr hu.le)).resolve_right (fun hh => hh.1 hc)
    have hsd : (c.s (j+1)).t.Seen (3*b-2*a) := hd.trans hc
    exact lt_asymm hd (c.reflects hsd h₃).2
  have hnd : ¬(c.s (j+1)).t.Seen (3*b-2*a) := fun hsd => hnc (c.reflects hsd h₃).1
  have hd := (h.resolve_left (fun ht => hnc (ht.trans hsb))).resolve_left
    (fun ht => hnd (ht.trans_le ((c.s (j+1)).t.bound _)))
  have hma := (c.s (j+1)).bound _ hsa
  have hmb := (c.s (j+1)).bound _ hsb
  have hs := c.stage (j+1)
  have hc : (2*b-a).natAbs ≤ 4 * lower T g (j+1) (c.s (j+1)) := by unfold lower upper; omega
  have hq : (3*b-2*a).natAbs ≤ 4 * lower T g (j+1) (c.s (j+1)) := by unfold lower upper; omega
  exact lt_asymm (hs.order _ _ (by omega) (by omega) hq hc hnd hnc hd.2)
    (c.reflects (hs.cover _ hq) h₃).2

/-- All three magnitudes fall into the very same band. One middle
term can be near zero, but they cannot both be small. -/
theorem locate {n : ℕ} (hs : Seed (c.s 0).t n) {a b : ℤ}
    (h₁ : c.rank a < c.rank b) (h₂ : c.rank b < c.rank (2*b-a))
    (h₃ : c.rank (2*b-a) < c.rank (3*b-2*a)) :
    a < 0 ∧ 0 ≤ 2*b-a ∧ ∃ i,
      4*(c.L i:ℤ) < -a ∧ -a ≤ c.U i ∧
      2*(c.L i:ℤ) < b-a ∧ b-a ≤ c.U i ∧
      (c.L i:ℤ) < 3*b-2*a ∧ 3*b-2*a ≤ c.U i := by
  obtain ⟨hn,hc⟩ := c.restrict (i := 0) h₁ h₂ h₃
  have ha : a < 0 := lt_of_not_ge (fun h => hn ((c.s 0).watch.active a h))
  obtain ⟨i,_,hna,hsa⟩ := c.entry (i := 0) (x := a) (fun h => ha.not_ge (hs.nonneg h))
  have hl : 4*c.L i < a.natAbs := by
    by_contra! h
    exact (c.restrict (i := i+1) h₁ h₂ h₃).1 (c.sets i (.inr ⟨ha,h,hna⟩))
  have hma := (c.s (i+1)).bound _ hsa
  have hmb : b ≤ ((c.s (i+1)).B:ℤ) := by
    by_contra! h
    have hnb : ¬(c.s (i+1)).t.Seen b := fun he => by
      have := (c.s (i+1)).bound _ he
      omega
    obtain ⟨j,hj,hnb',hsb⟩ := c.entry hnb
    exact c.no_delay ha ((c.later hj).1.seen hsa) (by omega) hsb hnb' h₁ h₂ h₃
  refine ⟨ha,hc,i,?_⟩
  unfold U upper
  omega

end Erdos195.Ray.Chain
