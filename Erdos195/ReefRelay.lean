import Erdos195.ReefPassage

/-! # A comparison relay with only two free digits per block -/

namespace Erdos195.Reef
open Direction Flare

variable {N : ℕ} {a : Guide N} {v : Beam a} {p : Ranking} {x f r y W : ℤ}

/-- Geometry needed to recurse. The hypotheses can impose either a
relative height test or an absolute bound on the physical step. -/
structure Route {N : ℕ} (a : Guide N) (p : Ranking) where
  safe : Beam a → ℤ → Prop
  close : Beam a → ℤ → ℤ → Prop
  inj : Function.Injective p
  band : ∀ {v : Beam a} {x H}, safe v x → 0 < H → H ≤ wide N →
    Corridor (Earlier (v.q p)) x H
  under : ∀ {v : Beam a} {f x r y i} (d : Landing v x f r), safe v x → close v x y →
    reach N*reach N < y-x → 0 ≤ i → safe d.w i
  inside : ∀ {v : Beam a} {f x r y i j} (d : Landing v x f r), close v x y →
    0 ≤ i → d.b+d.q*j ≤ y → close d.w i j

def Quiet.route (h : Quiet p a W) : Route a p where
  safe v := v.Safe W
  close v := v.Close
  inj := h.inj
  band := fun {v} => v.band h
  under d := fun hs hc hy => d.under hs hc hy
  inside d := fun hc hi hj => d.inside hc hi hj

namespace Route

private theorem connect (d : Landing v x f r) (h : Route a p) (hs : h.safe v x)
    (hc : h.close v x y) (hy : reach N*reach N < y-x)
    (move : ∀ i j, h.safe d.w i → h.close d.w i j → i < j → j-i < y-x → i%2 ≠ j%2 →
      d.w.q p i < d.w.q p (i+1) → d.w.q p (j-2) < d.w.q p j → d.w.q p i < d.w.q p j) :
    Connect (v.q p) x y (wide N) f r := by
  intro hl left right
  obtain ⟨i,j,hi,hij,hp,hu,hv,ht,h₁,h₂⟩ := d.passage
    (h.band (h.under d hs hc hy le_rfl) (by have := wide_big N;omega) le_rfl)
    (by linarith [d.upper,width N]) hl
  have he := move i j (h.under d hs hc hy hi) (h.inside d hc hi ht.le) hij
    (d.shorter hi hij ht.le) hp h₁ h₂
  unfold Beam.q at he
  rw [d.atPoint,d.atPoint] at he
  have hx : x < d.b+d.q*i :=
    d.left.trans_le (le_add_of_nonneg_right (mul_nonneg (by have := d.pos;omega) hi))
  exact lt_trans (left _ hx hu (d.residue i)) (lt_trans he (right _ hv ht (d.residue j)))

/-- Once aligned, every transfer is by exactly one block of N digits.
The guide can redirect all but the first two. -/
theorem relay {v : Beam a} {x y : ℤ} (h : Route a p) (hk : N ∣ v.k) (hs : h.safe v x)
    (hc : h.close v x y) (hxy : x < y) (hp : x%2 ≠ y%2)
    (hr : v.q p x < v.q p (x+1)) (hw : v.q p (y-2) < v.q p y) :
    v.q p x < v.q p y := by
  have w := h.band hs (show 0 < wide N by have := wide_big N;omega) le_rfl
  by_cases hy : y-x ≤ reach N*reach N
  · exact w.arriving (n := 2*N+100) le_rfl hxy hy hp (by decide : (0:ℤ) < 2)
      (by decide) (by change 2*2*reach N ≤ 2^33*reach N
                      have : 0 < reach N := by unfold reach;positivity
                      omega) hr hw
  obtain ⟨d,hd⟩ := v.later hk x (y-2)
  have he := connect d h hs hc (lt_of_not_ge hy) fun _ _ h₁ h₂ h₃ _ h₅ h₆ h₇ =>
    relay h hd h₁ h₂ h₃ h₅ h₆ h₇
  exact he.arriving w le_rfl hxy hp (by decide : (0:ℤ) < 2)
    (by decide) (by have := wide_big N;omega) hr hw
termination_by (y-x).toNat
decreasing_by omega

theorem entry (h : Route a p) (hz : v.z=1) (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    (hs : h.safe v x) (hc : h.close v x y) (hy : reach N*reach N < y-x)
    (r : ℤ) (hf : 1 < f) (hu : f ≤ 2^33) : Connect (v.q p) x y (wide N) f r := by
  obtain ⟨d,hd⟩ := v.first hz ht x r hf hu
  exact connect d h hs hc hy fun _ _ h₁ h₂ h₃ _ h₅ h₆ h₇ =>
    relay h hd h₁ h₂ h₃ h₅ h₆ h₇

end Route

theorem relay {v : Beam a} {x y : ℤ} (h : Quiet p a W) (hk : N ∣ v.k) (hs : v.Safe W x)
    (hc : v.Close x y) (hxy : x < y) (hp : x%2 ≠ y%2)
    (hr : v.q p x < v.q p (x+1)) (hw : v.q p (y-2) < v.q p y) :
    v.q p x < v.q p y :=
  h.route.relay hk hs hc hxy hp hr hw

theorem entry (h : Quiet p a W) (hz : v.z=1) (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    (hs : v.Safe W x) (hc : v.Close x y) (hy : reach N*reach N < y-x)
    (r : ℤ) (hf : 1 < f) (hu : f ≤ 2^33) : Connect (v.q p) x y (wide N) f r :=
  h.route.entry hz ht hs hc hy r hf hu

end Erdos195.Reef
