import Erdos195.SignedFan

/-!
# No two opposite binary rails without any downward condition
-/

namespace Erdos195.SignedFan

open Ray Packets

variable {e : Preference} {S : Set ℤ} {T x y a b r j H B : ℤ}

def Core (S : Set ℤ) := ∀ z : ℤ, -144 ≤ z → z < 144 → z ∈ S

theorem Core.mirror (h : Core S) : Core (Mirror S) :=
  fun z hz hz' => h (rev z) (by unfold rev; omega) (by unfold rev; omega)

theorem mirror_twice (S : Set ℤ) : Mirror (Mirror S) = S := by
  ext x
  change rev (rev x) ∈ S ↔ _
  rw [rev_rev]

theorem F_dual (e : Preference) : Fan.F (dual e) = Fan.F e := by
  simp [Fan.F,dual]

/-- At the largest disfavoured point the two fourth terms exceed the
corresponding disfavoured maxima. Therefore one of the third terms
must be present. -/
theorem ends (h : Law e S) (hc : Core S)
    (hb : B ∈ S) (hb' : 132 ≤ B) (hB : B%2 ≠ Fan.F e)
    (hm : ∀ z ∈ S ∪ Mirror S, z%2 ≠ Fan.F e → z ≤ B)
    (ha : 132 ≤ a) (ha' : a < 144) (hap : a%2 ≠ Fan.F e) :
    2*B+a+1 ∈ S ∨ B+2*a+1 ∈ Mirror S := by
  have := Fan.F_bound e
  have hp : (rev a)%2 = Fan.F e := by unfold rev; omega
  have hw := h (rev a) (hc _ (by unfold rev; omega) (by unfold rev; omega))
    B hb (by unfold rev; omega) (by unfold rev; omega) (Fan.at_zero hp hB).1
  rcases hw with u | u | u | u
  · left
    rwa [show 2*B+a+1 = 2*B-rev a by unfold rev; ring]
  · have := hm _ (.inl u) (by omega)
    unfold rev at this; omega
  · right
    change rev (B+2*a+1) ∈ S
    rwa [show rev (B+2*a+1) = 2*rev a-B by unfold rev; ring]
  · have := hm (rev (3*rev a-2*B)) (.inr (show rev (rev (3*rev a-2*B)) ∈ S by
      rwa [rev_rev])) (by unfold rev; omega)
    unfold rev at this; omega

theorem localize (hf : S.Finite) (h : Law e S) (hc : Core S) (hB : 0 ≤ B)
    (hm : ∀ z ∈ S ∪ Mirror S, z%2 ≠ Fan.F e → z ≤ B)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : B+260 < x) (hy' : B+260 < y) :
    x%8 = y%8 := by
  have := Fan.F_bound e
  apply same_eight hf h (fun z hz hz' => hc _ (by omega) (by omega)) hB _ _ hx hy hx' hy'
  · intro z hz hzb
    exact by_contra (fun hn => not_le_of_gt hzb (hm z (.inl hz) hn))
  · intro z hz he
    have hu := hm (rev z) (.inr (show rev (rev z) ∈ S by rwa [rev_rev]))
      (by unfold rev; omega)
    unfold rev at hu; omega

theorem at_max (hf : S.Finite) (h : Law e S) (hc : Core S)
    (hb : B ∈ S) (hb' : 132 ≤ B) (hB : B%2 ≠ Fan.F e)
    (hm : ∀ z ∈ S ∪ Mirror S, z%2 ≠ Fan.F e → z ≤ B) : False := by
  have hu : ∀ z ∈ Mirror S ∪ Mirror (Mirror S), z%2 ≠ Fan.F (dual e) → z ≤ B := by
    rw [F_dual,mirror_twice,Set.union_comm]
    exact hm
  have pair (a : ℤ) (ha : 132 ≤ a) (ha' : a ≤ 140) (hap : a%2 ≠ Fan.F e) :
      ∃ z ∈ S, z = 2*B+a+1 ∨ z = 2*B+a+3 := by
    rcases ends h hc hb hb' hB hm ha (by omega) hap with u | u
    · exact ⟨_,u,.inl rfl⟩
    rcases ends h hc hb hb' hB hm (a := a+2) (by omega) (by omega) (by omega) with v | v
    · exact ⟨_,v,.inr (by omega)⟩
    have := localize (finite_mirror hf) h.mirror hc.mirror (by omega) hu u v
      (by omega) (by omega)
    omega
  have := Fan.F_bound e
  obtain ⟨x,hx,hx'⟩ := pair (133-Fan.F e) (by omega) (by omega) (by omega)
  obtain ⟨y,hy,hy'⟩ := pair (137-Fan.F e) (by omega) (by omega) (by omega)
  have := localize hf h hc (by omega) hm hx hy (by omega) (by omega)
  omega

/-- The order-independent four-way fork is incompatible with a finite
support containing [-144,144). -/
theorem obstruction (hf : S.Finite) (h : Law e S) (hc : Core S) : False := by
  have := Fan.F_bound e
  obtain ⟨B,hB,hB',hb,hm⟩ := Fan.top (W := fun z => z%2 ≠ Fan.F e)
    (hf.union (finite_mirror hf))
    (.inl (hc (133-Fan.F e) (by omega) (by omega))) (by omega)
  rcases hB with u | u
  · exact at_max hf h hc u (by omega) hB' hm
  · apply at_max (finite_mirror hf) h.mirror hc.mirror u (by omega)
    · rwa [F_dual]
    · rw [F_dual,mirror_twice,Set.union_comm]
      exact hm

end Erdos195.SignedFan

namespace Erdos195

/-- Same-ray obligations on the unvisited points, with positive
priorities `e` and negative priorities reversed. There is no rule
requiring coverage to be downward closed on either ray. -/
def Rails (p : Ranking) (n : ℕ) (e : Preference) : Prop :=
  ∀ a b, p a < p b → p b < n → n ≤ p (2*b-a) → n ≤ p (3*b-2*a) →
    (0 ≤ 2*b-a → 0 ≤ 3*b-2*a → code e (3*b-2*a) < code e (2*b-a)) ∧
    (2*b-a < 0 → 3*b-2*a < 0 → code e (2*b-a) < code e (3*b-2*a))

theorem Rails.law {p : Ranking} (hi : Function.Injective p) {n : ℕ} {e : Preference}
    (h : Rails p n e) : SignedFan.Law e {x | p x < n} := by
  intro a ha b hb hc hd he
  obtain ⟨k,s⟩ := Ray.split_exists (show a ≠ b by omega)
  by_contra hn
  simp only [Set.mem_ofPred_eq,not_or,not_lt] at hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hn
  rcases lt_or_gt_of_ne (hi.ne s.ne) with u | u
  · exact lt_asymm ((s.order_last e).mpr he) ((h a b u hb h₁ h₂).1 hc (by omega))
  · exact lt_asymm he ((s.symm.order_last e).mp ((h b a u ha h₃ h₄).2 hd (by omega)))

/-- Even a single such cut is impossible once this central window
is covered, regardless of outliers, the old order or mixed-sign tails. -/
theorem no_rails {p : Ranking} (hi : Function.Injective p) {n : ℕ}
    (hc : ∀ x : ℤ, -144 ≤ x → x < 144 → p x < n) : ¬ ∃ e, Rails p n e := by
  rintro ⟨e,h⟩
  have hf : {x | p x < n}.Finite :=
    Set.Finite.preimage (f := p) (fun _ _ _ _ he => hi he) (Set.finite_Iio n)
  exact SignedFan.obstruction hf (Rails.law hi h) hc

end Erdos195
