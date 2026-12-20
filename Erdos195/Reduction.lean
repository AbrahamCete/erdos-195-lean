import Erdos195.Chain
import Erdos195.Bounds

/-!
# Reduction to finite one-ray packets

The only hypothesis of `three_of_packets` is one finite witness at
each prescribed coverage, with no bound on its size, no requirement to
extend previous witnesses and no marker conditions.
-/

namespace Erdos195
namespace Packets.Chain

open Island Ray Thin

variable (p : Packets.Chain) {i : ℕ} {a b c d x y : ℤ}

noncomputable def orderKey (x : ℤ) : Lex (ℕ × ℕ) :=
  toLex (p.stage x,(p.D (p.stage x)).r (orient (p.stage x) x))

theorem key_inj : Function.Injective p.orderKey := by
  intro x y he
  unfold orderKey at he
  obtain ⟨hs,hr⟩ := Prod.mk.inj (toLex.injective he)
  have hx := p.fits x
  rw [hs] at hr hx
  simpa using congrArg (orient (p.stage y)) ((p.D (p.stage y)).inj hx (p.fits y) hr)

theorem mono (h : p.orderKey x < p.orderKey y) : p.stage x ≤ p.stage y := by
  unfold orderKey at h
  rcases Prod.Lex.lt_iff.mp h with h | h
  · exact h.le
  · exact h.1.le

theorem finite_lower (x : ℤ) : {y | p.orderKey y < p.orderKey x}.Finite := by
  let R := p.K (p.stage x+1)
  apply (Set.finite_Icc (-(R:ℤ)) R).subset
  intro y hy
  have := p.small_next (x := y) rfl
  have := p.inc.monotone (Nat.add_le_add_right (p.mono hy) 1)
  apply Set.mem_Icc.mpr
  unfold R
  omega

def Before (i : ℕ) (x y : ℤ) := p.orderKey (orient i x) < p.orderKey (orient i y)

theorem before_ne (h : p.Before i x y) : x ≠ y := by
  rintro rfl
  exact lt_irrefl _ h

theorem visits (h : p.Before i x y) : p.visit i x ≤ p.visit i y := p.mono h

theorem local_lt (h : p.Before i x y) (hx : p.visit i x = i) (hy : p.visit i y = i) :
    (p.D i).r x < (p.D i).r y := by
  unfold Before orderKey at h
  unfold visit at hx hy
  rw [hx,hy,orient_twice,orient_twice,Prod.Lex.lt_iff] at h
  simpa using h

/-- On the two small tails the actual order realizes all comparisons
needed to implement the trial order of the current packet. -/
theorem tails (h : p.Before i c d) (hf : i < p.visit i c)
    (hc : p.Near i c) (hd : p.Near i d) (ht : Tail (p.D i).e c d) : False := by
  have hg := hf.trans_le (p.visits h)
  obtain ⟨k,s⟩ := split_exists (p.before_ne h)
  have hk := p.shallow s hc hd
  rcases ht with ⟨hn,hn',he⟩ | ⟨hp,hn⟩ | ⟨hp,hp',he⟩
  · have hr (z : ℤ) : orient (i+1) (rev z) = orient i z := by
      rw [orient_succ]
      unfold orient
      split <;> simp
    have h₁ : p.visit (i+1) (rev c) = i+1 := by
      unfold visit
      rw [hr]
      exact p.negative hf hc hn
    have h₂ : p.visit (i+1) (rev d) = i+1 := by
      unfold visit
      rw [hr]
      exact p.negative hg hd hn'
    have hb : p.Before (i+1) (rev c) (rev d) := by
      unfold Before
      rwa [hr,hr]
    exact lt_asymm (p.local_lt hb h₁ h₂)
      ((p.align i).sorted hk (p.here h₂) (p.here h₁) s.mirror.symm (s.dual_lt he))
  · have := p.positive hf hc hp
    have := p.negative hg hd hn
    have := p.visits h
    omega
  · have h₁ : p.visit (i+2) c = i+2 := by
      unfold visit
      rw [orient_two]
      exact p.positive hf hc hp
    have h₂ : p.visit (i+2) d = i+2 := by
      unfold visit
      rw [orient_two]
      exact p.positive hg hd hp'
    have hb : p.Before (i+2) c d := by simpa only [Before,orient_two] using h
    have hl := dual_congr ((p.align i).same k hk)
    rw [dual_dual] at hl
    have hk' : k < p.K (i+2) := hk.trans (p.inc (by omega))
    exact lt_asymm (p.local_lt hb h₁ h₂) ((p.align (i+1)).sorted hk'
      (p.here h₂) (p.here h₁) s.symm ((s.symm.congr hl).mpr he))

theorem denied (hb : p.visit i b = i) (hbc : p.Before i b c) (hcd : p.Before i c d)
    (hc : p.Near i c) (hd : p.Near i d) (h : Rebuff (p.D i) b c d) : False := by
  have hf := hb.ge.trans (p.visits hbc)
  have hg := hf.trans (p.visits hcd)
  rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ | ⟨h,_,ht⟩
  · exact lt_asymm h' (p.local_lt hbc hb (p.present hf h))
  · have he := p.present hg h
    have he' := le_antisymm ((p.visits hcd).trans he.le) hf
    exact lt_asymm (h' (p.here he')) (p.local_lt hcd he' he)
  · exact p.tails hcd (lt_of_le_of_ne hf (fun he => h (p.here he.symm))) hc hd ht

theorem no_four_here (hb : p.visit i b = i) (hab : p.Before i a b)
    (hbc : p.Before i b (2*b-a)) (hcd : p.Before i (2*b-a) (3*b-2*a)) : False := by
  have hb' := p.here hb
  have hb₀ := (p.D i).bounded _ hb'
  have ha := (p.visits hab).trans hb.le
  have hu : a.natAbs ≤ (p.D i).cap+p.K i := by
    rcases ha.eq_or_lt with he | ht
    · have := (p.D i).bounded _ (p.here he)
      omega
    · have := p.old ht
      omega
  have := p.grows i
  apply p.denied hb hbc hcd (by unfold Near; omega) (by unfold Near; omega)
  rcases ha.eq_or_lt with he | ht
  · exact (p.rows i).packet a (p.here he) b hb' (p.local_lt hab he hb)
  · have hm : a ∈ central (p.K i) := by
      have := p.old ht
      have hg : (p.K i:ℤ) < 2^p.K i := by exact_mod_cast Nat.lt_two_pow_self (n := p.K i)
      exact ⟨by omega,by omega⟩
    have hc := hb.ge.trans (p.visits hbc)
    have hd := hc.trans (p.visits hcd)
    exact (p.rows i).service a hm b hb' (p.before_ne hab)
      (le_of_not_gt fun h => hc.not_gt (p.prior ht h (by omega)))
      (le_of_not_gt fun h => hd.not_gt (p.prior ht h (by omega)))

theorem no_four (hab : p.orderKey a < p.orderKey b)
    (hbc : p.orderKey b < p.orderKey (2*b-a))
    (hcd : p.orderKey (2*b-a) < p.orderKey (3*b-2*a)) : False := by
  let i := p.stage b
  apply p.no_four_here (i := i) (a := orient i a) (b := orient i b)
  · simp [visit,i]
  · simpa only [Before,orient_twice]
  · simpa only [Before,← orient_third,orient_twice]
  · simpa only [Before,← orient_third,← orient_last,orient_twice]

end Packets.Chain

theorem avoids_four_of_packets (H : Packets.Cofinal) :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 := by
  obtain ⟨p⟩ := H.chain
  obtain ⟨f,hf⟩ := enumerate_key p.orderKey p.key_inj p.finite_lower
  refine ⟨f,(fourFree_iff f).mp ?_⟩
  intro a b hab hbc hcd
  apply p.no_four (a := a) (b := b)
  · simpa using hf hab
  · simpa using hf hbc
  · simpa using hf hcd

/-- A sufficient condition on unrelated finite one-ray words. -/
theorem three_of_packets (H : Packets.Cofinal) :
    3 = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
  obtain ⟨f,hf⟩ := avoids_four_of_packets H
  exact three_or_four.resolve_right (fun hs => hf (four_iff.mp hs f))

end Erdos195
