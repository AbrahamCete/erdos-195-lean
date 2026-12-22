import Erdos195.SailFare

/-!
# Measuring lost survivors in one row

The residue being sampled has a fixed precision D throughout the
time-cut telescope. In a row of length 2^m it addresses the site
with that residue modulo 2^m.
-/

namespace Erdos195.Sail
open Chord Tide Surf Erdos195.Span Finset

def site (t : ℤ) (m : ℕ) (u : ℤ) := t*2^m+u%2^m

def Dip (p : Ranking) (Z : Stop) (D T m : ℕ) (t u : ℤ) :=
  Open Z D u ∧ Lost p T (2^m) (site t m u)

variable {w : Board} {Z : Stop} {a : ℕ → ℕ} {m n P q D T : ℕ} {t u v : ℤ}

theorem site_dvd (t u : ℤ) (h : q ≤ m) : 2^q ∣ site t m u-u := by
  apply (pow_dvd_pow (2:ℤ) h).trans
  refine ⟨t-u/2^m,?_⟩
  unfold site
  linarith [Int.emod_add_mul_ediv u (2^m)]

theorem Open.site (h : Open Z D u) (hq : q ≤ m) (hm : m ≤ D) (t : ℤ) :
    Open Z q (Sail.site t m u) :=
  fun hx => h ((Z.halo 2).grow (hq.trans hm) ((Z.halo 2).tile _ (site_dvd t u hq) hx))

theorem Dip.fall (h : Dip w.p Z D T m t u) : Fall w.p T t (2^m) (site t m u) :=
  ⟨le_add_of_nonneg_right (Int.emod_nonneg _ (by positivity)),
    add_lt_add_right (Int.emod_lt_of_pos _ (by positivity)) _,h.2⟩

private theorem residue (v : ℤ) (hq : q ≤ D) :
    frac D (fun u => 2^q ∣ u-v) ≤ 1/(2:ℝ)^q := by
  classical
  have hp : Period (fun u => 2^q ∣ u-v) q := by
    intro x y he hx
    rw [show y-v=x-v-(x-y) by ring]
    exact dvd_sub hx he
  rw [hp.repeat hq,frac_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he : ((row (2^q)).filter fun u => 2^q ∣ u-v) ⊆ {v%2^q} := by
    intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    exact mem_singleton.mpr ((Int.emod_eq_of_lt (mem_row.mp hr).1 (mem_row.mp hr).2).symm.trans
      (Int.modEq_iff_dvd.mpr hd).symm)
  exact_mod_cast (card_le_card he).trans_eq (card_singleton _)

theorem Fare.fee (hp : Function.Injective w.p) (e : Fare w Z a q n)
    (hf : 8 + bill a n ≤ (P : ℝ)) (hm : m+1 ≤ 2^n) (hq : q ≤ m) (hd : m ≤ D)
    (room : Room w (width P) t (2^m)) (T : ℕ) :
    frac D (Dip w.p Z D T m t) ≤ 1/(2:ℝ)^q := by
  by_cases h : ∃ v, Dip w.p Z D T m t v
  · obtain ⟨v,hv⟩ := h
    apply le_trans _ (residue v (hq.trans hd))
    apply frac_mono
    intro u _ hu
    have hc := e.pin hp hf hm hq room (hu.1.site hq hd t) hu.fall hv.fall
    rw [show u-v=site t m u-site t m v-(site t m u-u)+(site t m v-v) by ring]
    exact dvd_add (dvd_sub hc (site_dvd _ _ hq)) (site_dvd _ _ hq)
  rw [frac_none (fun x _ hx => h ⟨x,hx⟩)]
  positivity

end Erdos195.Sail
