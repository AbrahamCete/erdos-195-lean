import Erdos195.HarbourProfile

/-!
# Multiplicity tapers off at the upper end of each dyadic shell

The count is over both orientations. It vanishes at the lower end
as well whenever the boundary gap cannot accommodate even one step.
-/

namespace Erdos195.Harbour

open Island Ray Finset

def Third (f : ℕ ≃ ℤ) (c : ℤ) := {b | Four f (2*b-c) b}

theorem third_finite (f : ℕ ≃ ℤ) (c : ℤ) : (Third f c).Finite := by
  apply ((Set.finite_Iio (f.symm c)).preimage f.symm.injective.injOn).subset
  intro b hb
  have hh : f.symm b < f.symm (2*b-(2*b-c)) := hb.2.1
  rwa [show 2*b-(2*b-c) = c by omega] at hh

def spacing (u : ℕ → ℕ) (c : ℤ) := 2^u (2*c.natAbs).log2

theorem divides {a b : ℤ} {k l : ℕ} (s : Split k a b) (h : l ≤ k) :
    2^l ∣ (b-a).natAbs := by
  obtain ⟨q,_,he⟩ := Split.signed_iff.mp s
  rw [he,Int.natAbs_mul,Int.natAbs_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _

/-- Pack a family of steps inside the open tapered interval. -/
theorem pack {s : Finset ℤ} {c : ℤ} {d : ℕ}
    (hu : ∀ b ∈ s, Out (2*b-c) b ∧ d ∣ (c-b).natAbs ∧
      b.natAbs + d < rim c ∧ d < (2*b-c).natAbs) :
    c.natAbs + 2*s.card*d < 2*rim c := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h,ceiling]
  let q (b : ℤ) := (c-b).natAbs / d
  have he (b) (hb : b ∈ s) : q b*d = (c-b).natAbs :=
    Nat.div_mul_cancel (hu b hb).2.1
  obtain ⟨x,hx,hmin⟩ := exists_min_image s q h
  obtain ⟨y,hy,hmax⟩ := exists_max_image s q h
  have hl := hmin y hy
  have hh : s.card ≤ (Icc (q x) (q y)).card := by
    refine card_le_card_of_injOn q (fun b hb => mem_Icc.mpr ⟨hmin b hb,hmax b hb⟩) ?_
    intro b hb b' hb' hh
    have hu' := he b hb
    rw [hh,he b' hb'] at hu'
    rcases (hu b hb).1 with h | h <;> rcases (hu b' hb').1 with h' | h' <;> omega
  rw [Nat.card_Icc] at hh
  have hw := Nat.mul_le_mul_right d (show s.card+q x ≤ q y+1 by omega)
  rw [add_mul,add_mul,one_mul,he x hx,he y hy] at hw
  obtain ⟨ha,_,hb,_⟩ := hu x hx
  obtain ⟨hc,_,_,hd⟩ := hu y hy
  rw [mul_assoc]
  rcases ha with h | h <;> rcases hc with h' | h' <;> omega

variable {f : ℕ ≃ ℤ} {u g L U : ℕ → ℕ} {T : ℕ}

theorem Profile.count (p : Profile u g T f L U) (c : ℤ) :
    c.natAbs + 2*(Third f c).ncard*spacing u c < 2*rim c := by
  rw [Set.ncard_eq_toFinset_card _ (third_finite _ _)]
  apply pack
  intro b hb
  have ht : Four f (2*b-c) b := (third_finite f c).mem_toFinset.mp hb
  obtain ⟨k,s⟩ := split_exists (show 2*b-c ≠ b from fun he =>
    (ne_of_lt ht.1) (congrArg f.symm he))
  obtain ⟨j,_,_,_,ha,_,hg,hu⟩ := p.locate ht s
  have hf := hg.start
  have hl := hg.below
  have he : 2*b-(2*b-c) = c := by omega
  rw [he] at hl hu
  have hm : spacing u c ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hd := divides s.third.symm hu
  rw [he] at hd
  exact ⟨ha.imp (fun h => h.2) (fun h => h.2),hd,by omega,by omega⟩

theorem Profile.cap (p : Profile u g T f L U) (hm : Monotone u) (c : ℤ) :
    2*(Third f c).ncard*2^u c.natAbs.log2 ≤ c.natAbs := by
  by_cases hz : c.natAbs = 0
  · have hh := p.count c
    simp [spacing,rim,hz,mul_assoc] at hh
    have hp : 0 < 2^u 0 := by positivity
    have hu := Nat.mul_le_mul_left ((Third f c).ncard) hp
    simp [hz]
    omega
  have hh := p.count c
  have hu : rim c ≤ c.natAbs := Nat.log2_self_le hz
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show u c.natAbs.log2 ≤ u (2*c.natAbs).log2 by
      exact hm ((Nat.le_log2 (by omega)).mpr (by change rim c ≤ _; omega))))) (by unfold spacing at hh; omega)

end Erdos195.Harbour
