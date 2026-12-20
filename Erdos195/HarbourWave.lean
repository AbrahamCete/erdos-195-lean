import Erdos195.HarbourAligned

/-! # A progression of actual ordered fours with a common third point -/

namespace Erdos195.Harbour

open Sieve Ray Island

def Wave (f : ℕ ≃ ℤ) (A : Angle) (W C : ℕ) (D : Set ℕ) (u : ℕ → ℕ) :=
  ∃ (c b : ℤ) (k l n : ℕ), W < c ∧ k ∈ D ∧ k < l ∧ l ≤ u c.natAbs.log2 ∧
    C*c.natAbs < n*2^u c.natAbs.log2 ∧
    ∀ j : ℕ, j < n →
      let z := b+2^l*j
      W < 2*z-c ∧ 2*z-c < z ∧ z < c ∧ A.Fits z c ∧
        Split k (2*z-c) z ∧ Four f (2*z-c) z

variable {f : ℕ ≃ ℤ} {u : ℕ → ℕ} {D : Set ℕ} {A : Angle} {W C : ℕ}

theorem Aligned.wave (hf : Aligned f) (hm : Monotone u) (hu : ∀ t, u t ≤ t)
    (hs : Summable fun t => fee D (u t)) (A : Angle) (W C : ℕ) :
    Wave f A W C D u := by
  obtain ⟨K,hK⟩ := burst_uniform hm hu hs A C
  obtain ⟨V,B,e,F,hr,hc⟩ := hf (K*(W+1))
  have hcore : Core F (K*(V+W+1)) := by
    intro x hx hh
    apply hc _ hx
    apply hh.trans
    have hu' : V+W+1 ≤ (W+1)*(V+1) := by rw [add_mul,mul_add,one_mul,mul_one]; omega
    exact_mod_cast (show K*(V+W+1) ≤ K*(W+1)*(V+1) by
      rw [mul_assoc]; exact Nat.mul_le_mul_left K hu')
  obtain ⟨c,b,k,l,n,hc,hl,hu',hn,ha⟩ := hK (V+W) e F hr.finite hcore
  have hn' : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hn
    omega
  refine ⟨c,b,k,l,n,by omega,(ha 0 hn').active,hl,hu',hn,?_⟩
  intro j hj
  have h := ha j hj
  exact ⟨lt_of_le_of_lt (by omega : (W:ℤ) ≤ V+W) h.large,h.first,h.next,
    h.slot,h.split.third,hr.four (by omega) h⟩

theorem Wave.count (h : Wave f A W C D u) :
    ∃ c : ℤ, W < c ∧ C*c.natAbs < (Third f c).ncard*2^u c.natAbs.log2 := by
  obtain ⟨c,b,k,l,n,hc,_,_,_,hn,ha⟩ := h
  obtain ⟨s,hs,hb⟩ := packet b l n
  have hh : (s : Set ℤ) ⊆ Third f c := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := hb z hz
    exact (ha _ hj).2.2.2.2.2
  have hl := Set.ncard_le_ncard hh (third_finite _ _)
  rw [Set.ncard_coe_finset,hs] at hl
  exact ⟨c,hc,hn.trans_le (Nat.mul_le_mul_right _ hl)⟩

theorem Wave.many (h : Wave f A W C D u) (hu : ∀ t, u t ≤ t) :
    ∃ c : ℤ, W < c ∧ C < (Third f c).ncard := by
  obtain ⟨c,hc,hn⟩ := h.count
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (hu c.natAbs.log2)).trans
    (Nat.log2_self_le (by omega))
  exact ⟨c,hc,Nat.lt_of_mul_lt_mul_right (hn.trans_le (Nat.mul_le_mul_left _ hh))⟩

end Erdos195.Harbour
