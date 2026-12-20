import Erdos195.ChargeMiss
import Erdos195.RigidTail

/-!
# Syndetically many step lengths with disjoint triples

Every sufficiently late cut of an injective ranking has the following
property. In every four-free linear completion, triples of new terms
of multiplicity k and one common signed step occur in every interval
of 10M positive step magnitudes beyond 10M. M is the prefix radius.
The finite version only needs the reversal of outstanding demands.
-/

namespace Erdos195

namespace Parallel

variable {p : Ranking} {R : RelationZ} {n k : ℕ} {M X H : ℤ}

private theorem choose_anchor (hm : 0 < M) (X : ℤ) :
    ∃ H, X+2*M < H ∧ H ≤ X+6*M ∧ ∀ l : ℕ, (2:ℤ)^l ≤ 2*M → 2*2^l ∣ H := by
  have he : ∃ t : ℕ, 2*M < (2:ℤ)^t := by
    refine ⟨(2*M).toNat,?_⟩
    have h : ((2*M).toNat:ℤ) < (2:ℤ)^(2*M).toNat := by exact_mod_cast Nat.lt_two_pow_self
    omega
  let t := Nat.find he
  let L : ℤ := 2^t
  have hl : 2*M < L := Nat.find_spec he
  have hu : L ≤ 4*M := by
    have ht : 0 < t := by
      by_contra! h
      rw [show L = 1 by unfold L; rw [show t = 0 by omega,pow_zero]] at hl
      omega
    have h : (2:ℤ)^(t-1) ≤ 2*M :=
      le_of_not_gt (Nat.find_min he (show t-1 < t by omega))
    have hh : L = (2:ℤ)^(t-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel ht]
    omega
  let Y := X+2*M
  let H := L*(Y/L+1)
  have heq : H = Y - (Y%L) + L := by
    have := Int.emod_add_mul_ediv Y L
    unfold H
    rw [mul_add,mul_one]
    omega
  have := Int.emod_nonneg Y (by omega : L ≠ 0)
  have := Int.emod_lt_of_pos Y (by omega : 0 < L)
  refine ⟨H,by unfold Y at *; omega,by unfold Y at *; omega,?_⟩
  intro l hg
  have ht : l < t := by
    by_contra! hn
    have h := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hn
    exact hl.not_ge (h.trans hg)
  rw [← pow_succ']
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _

/-- An upper bound for every term, quadratic in the requested step
for a fixed radius and multiplicity. -/
def Span (M X : ℤ) (k : ℕ) :=
  5*M+1 + ((6*M+1)*(6*k:ℕ)+1)*(Wide (X+10*M)+1) + 2*(X+10*M)

private theorem reach_le (hm : 0 < M) (h : 12*M < H) (hu : H ≤ X+6*M) (k : ℕ) :
    Reach M (H-2*M) (H+4*M) (6*k) ≤ Span M X k := by
  have hh : Wide (H+4*M) ≤ Wide (X+10*M) := by
    unfold Wide
    have := mul_self_le_mul_self (show 0 ≤ H+4*M by omega) (show H+4*M ≤ X+10*M by omega)
    nlinarith
  unfold Span Reach
  rw [show H+4*M+1-(H-2*M) = 6*M+1 by omega]
  have hw := mul_le_mul_of_nonneg_left (add_le_add_left hh 1)
    (show 0 ≤ (6*M+1)*((6*k:ℕ):ℤ)+1 by positivity)
  linarith

theorem finite_steps (hm : 0 < M) (hx : 10*M ≤ X)
    (hb : ∀ x, p x < n → -M ≤ x ∧ x ≤ M) (hr : Line R)
    (hd : Reverses p n R) (hc : Torrent.Clash p n (4*(6*k)+2)) :
    ∃ h, X < h ∧ h ≤ X+10*M ∧ Pack p n R M (Span M X k) h k := by
  obtain ⟨H,h₁,h₂,hn⟩ := choose_anchor hm X
  have hh : 12*M < H := by omega
  have hi := reach_le hm hh h₂ k
  by_contra! hbad
  have hs (h : ℤ) (hu : H-2*M ≤ h) (hv : h ≤ H+4*M) :
      Torrent.Few (6*k) (Witness p n R M (Reach M (H-2*M) (H+4*M) (6*k)) h) := by
    apply (sparse hr (by omega : 0 < h) (hbad h (by omega) (by omega))).mono
    exact fun _ h => ⟨h.1,h.2.1.trans hi,h.2.2⟩
  obtain ⟨B,hB,hB',ht⟩ := quiet hm (by omega) (by omega) hb hs
  have hf : Forecast p n R M H (wave R B) (6*k) :=
    ⟨⟨ht.chart (by omega) hr,hh,hn⟩,
      fun h hu hv => few_misses hm (by omega) hu hv ht hB hB' hb (hs h hu hv)⟩
  exact hf.impossible hb hr hd hc

end Parallel

/-- At every sufficiently late closed cut, any order merely respecting
the demands of pairs in that cut has disjoint new parallel triples
in every sufficiently long step interval. -/
theorem parallel_steps {p : Ranking} (hp : Function.Injective p) (k : ℕ) :
    ∃ N, ∀ n ≥ N, Closed p n → ∀ M X : ℤ, 0 < M → 10*M ≤ X →
      (∀ x, p x < n → -M ≤ x ∧ x ≤ M) →
      ∀ R, Line R → Parallel.Reverses p n R →
      ∃ h, X < h ∧ h ≤ X+10*M ∧ Parallel.Pack p n R M (Parallel.Span M X k) h k := by
  obtain ⟨N,hN⟩ := exposed_rectangles hp (4*(6*k)+2)
  exact ⟨N,fun n hn hc _ _ hm hx hb _ hr hd =>
    Parallel.finite_steps hm hx hb hr hd (hN n hn hc)⟩

theorem completion_steps {p : Ranking} (hp : Function.Injective p) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ M X : ℤ, 0 < M → 10*M ≤ X →
      (∀ x, p x < n → -M ≤ x ∧ x ≤ M) →
      ∀ R, Completion p n R →
      ∃ h, X < h ∧ h ≤ X+10*M ∧ Parallel.Pack p n R M (Parallel.Span M X k) h k := by
  obtain ⟨N,hN⟩ := parallel_steps hp k
  refine ⟨N,?_⟩
  intro n hn M X hm hx hb R hr
  apply hN n hn (hr.closed hp) M X hm hx hb _ hr.toLine
  intro a b hab hb hc _
  have : a ≠ b := fun he => hab.ne (congrArg p he)
  exact (hr.flip (by omega)).mpr (hr.free a b (hr.agree _ _ (by omega) hab)
    (hr.agree _ _ hb (hb.trans_le hc)))

end Erdos195
