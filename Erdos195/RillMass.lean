import Erdos195.RillService

/-! # From a cover of gained lanes to transport of early mass -/

namespace Erdos195.Rill
open Finset Outward Flare

def Step (p : Ranking) (T w d : ℕ) :=
  ∀ a, mass p T (a+w) w ≤ mass p T a w + d

variable {p : Ranking} {T w d a b Q J n R : ℕ} {O Z M f s : ℤ}

theorem step_of_cover (h : Cover (fun i => 0 ≤ i ∧ i < 2^n ∧
    T ≤ p (a+i) ∧ p (a+2^n+i) < T) n d) :
    mass p T (a+2^n) (2^n) ≤ mass p T a (2^n) + d := by
  let S := (range (2^n)).filter fun i : ℕ =>
    T ≤ p (↑(a+i)) ∧ p (↑(a+2^n+i)) < T
  have hc : S.card ≤ d := by
    rw [← card_image_of_injective S (Nat.cast_injective (R := ℤ))]
    apply h.count
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    have hu : (i:ℤ) < 2^n := by exact_mod_cast mem_range.mp hi
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hb
    exact ⟨⟨by omega,hu,hb⟩,by omega,hu⟩
  refine le_trans ?_ (Nat.add_le_add_left hc _)
  unfold mass S
  rw [card_filter,←sum_add_distrib]
  exact sum_le_sum fun i _ => by split_ifs <;> omega

/-- On any short base stride the price per row of Q^n lanes is R^n. -/
theorem Well.step (h : Well p O Z M) (hs : O ≤ s) (hf : 0 < f) (hf' : f ≤ 36)
    (hc : 100*(2^J+18) ≤ Z) (hw : Q=2^J) (hb : (J+1)^2 ≤ R) (hm : (Q:ℤ)^n ≤ M)
    (T : ℕ) : Step (lane p s f) T (Q^n) (R^n) := by
  subst Q
  push_cast at hm
  rw [←pow_mul] at hm ⊢
  intro a
  apply step_of_cover
  have v := h.panels (a := s+f*a) (hs.trans (le_add_of_nonneg_right (by positivity)))
    hf hf' hm hc
  apply Gain.batches _ v hb
  refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
  intro x y hx hy he
  have hl := hx.2.2.1
  have hu := hy.2.2.2
  simp only [Earlier,lane] at he hl hu
  rw [show s+f*a+f*x=s+f*(a+x) by ring,
      show s+f*a+f*(2^(J*n)+y)=s+f*(a+2^(J*n)+y) by ring] at he
  omega

theorem join (p : Ranking) (T a u v : ℕ) :
    mass p T a (u+v) = mass p T a u + mass p T (a+u) v := by
  unfold mass
  simp only [sum_range_add,Nat.add_assoc]

theorem enclose (p : Ranking) (T : ℕ) (hl : a ≤ b) (hu : b ≤ a+w) :
    mass p T b w ≤ mass p T a w + mass p T (a+w) w := by
  rw [←join]
  have h₁ := join p T a (b-a) (w+(a+w-b))
  rw [show b-a+(w+(a+w-b))=w+w by omega,show a+(b-a)=b by omega,join p T b] at h₁
  omega

theorem Step.pass (h : Step p T w d) (a i : ℕ) :
    mass p T (a+i*w) w ≤ mass p T a w + i*d := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc]
    exact (h (a+i*w)).trans (by omega)

theorem rows (p : Ranking) (T a w Q : ℕ) :
    mass p T a (Q*w) = ∑ i ∈ range Q, mass p T (a+i*w) w := by
  induction Q with
  | zero => simp [mass]
  | succ i ih => rw [Nat.succ_mul,join,ih,sum_range_succ]

theorem Step.front (h : Step p T w d) (a Q : ℕ) :
    mass p T a (Q*w) ≤ Q*(mass p T a w+Q*d) := by
  rw [rows]
  have hh (i : ℕ) (hi : i ∈ range Q) := (h.pass a i).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right d (mem_range.mp hi).le) _)
  simpa only [card_range,smul_eq_mul] using
    sum_le_card_nsmul (range Q) (fun i => mass p T (a+i*w) w) _ hh

theorem Step.back (h : Step p T w d) (a Q : ℕ) :
    Q*mass p T (a+Q*w-w) w ≤ mass p T a (Q*w)+Q*(Q*d) := by
  have hh (i : ℕ) (hi : i ∈ range Q) : mass p T (a+Q*w-w) w ≤ mass p T (a+i*w) w+Q*d := by
    have he := mem_range.mp hi
    have eq : a+Q*w-w=a+i*w+(Q-(i+1))*w := by
      have := congrArg (· * w) (Nat.sub_add_cancel (show i+1 ≤ Q from he))
      rw [add_mul,add_mul,one_mul] at this;omega
    rw [eq]
    exact (h.pass _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d (Nat.sub_le _ _)) _)
  have := sum_le_sum hh
  rw [sum_add_distrib,←rows] at this
  simpa only [sum_const,card_range,smul_eq_mul] using this

end Erdos195.Rill
