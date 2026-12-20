import Erdos195.Richness

/-!
# A uniform degree estimate for relations with no complete rectangle

Only an elementary double count is needed. The constants are chosen for
the repeated finite-cut argument, not for the extremal graph problem.
-/

namespace Erdos195.Torrent

open Finset

def Box (k : ℕ) (R : ℤ → ℤ → Prop) : Prop :=
  ∃ A B : Finset ℤ, A.card = k ∧ B.card = k ∧ ∀ x ∈ A, ∀ y ∈ B, R x y

def quota (k : ℕ) := 64*(k+1)*(2^(64*(k+1))+1)

theorem quota_pos (k : ℕ) : 0 < quota k := by unfold quota; positivity

variable {R : ℤ → ℤ → Prop} {k P m n : ℕ} {X Y : ℤ → Prop}

theorem Box.flip (h : Box k R) : Box k (fun x y => R y x) := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  exact ⟨B,A,hB,hA,fun _ hb _ ha => he _ ha _ hb⟩

private theorem average (h : ¬ Box k R) (hp : quota k ≤ P) (A B : Finset ℤ)
    (ha : A.card ≤ 65536*P) (hb : B.card = 64*(k+1)) [DecidableRel R] :
    ∃ b ∈ B, #{a ∈ A | R a b} ≤ 2048*P := by
  classical
  let F (a : ℤ) := B.filter (R a)
  let T (s : Finset ℤ) := A.filter (fun a => F a = s)
  have hc (s : Finset ℤ) (hs : k ≤ s.card) : (T s).card ≤ k := by
    by_contra! hn
    obtain ⟨a,hta,ha⟩ := exists_subset_card_eq hn.le
    obtain ⟨b,htb,hb⟩ := exists_subset_card_eq hs
    refine h ⟨a,b,ha,hb,?_⟩
    intro x hx y hy
    have hh := (mem_filter.mp (hta hx)).2
    have hxy : y ∈ F x := hh.symm ▸ htb hy
    exact (mem_filter.mp hxy).2
  have he (s : Finset ℤ) (_ : s ∈ B.powerset) :
      ∑ a ∈ T s, (F a).card ≤ k*(T s).card + k*B.card := by
    have eq : ∑ a ∈ T s, (F a).card = (T s).card*s.card := by
      rw [sum_congr rfl (g := fun _ => s.card) (fun _ hx => congrArg card (mem_filter.mp hx).2),
        sum_const,smul_eq_mul]
    rw [eq]
    by_cases hsk : k ≤ s.card
    · by_cases ht : (T s).Nonempty
      · obtain ⟨z,hz⟩ := ht
        have hsz := (mem_filter.mp hz).2
        have hd : s.card ≤ B.card := hsz ▸ card_le_card (filter_subset _ _)
        exact le_trans (Nat.mul_le_mul (hc s hsk) hd) (by omega)
      · rw [not_nonempty_iff_eq_empty.mp ht,card_empty,zero_mul]
        exact Nat.zero_le _
    · rw [mul_comm (T s).card]
      exact le_trans (Nat.mul_le_mul_right _ (le_of_not_ge hsk)) (by omega)
  have hmap : Set.MapsTo F ↑A ↑B.powerset := fun a _ => mem_powerset.mpr (filter_subset _ _)
  have hx : ∑ a ∈ A, (F a).card ≤ k*A.card + 2^B.card*(k*B.card) := by
    have hs := sum_le_sum he
    unfold T at hs
    rw [sum_fiberwise_of_maps_to hmap,sum_add_distrib,← mul_sum,
      ← card_eq_sum_card_fiberwise hmap,sum_const,smul_eq_mul,card_powerset] at hs
    exact hs
  have hb' : (2^B.card)*B.card ≤ P := by
    rw [hb,mul_comm]
    unfold quota at hp
    rw [mul_add] at hp
    omega
  have hd : ∑ b ∈ B, #{a ∈ A | R a b} ≤ k*(65536*P) + k*P := by
    rw [show ∑ b ∈ B, #{a ∈ A | R a b} = ∑ a ∈ A, (F a).card by
      simp only [F,card_filter]
      rw [sum_comm]]
    apply hx.trans
    have := Nat.mul_le_mul_left k hb'
    rw [show 2^B.card*(k*B.card) = k*(2^B.card*B.card) by ring]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) this
  by_contra! hh
  have hh' : B.card*(2048*P) ≤ k*(65536*P) + k*P := by
    have hle := sum_le_sum (s := B) (fun b h => (hh b h).le)
    rw [sum_const,smul_eq_mul] at hle
    exact hle.trans hd
  have hP : 0 < P := (quota_pos k).trans_le hp
  rw [hb] at hh'
  ring_nf at hh'
  omega

/-- At most 2048P hits are lost from a population of size up to
65536P, for a suitable column chosen out of any P candidates. -/
theorem clear (h : ¬ Box k R) (hp : quota k ≤ P)
    (hx : Many n X) (hy : Many P Y) (hn : n ≤ 65536*P) (hm : m+2048*P ≤ n) :
    ∃ b, Y b ∧ Many m (fun a => X a ∧ ¬ R a b) := by
  classical
  have hk : 64*(k+1) ≤ P := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hp
  obtain ⟨A,ha,hA⟩ := hx.take le_rfl
  obtain ⟨B,hb,hB⟩ := hy.take hk
  obtain ⟨b,hb,hd⟩ := average h hp A B (by omega) hb
  have := card_filter_add_card_filter_not (s := A) (fun a => R a b)
  refine ⟨b,hB b hb,A.filter (fun a => ¬ R a b),by omega,?_⟩
  intro x hx
  exact ⟨hA x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

end Erdos195.Torrent
