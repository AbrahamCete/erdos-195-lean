import Erdos195.MirrorTriple

/-! # Almost every visit is a simultaneous triple centre -/

open Finset

namespace Erdos195.Mirror

variable {p : Ranking} {x a b h r : ℤ} {N m d L K : ℕ}

noncomputable def clipped (hp : Function.Injective p) (L d : ℕ) (h b : ℤ) :=
  (arms hp d h b).filter (fun a => L ≤ p a)

theorem mem_clipped {hp : Function.Injective p} :
    a ∈ clipped hp L d h b ↔
      L ≤ p a ∧ p a < p b ∧ p b < p (2*b-a) ∧ Allowed d h (b-a) := by
  simp only [clipped,mem_filter,mem_arms]
  tauto

theorem clip_cost (hp : Function.Injective p) (L d : ℕ) (h b : ℤ) :
    #(arms hp d h b) ≤ L + #(clipped hp L d h b) := by
  have sub : arms hp d h b ⊆ old hp L ∪ clipped hp L d h b := by
    intro x hx
    by_cases h : L ≤ p x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_left _ (mem_old.mpr (lt_of_not_ge h))
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (old_le hp L) _)

theorem shift_allowed (hr : (d:ℤ) ∣ h-r) : Allowed d h x ↔ Allowed d r x := by
  constructor
  · rintro (hc|hc)
    · exact Or.inl (by rw [show x-r = x-h+(h-r) by omega];exact dvd_add hc hr)
    · exact Or.inr (by rw [show x+r = x+h-(h-r) by omega];exact dvd_sub hc hr)
  · rintro (hc|hc)
    · exact Or.inl (by rw [show x-h = x-r-(h-r) by omega];exact dvd_sub hc hr)
    · exact Or.inr (by rw [show x+h = x+r+(h-r) by omega];exact dvd_add hc hr)

theorem clip_mod (hp : Function.Injective p) (L d : ℕ) (h b : ℤ) :
    clipped hp L d h b = clipped hp L d (h%d) b := by
  ext a
  simp only [mem_clipped]
  rw [shift_allowed (d := d) (h := h) Int.dvd_self_sub_emod]

noncomputable def missed (hp : Function.Injective p) (N d m : ℕ) (h : ℤ) :=
  (old hp N).filter (fun b => #(arms hp d h b) ≤ m ∧
    #(arms hp d h b) < #(candidates hp d h b))

/-- Uniform in the residue and modulus, even if some residues have hardly
appeared by the horizon. -/
theorem quota (hp : Function.Injective p) (h4 : FourFree p) (hd : 0 < d)
    (h : ℤ) (hm : 6 ≤ m) (hn : 3^(150*m) ≤ N) :
    m*#(missed hp N d m h) ≤ d*(4*N) := by
  let M := missed hp N d m h
  let F (i : ℕ) := M.filter (fun b => (d:ℤ) ∣ b-i)
  have cov (b : ℤ) (hb : b ∈ M) : ∃ i ∈ range d, b ∈ F i := by
    have hl := Int.emod_nonneg b (show (d:ℤ) ≠ 0 by omega)
    have hu := Int.emod_lt_of_pos b (show (0:ℤ) < d by omega)
    exact ⟨(b%d).toNat,mem_range.mpr (by omega),mem_filter.mpr
      ⟨hb,by rw [Int.toNat_of_nonneg hl];exact Int.dvd_self_sub_emod⟩⟩
  have bound (i : ℕ) (_ : i ∈ range d) : m*#(F i) ≤ 4*N := by
    have hm' (b : ℤ) (hb : b ∈ F i) :=
      mem_filter.mp (show b ∈ missed hp N d m h from (mem_filter.mp hb).1)
    exact one_residue (d := d) (h := h) (r := i) hp h4
      (fun b hb => mem_old.mp (hm' b hb).1) (fun _ hb => (mem_filter.mp hb).2)
      (fun b hb => (hm' b hb).2.1) (fun b hb => (hm' b hb).2.2) hm hn
  simpa only [card_range] using Runs.union_price F cov bound

theorem reserve (hp : Function.Injective p) (hd : 0 < d) (m : ℕ) :
    ∃ T : ℕ, ∀ b : ℤ, T ≤ p b → ∀ i : ℕ, i < d → m < #(candidates hp d i b) := by
  obtain ⟨T,ht⟩ := horizon p (d*(m+2))
  refine ⟨T,?_⟩
  intro b hb i hi
  let r := b%d
  have hr : 0 ≤ r := Int.emod_nonneg b (by omega)
  have hu : r < d := Int.emod_lt_of_pos b (by omega)
  have hh : #(range (m+1)) ≤ #(candidates hp d i b) := by
    apply card_le_card_of_injOn (fun j : ℕ => r+i+(d:ℤ)*j)
    · intro j hj
      have hj' := mem_range.mp hj
      have hh := Nat.mul_le_mul_left d (show j ≤ m by omega)
      have hcap : (r+i+(d:ℤ)*j).natAbs ≤ d*(m+2) := by
        rw [mul_add]
        have hl : 0 ≤ (d:ℤ)*j := by positivity
        have hle : (d:ℤ)*j ≤ ((d*m:ℕ):ℤ) := by exact_mod_cast hh
        omega
      refine mem_candidates.mpr ⟨(ht _ hcap).trans_le hb,Or.inl ?_⟩
      change (d:ℤ) ∣ r+i+(d:ℤ)*j-b-i
      rw [show r+i+(d:ℤ)*j-b-i = (d:ℤ)*j-(b-r) by omega]
      exact dvd_sub (dvd_mul_right _ _) Int.dvd_self_sub_emod
    · intro i _ j _ he
      exact Int.natCast_inj.mp (mul_left_cancel₀ (by omega : (d:ℤ) ≠ 0)
        (add_left_cancel he))
  rw [card_range] at hh
  exact hh

noncomputable def sparse (hp : Function.Injective p) (N L K d : ℕ) : Finset ℤ := by
  classical
  exact (old hp N).filter fun b => ∃ h : ℤ, #(clipped hp L d h b) < K

theorem mem_sparse {hp : Function.Injective p} :
    b ∈ sparse hp N L K d ↔ p b < N ∧ ∃ h : ℤ, #(clipped hp L d h b) < K := by
  classical
  simp only [sparse,mem_filter,mem_old]

/-- Every fixed modulus, all its signed residue pairs simultaneously,
arbitrarily many distinct triples, all after an arbitrary fixed time.
The density is taken over visits, not in the spatial integers. -/
theorem frequent (hp : Function.Injective p) (h4 : FourFree p)
    (L K d D : ℕ) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, D*#(sparse hp N L K d) ≤ N := by
  classical
  let m := 8*D*d*d+L+K+6
  obtain ⟨T,ht⟩ := reserve hp hd m
  refine ⟨3^(150*m)+2*D*T,?_⟩
  intro N hN
  let B := sparse hp N L K d
  let F := B \ old hp T
  have hc (b : ℤ) (hb : b ∈ F) : ∃ i ∈ range d, b ∈ missed hp N d m i := by
    obtain ⟨hb1,hb2⟩ := mem_sdiff.mp hb
    obtain ⟨hn,h,hc⟩ := mem_sparse.mp hb1
    let i := (h%d).toNat
    have hl := Int.emod_nonneg h (show (d:ℤ) ≠ 0 by omega)
    have hi : i < d := by
      have := Int.emod_lt_of_pos h (show (0:ℤ) < d by omega)
      unfold i
      omega
    rw [clip_mod,← Int.toNat_of_nonneg hl] at hc
    have he := ht b (le_of_not_gt (fun h => hb2 (mem_old.mpr h))) i hi
    have hl' : #(arms hp d i b) ≤ m := by
      have := clip_cost hp L d i b
      change #(clipped hp L d i b) < K at hc
      unfold m
      omega
    exact ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨mem_old.mpr hn,hl',hl'.trans_lt he⟩⟩
  have hh := Runs.union_price (fun i : ℕ => missed hp N d m i) hc
    (fun i _ => quota hp h4 hd i (show 6 ≤ m by unfold m;omega) (by omega))
  rw [card_range] at hh
  have hpay : 2*D*#F ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*d*d by positivity)
    have := Nat.mul_le_mul_right (#F) (show 8*D*d*d ≤ m by unfold m;omega)
    nlinarith
  have hb : #B ≤ #F+T := by
    have h := card_union_le F (old hp T)
    have hs : B ⊆ F ∪ old hp T := by
      intro b hb
      by_cases hx : b ∈ old hp T
      · exact mem_union_right _ hx
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hb,hx⟩)
    exact (card_le_card hs).trans (h.trans (Nat.add_le_add_left (old_le hp T) _))
  have hg := Nat.mul_le_mul_left D hb
  change D*#B ≤ N
  have hT : 2*D*T ≤ N := le_trans (Nat.le_add_left _ _) hN
  nlinarith only [hpay,hg,hT]

end Erdos195.Mirror
