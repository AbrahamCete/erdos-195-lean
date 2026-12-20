import Erdos195.MirrorBand

/-!
# Power saving for bounded reflection deficits

One epoch starts with a common seed E and ends inside W of at most
nine times its size. There is no assumption on where the centres are,
or even that any centre belongs to W.
-/

open Finset

namespace Erdos195.Mirror

variable {p : Ranking} {B W E : Finset ℤ} {m k : ℕ} {d r : ℤ}

/-- A bound for perfect centres with a specified budget of fresh points.
The centres themselves need not belong to the sample. -/
def PerfectBound (p : Ranking) (q M : ℕ) : Prop :=
  ∀ {W B E : Finset ℤ}, Event.Valid p W B → E.Nonempty →
    (∀ b ∈ B, E ⊆ earlier p W b) → (∀ b ∈ B, loss (earlier p W b) b = ∅) →
    #(W \ E) ≤ q → #B ≤ M

variable {q M : ℕ}

theorem old_bound (hp : Function.Injective p) (j : ℕ) : PerfectBound p (9^j) (5*6^j) :=
  fun h4 hE he hm hc => perfect hp h4 hE he hm hc

private theorem per_tone (hq : 0 < q) (hbnd : PerfectBound p q M) (h4 : Event.Valid p W B)
    (hm : 0 < m) (hT : 8*m ≤ #(palette E d))
    (hr : ∀ b ∈ B, (2*b)%d = r)
    (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hg : #(W \ E) ≤ m*q) :
    #B ≤ 2*M := by
  let T := palette E d
  let R (b a : ℤ) := #(band (W \ E) d r a) ≤ q ∧
    band (loss (earlier p W b) b) d r a = ∅
  let _ : ∀ b a, Decidable (R b a) := fun b a => by unfold R;infer_instance
  have hrow (b : ℤ) (hb : b ∈ B) : (#T+1)/2 ≤ #(T.filter (R b)) := by
    have hh : #T ≤ 2*#(T.filter (R b)) := good_bands_at hq T d r hT hg (hl b hb)
    omega
  have hcol (a : ℤ) (ha : a ∈ T) : #(B.filter (fun b => R b a)) ≤ M := by
    let J := B.filter (fun b => R b a)
    rcases J.eq_empty_or_nonempty with h0 | ⟨b,hb⟩
    · change #J ≤ _
      simp [h0]
    have hgap := (mem_filter.mp hb).2.1
    rw [← band_gap] at hgap
    apply hbnd (h4.sub (show band W d r a ⊆ W from filter_subset _ _)
      (show J ⊆ B from filter_subset _ _)) (band_seed ha r) _ _ hgap
    · intro c hc
      exact band_earlier (he c (mem_filter.mp hc).1) d r a
    · intro c hc
      obtain ⟨hc1,hc2⟩ := mem_filter.mp hc
      exact band_intact (hr c hc1) hc2.2
  have hd := double_count R hrow hcol
  have ht : 0 < #T := (by omega : 0 < 8*m).trans_le hT
  apply Nat.le_of_mul_le_mul_right _ ht
  have := Nat.mul_le_mul_left (#B) (show #T ≤ 2*((#T+1)/2) by omega)
  nlinarith only [this,hd]

theorem epoch_at (hq : 0 < q) (hbnd : PerfectBound p q M) (h4 : Event.Valid p W B)
    (hm : 0 < m) (hs : 8*m ≤ #E) (hw : #W ≤ 9*#E)
    (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hg : #(W \ E) ≤ m*q) :
    #B ≤ 352*m*M := by
  obtain ⟨d,_,ht,hu⟩ := adaptive hm hs
  have hnum := (tone_bound hm hs hw he hl d).trans (Nat.mul_le_mul_left _ hu)
  let F (r : ℤ) := B.filter fun b => (2*b)%d = r
  have cov (b : ℤ) (hb : b ∈ B) : ∃ r ∈ tones B d, b ∈ F r :=
    ⟨(2*b)%d,mem_image_of_mem _ hb,mem_filter.mpr ⟨hb,rfl⟩⟩
  have bound (r : ℤ) (_ : r ∈ tones B d) : 1*#(F r) ≤ 2*M := by
    rw [one_mul]
    exact per_tone hq hbnd (h4.sub Subset.rfl (filter_subset _ _)) hm ht (r := r) (fun b hb => (mem_filter.mp hb).2)
      (fun b hb => he b (mem_filter.mp hb).1)
      (fun b hb => hl b (mem_filter.mp hb).1) hg
  have hh := (Runs.union_price F cov bound).trans (Nat.mul_le_mul_right _ hnum)
  rw [one_mul] at hh
  convert hh using 1
  ring

/-- Every m-sized deficit budget buys at most O(m·6^k) centres in
an epoch with at most m·9^k new points. -/
theorem epoch (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (hm : 0 < m) (hs : 8*m ≤ #E) (hw : #W ≤ 9*#E)
    (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hg : #(W \ E) ≤ m*9^k) :
    #B ≤ 1760*m*6^k := by
  have hh := epoch_at (by positivity) (old_bound hp k) h4 hm hs hw he hl hg
  convert hh using 1
  ring

end Erdos195.Mirror
