import Erdos195.RunWindow

/-!
# Run compression with both moving step and moving time origin

Comparing a small cut to the last cut costs a fraction of their
*absolute* size. Their size difference is at most the window width;
absorb the term depending on the starting time on the left.
-/

open Finset

namespace Erdos195.Runs

variable {p : Ranking} {S M : Finset ℤ} {K L j A N : ℕ}

private theorem absorb {n u : ℕ} (h : n ≤ K*K*(2*u/L+1))
    (hu : u ≤ n+N) (hl : 4*K*K ≤ L) :
    L*n ≤ K*K*(4*N+2*L) := by
  have ha : L*n ≤ K*K*(2*(n+N)+L) := by
    calc
      _ ≤ L*(K*K*(2*u/L+1)) := Nat.mul_le_mul_left _ h
      _ = K*K*(L*(2*u/L+1)) := by ring
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        rw [mul_add,mul_one]
        have := Nat.mul_div_le (2*u) L
        omega
  nlinarith only [ha,Nat.mul_le_mul_right n hl]

theorem local_bound (hp : Function.Injective p) (h4 : FourFree p)
    (sub : M ⊆ S) (hm : ∀ w ∈ M, Simple p S K w)
    (ht : During p A N M) (hn : N ≤ 3^j) (hL : 0 < L) (hl : 4*K*K ≤ L) :
    L*#M ≤ K*K*(4*N+2*L) + L^3*(2*K*toll j (2*(2*K)+1)+1) := by
  classical
  rcases M.eq_empty_or_nonempty with h0 | he
  · simp [h0]
  obtain ⟨v,hv,hM,_,_⟩ := last_cut M S p sub he
  obtain ⟨e,he',hu⟩ := hm v hv
  let B := M.filter (fun w => L*#(past p S w) ≤ K*K*(4*N+2*L))
  have ha : L*#B ≤ K*K*(4*N+2*L) := by
    rcases B.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    obtain ⟨w,hw,hi,_,_⟩ :=
      last_cut B S p ((filter_subset _ M).trans sub) h0
    exact (Nat.mul_le_mul_left _ (card_le_card hi)).trans (mem_filter.mp hw).2
  let F (d : ℤ) := M.filter (fun w => 0 < d ∧ #(rim (past p S w) d) ≤ K)
  have cl (w : ℤ) (hw : w ∈ M \ B) : ∃ d ∈ options e L, w ∈ F d := by
    obtain ⟨hw1,hw2⟩ := mem_sdiff.mp hw
    obtain ⟨d,hd,hs⟩ := hm _ hw1
    have sub' : past p S w ⊆ past p S v := by
      intro x hx
      obtain ⟨h1,h2⟩ := mem_past.mp hx
      exact mem_past.mpr ⟨h1,h2.trans (mem_past.mp (hM hw1)).2⟩
    rcases aligned_or_small hd he' hL sub' le_rfl hs hu with h | h
    · exact ⟨d,option h,mem_filter.mpr ⟨hw1,hd,hs⟩⟩
    · have h' := ht.gap hp hw1 hv S
      rw [card_sdiff_of_subset sub'] at h'
      exact absurd (mem_filter.mpr ⟨hw1,absorb h (by omega) hl⟩) hw2
  have bf (d : ℤ) (_ : d ∈ options e L) :
      1*#(F d) ≤ 2*K*toll j (2*(2*K)+1)+1 := by
    rw [one_mul]
    rcases (F d).eq_empty_or_nonempty with h0 | ⟨w,hw⟩
    · simp [h0]
    have hd := (mem_filter.mp hw).2.1
    exact fixed_window hp h4 hd.ne' ((filter_subset _ M).trans sub)
      (fun _ hw => (mem_filter.mp hw).2.2) (ht.sub (filter_subset _ _)) hn
  have h := (union_price F cl bf).trans
    (Nat.mul_le_mul_right _ (num_options e L))
  rw [one_mul] at h
  rw [← card_sdiff_add_card_eq_card (show B ⊆ M from filter_subset _ _),mul_add,add_comm]
  apply Nat.add_le_add ha
  convert Nat.mul_le_mul_left L h using 1
  ring

end Erdos195.Runs
