import Erdos195.Diagonal

/-!
# A stage consumes a fixed amount of the reciprocal series

Count each height fibre on a long interval. Shallow splits pay from
the gauge; deeper splits cost at most an extra geometric summand.
Nothing is assumed about the number or relative sizes of the fibres.
-/

namespace Erdos195.Thin

open Finset Island Ray

variable {p : Plan} {f : ℕ ≃ ℤ} {G : ℕ → ℕ} {m i h : ℕ}

noncomputable def mass (G : ℕ → ℕ) (m h : ℕ) : ℝ :=
  (160*m+1) / ((G (2^h):ℝ)+1) + 1 / (2:ℝ)^h

private theorem reserve (hg : Monotone G) (hr : Remix p f) (ht : Hit p f G m i)
    (hi : 32*m ≤ i) {x y : ℕ} (hxy : x < y)
    (hx : p.H i x = h) (hy : p.H i y = h) :
    1 ≤ mass G m h * ((y:ℝ)-x) := by
  obtain ⟨k,s⟩ := split_exists (show (x:ℤ) ≠ y by omega)
  have hd : 2^k ≤ y-x := by
    have : 2^k ≤ ((x:ℤ)-y).natAbs := le_of_not_gt (fun hl => lt_irrefl k (s.low hl))
    omega
  have hd' : (0:ℝ) ≤ y-x := sub_nonneg.mpr (by exact_mod_cast hxy.le)
  unfold mass
  rw [add_mul]
  by_cases hk : k ≤ h
  · have h₁ := Diagonal.bound hg hr ht hi s (hx.trans hy.symm) hx hk
    have h₂ : G (2^h)+1 ≤ (160*m+1)*(y-x) := by
      have := Nat.mul_le_mul_left (160*m) hd
      rw [add_mul,one_mul]
      omega
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    rw [← Nat.cast_sub hxy.le]
    exact_mod_cast h₂
  · have h₂ := (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge hk)).trans hd
    apply le_add_of_nonneg_of_le (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul,one_mul]
    rw [← Nat.cast_sub hxy.le]
    exact_mod_cast h₂

private theorem pack (r : ℝ) (hr : 0 ≤ r) (s : Finset ℕ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x < y → 1 ≤ r*((y:ℝ)-x))
    (l u : ℕ) (hlu : l ≤ u) (hl : ∀ x ∈ s, l ≤ x) (hu : ∀ x ∈ s, x ≤ u) :
    (s.card:ℝ) ≤ 1 + r*((u:ℝ)-l) := by
  have hp : (0:ℝ) ≤ r*((u:ℝ)-l) :=
    mul_nonneg hr (sub_nonneg.mpr (by exact_mod_cast hlu))
  induction s using Finset.induction_on_min generalizing l with
  | empty => simp only [card_empty,Nat.cast_zero]; linarith
  | insert x s hx ih =>
    rw [card_insert_of_notMem (fun he => (hx x he).false),Nat.cast_add,Nat.cast_one]
    by_cases hn : s.Nonempty
    · let y := s.min' hn
      have hy : y ∈ s := min'_mem _ _
      have hly := hl _ (mem_insert_self _ _)
      have hyu := hu y (mem_insert_of_mem hy)
      have h₁ := hs x (mem_insert_self _ _) y (mem_insert_of_mem hy) (hx y hy)
      have h₂ := ih (fun a ha b hb => hs a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
        y hyu (fun _ hz => min'_le _ _ hz) (fun _ hz => hu _ (mem_insert_of_mem hz))
        (mul_nonneg hr (sub_nonneg.mpr (by exact_mod_cast hyu)))
      have h₃ := mul_le_mul_of_nonneg_left (show (l:ℝ) ≤ x by exact_mod_cast hly) hr
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      linarith

/-- A necessary finite-stage condition, even if the hitting family
is used only on this stage and thrown away afterwards. -/
theorem Hit.required (hg : Monotone G) (hr : Remix p f) (ht : Hit p f G m i)
    (hi : 32*m ≤ i) :
    1/2 ≤ ∑ h ∈ Icc (p.K i+1) (p.clock i).cost, mass G m h := by
  let W := (p.clock i).cost+1
  let T := Icc (p.K i+1) (p.clock i).cost
  let M := 2*W
  let s := range M
  let F (x : ℕ) := p.H i x
  have hs : ∑ h ∈ T, (#{x ∈ s | F x = h}:ℝ) = M := by
    have hall : ∀ x ∈ s, F x ∈ T := fun x _ => mem_Icc.mpr (p.bounds _ _)
    have heq : ∑ h ∈ T, #{x ∈ s | F x = h} = M := by
      rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem hall]
      exact card_range _
    exact_mod_cast heq
  have hc : (M:ℝ) ≤ ∑ h ∈ T, (1+mass G m h*M) := by
    conv => lhs; rw [← hs]
    apply sum_le_sum
    intro h _
    have hb := pack (mass G m h) (by unfold mass; positivity) {x ∈ s | F x = h}
      (fun x hx y hy => fun hxy =>
        reserve hg hr ht hi hxy (mem_filter.mp hx).2 (mem_filter.mp hy).2)
      0 M (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
      (fun _ hx => (mem_range.mp (mem_filter.mp hx).1).le)
    simpa only [Nat.cast_zero,sub_zero] using hb
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul] at hc
  have hW : (T.card:ℝ) ≤ W := by
    have : T.card ≤ W := by unfold T W; rw [Nat.card_Icc]; omega
    exact_mod_cast this
  have hM : (0:ℝ) < M := by unfold M W; positivity
  have hW' : (M:ℝ) = 2*W := by unfold M; push_cast; rfl
  change 1/2 ≤ ∑ h ∈ T, mass G m h
  apply le_of_mul_le_mul_right _ hM
  linarith

/-- Cofinally many successfully covered stages force divergence. -/
theorem hit_capacity (hg : Monotone G) (hr : Remix p f)
    (hc : ∀ N, ∃ i ≥ N, Hit p f G m i) : Capacity G := by
  intro hs
  have hgeo : Summable fun h : ℕ => 1/(2:ℝ)^h := by
    simpa only [one_div,inv_pow] using
      summable_geometric_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have hm : Summable (mass G m) := by
    unfold mass
    simpa only [← mul_div_assoc,mul_one] using (hs.mul_left (160*m+1:ℝ)).add hgeo
  obtain ⟨s,hsmall⟩ := summable_iff_vanishing.mp hm
    (Set.Iio (1/2)) (Iio_mem_nhds (by norm_num))
  obtain ⟨i,hi,ht⟩ := hc (s.sup id + 32*m)
  have hd : Disjoint (Icc (p.K i+1) (p.clock i).cost) s := by
    apply disjoint_left.mpr
    intro j hj hjs
    have : j ≤ s.sup id := le_sup (f := id) hjs
    have := (mem_Icc.mp hj).1
    have := p.big i
    omega
  exact (Set.mem_Iio.mp (hsmall _ hd)).not_ge (ht.required hg hr (by omega))

end Erdos195.Thin
