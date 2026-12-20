import Erdos195.StackRepeat

/-! # Incompatibility at one finite time, and the initial runway -/

namespace Erdos195.Stack.Tower

variable {V R H U F T j t : ℤ} {K s m L w n q : ℕ} {v : Tower K V R}

private theorem extend (c : Kit K s m L V R) (hk : w+5 ≤ L) (hr : R ≤ (2:ℤ)^w)
    (f : v.Phase n (w+4) m T H U j t) (q : ℕ) :
    ∃ x, v.p x < n ∧ T+q ≤ v.u x := by
  induction q generalizing v T H U j t with
  | zero =>
    have := c.pos
    obtain ⟨x,hx,he,_⟩ := (f.pair.rows 0 le_rfl (by decide)).one (by omega)
    have ht := c.start.trans (Low.scale f.low c.pos)
    have := mul_le_mul_of_nonneg_right c.big (show 0 ≤ T by omega)
    have := f.large
    have := he.1
    exact ⟨x,hx,by omega⟩
  | succ q ih =>
    obtain ⟨ht,P,Q,i,u,h⟩ := f.advance c hk hr
    obtain ⟨x,hx,hx'⟩ := ih h
    change 2*U+q ≤ v.u (2*x+j) at hx'
    exact ⟨2*x+j,hx,by omega⟩

theorem blocked (c : Kit K s m L V R) (hk : w+5 ≤ L) (hr : R ≤ (2:ℤ)^w)
    (lo : v.Low n T (w+5) m) (hf : v.Floor n T)
    (hs : Narrow R H U) (hh : R*T ≤ H) (hi : v.High n H U (w+5) m) : False := by
  obtain ⟨_,_,f⟩ := kickoff lo hf hs hh hi
  obtain ⟨M,hm⟩ := v.fence n
  obtain ⟨x,hx,hu⟩ := extend c hk hr f (M-T+1).toNat
  have := hm x hx
  omega

/-- All representatives can be fixed in advance, before every sufficiently
high centre, with room for their separation test. -/
theorem reserve (v : Tower K V R) (k m : ℕ) : ∃ T : ℤ, ∃ t : ℕ,
    1 ≤ T ∧ v.Low t T k m ∧ ∃ N : ℤ, T ≤ N ∧ R*T ≤ N ∧
      ∀ b, N ≤ v.u b → t ≤ v.p b := by
  obtain ⟨Y,t,h⟩ := v.stock k m
  obtain ⟨B,hb⟩ := v.fence t
  let T := max Y 1
  refine ⟨T,t,le_max_right _ _,Net.change h (fun x hx =>
    ⟨hx.1,hx.2.trans (le_max_left _ _)⟩),max T (max (R*T) (B+1)),by omega,by omega,?_⟩
  exact fun b h₀ => le_of_not_gt (fun hm => by have := hb b hm; omega)

theorem early {k e : ℕ} {P : ℤ → Prop} (c : Kit K s m L V R)
    (hk : k+1 ≤ L) (lo : v.Low e T (k+1) m)
    (hj : 0 ≤ j ∧ j < 2) (thin : Thin K (Hit v.p v.u V R j P)) :
    ∃ E : Finset ℤ, E.card ≤ m ∧ ∀ b, b ∉ E → b%2 ≠ j → R*T ≤ v.u b →
      P (v.u b) → e ≤ v.p b →
      (v.down j).High (v.p b) (2*v.u b-T) (2*v.u b) k m := by
  obtain ⟨E,he,hg⟩ := lo.rich c hk thin
  refine ⟨E,he,?_⟩
  intro b hn hz hu hp ht
  apply (hg b hn).images hj le_rfl le_rfl c.start
  intro a ha he hi bad
  have hs : Beacon.Safe v.p a b := Classical.byContradiction (fun h => bad
    ⟨hi,hz,he.1,(mul_le_mul_of_nonneg_left he.2
      (by have := c.big; omega : 0 ≤ R)).trans hu,hp,h⟩)
  exact hs.1 (ha.trans_le ht)

theorem warm (v : Tower K V R) (c : Kit K s m L V R) (hr : R ≤ (2:ℤ)^w)
    (q : ℕ) (hk : q+(w+5) ≤ L) : ∃ M : ℤ, 1 ≤ M ∧ ∀ (n : ℕ) (H U F : ℤ),
      M ≤ F → 2*M ≤ H → R*F ≤ 2^q*(H-M) → Narrow R H U →
      v.Floor n F → v.High n H U (q+(w+5)) m → False := by
  induction q generalizing v with
  | zero =>
    obtain ⟨T,t,_,lo,N,hT,_,ht⟩ := v.reserve (w+5) m
    have := c.pos
    have := c.start.trans (Low.scale lo c.pos)
    refine ⟨N,by omega,?_⟩
    intro n H U F he hu hg hs hf hh
    rw [Nat.zero_add] at hk hh
    obtain ⟨b,hb,hb',_⟩ := (hh 0).one (by omega)
    have hn := (ht b (by have := hb'.1; omega)).trans hb.le
    rw [pow_zero,one_mul] at hg
    apply blocked c hk hr _ hf hs (by omega) hh
    exact Net.change (Net.time lo hn) (fun _ hx => ⟨hx.1,hx.2.trans (by omega)⟩)
  | succ q ih =>
    obtain ⟨T,t,hT,lo,N,hN,h₁,ht⟩ := v.reserve (q+(w+5)+1) m
    have hk' : q+(w+5)+1 ≤ L := by omega
    choose D hd g using fun i => ih (v.down i) (by omega)
    let M := max N (max (D 0) (D 1))
    have hm : N ≤ M := le_max_left _ _
    have := c.pos
    refine ⟨M,by omega,?_⟩
    intro n H U F he hu hg hs hf hh
    rw [show q+1+(w+5)=q+(w+5)+1 by omega] at hh
    obtain ⟨j,hj,h⟩ := v.base hs
    have hj' : D j ≤ M := by
      rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> unfold M <;> omega
    obtain ⟨E,hE,hg'⟩ := early c hk' lo hj h
    obtain ⟨b,⟨hb,hb',hz⟩,hn⟩ := (hh (1-j)).pick (by omega : m < 14*m) hE
    have hB := hb'.1
    have hr' : R*T ≤ v.u b := by omega
    have high := hg' b hn (by have := hz.even; omega) hr' hb' (ht b (by omega))
    apply g j n (2*v.u b-T) (2*v.u b) F (by omega) (by omega) _
      (narrow c.big hT hr') (hf.down _) (Net.time high hb.le)
    rw [show (2:ℤ)^(q+1)*(H-M) = 2^q*(2*(H-M)) by ring] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))

end Erdos195.Stack.Tower
