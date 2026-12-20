import Erdos195.Replenish

/-!
# Every sufficiently late cut fails the binary-tail criterion

This is a finite obstruction with no bound on the number, order, or size of
the new points, and no requirement that any earlier cut was safe. In
particular, changing the preference at every node at every step cannot
rescue a cofinal chain of safe cuts.
-/

namespace Erdos195

namespace Cascade.View

variable {v : View} {t T R : ℕ}

theorem Late.mono (ht : v.Late t T) (h : T ≤ R) : v.Late t R :=
  fun x hx => ht x (h.trans hx)

/-- Early low representatives mod 32(K+1) and late high representatives mod 4
cannot coexist in a good cut. -/
theorem barren (h₀ : Room v.p v.n v.D v.axis)
    (h₁ : ∀ i, Room (v.down i).p v.n v.D (v.down i).axis)
    (hn : v.Net t T 5) (ht : v.Late t R)
    (hR : 2*T < R) (hlarge : v.D ≤ 1 ∨ 3*T < R) (hh : v.Rich R 2) : False := by
  obtain ⟨f,hf⟩ := fast_exists v h₀
  let U := v.down (1-f)
  obtain ⟨g,hg⟩ := fast_exists U (h₁ _)
  have := hf.lo
  have := hf.hi
  have := hg.lo
  have := hg.hi
  obtain ⟨a,ha,ha',_⟩ := ((hh.down (1-f)).down (1-g)) 0
  obtain ⟨y,⟨hy,hy'⟩,hmax⟩ := U.largest (fun u => u%2 ≠ g)
    ⟨2*a+(1-g),ha,by omega⟩
  have hpeak : U.Peak g y := ⟨hy',hy,hmax⟩
  have hmy : R ≤ U.m y := ha'.trans (hmax _ ha (by omega))
  have hU : U.Stock g (U.m y) :=
    hpeak.stock hg (hn.down (1-f)) ((ht.down (1-f)) y hmy) (by omega) (Or.inr (by omega)) (by omega)
  have hsp := supply_of_stock hf hg hpeak hU (t := t) (T := T)
    (fun x hx => (ht.down (1-f)) x (hmy.trans hx.le)) (by omega) le_rfl
  obtain ⟨z,⟨hz,hz'⟩,hm⟩ := v.largest (fun u => u%2 ≠ f)
    ⟨2*y+(1-f),hy,by omega⟩
  have hmz : R ≤ v.m z := hmy.trans (hm _ hy (by omega))
  exact no_engine (v := v) (f := f) (z := z) (t := t) (T := T)
    ⟨hf,hn,⟨hz',hz,hm⟩,by omega,by omega,ht.mono hmz,hsp⟩

end Cascade.View

variable {p : Ranking} {t T R n : ℕ}

/-- An explicit finite obstruction even allowing K by K rectangles of
incorrect prescriptions, chosen separately at each node. -/
theorem finite_cascade_with_errors (hp : Function.Injective p) (K : ℕ)
    (hn : ∀ r : ℤ, ∃ a : ℤ, p a < t ∧ a.natAbs ≤ T ∧
        ∃ i : ℤ, a = r+32*((K:ℤ)+1)*i)
    (ht : ∀ x : ℤ, R ≤ x.natAbs → t ≤ p x) (hR : 2*T < R)
    (hh : ∀ r : ℤ, ∃ a : ℤ, p a < n ∧ R ≤ a.natAbs ∧ a%4 = r%4) :
    ¬ Soft p n K := by
  intro h
  let v : Cascade.View := ⟨p,n,finite_pre hp n,0,K,id,Cascade.Policy.ordinary hp h,
    fun _ _ => rfl,fun _ _ => rfl⟩
  apply Cascade.View.barren (v := v) (t := t) (T := T) (R := R) (.inl (by change 0 ≤ (1:ℕ); decide))
    (fun _ => .inl (by change 0 ≤ (1:ℕ); decide)) ?_ ht hR (.inl (by change 0 ≤ (1:ℕ); decide))
  · intro r
    obtain ⟨a,ha,ha',hr⟩ := hh r
    exact ⟨a,ha,ha',(a-r)/4,by norm_num; omega⟩
  · intro r
    obtain ⟨a,ha,ha',i,hi⟩ := hn r
    exact ⟨a,ha.le,ha',i,by simpa [v,Cascade.View.w] using hi⟩

/-- Only one early small representative of each class mod 32 and one
old far representative of each class mod 4 are needed. Everything else
inside the cut is unconstrained. -/
theorem finite_cascade (hp : Function.Injective p)
    (hn : ∀ r : ℤ, ∃ a : ℤ, p a < t ∧ a.natAbs ≤ T ∧ a%32 = r%32)
    (ht : ∀ x : ℤ, R ≤ x.natAbs → t ≤ p x) (hR : 2*T < R)
    (hh : ∀ r : ℤ, ∃ a : ℤ, p a < n ∧ R ≤ a.natAbs ∧ a%4 = r%4) :
    ¬ Good p n := by
  intro h
  refine finite_cascade_with_errors hp 0 ?_ ht hR hh h.soft
  intro r
  obtain ⟨a,ha,ha',hr⟩ := hn r
  exact ⟨a,ha,ha',(a-r)/32,by norm_num; omega⟩

theorem eventually_no_soft (hp : Function.Injective p) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ Soft p n K := by
  let T := 16*(K+1)
  obtain ⟨t,ht⟩ := horizon p T
  obtain ⟨B,hB⟩ := radius hp t
  let R := B+2*T+1
  obtain ⟨N,hN⟩ := horizon p (R+3)
  refine ⟨N,?_⟩
  intro n hn
  apply finite_cascade_with_errors hp K (t := t) (T := T) (R := R) ?_
    (fun x hx => hB x (by unfold R at hx; omega)) (by unfold R; omega)
  · intro r
    exact ⟨R+(r-R)%4, (hN _ (by omega)).trans_le hn, by omega, by omega⟩
  · intro r
    let m : ℤ := 32*((K:ℤ)+1)
    let a := (r+(T:ℤ))%m-T
    have hm : 0 < m := by unfold m; omega
    have ha : a.natAbs ≤ T := by
      have := Int.emod_nonneg (r+(T:ℤ)) hm.ne'
      have := Int.emod_lt_of_pos (r+(T:ℤ)) hm
      unfold a
      unfold m T at *
      omega
    refine ⟨a,ht a ha,ha,-((r+(T:ℤ))/m),?_⟩
    have := Int.emod_add_mul_ediv (r+(T:ℤ)) m
    change (r+(T:ℤ))%m-T = r+m*(-((r+(T:ℤ))/m))
    rw [mul_neg]
    omega

/-- Every sufficiently late closed cut has a node with *both* directions
too large to fit inside K by K rectangles. -/
theorem eventually_wide (hp : Function.Injective p) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, Closed p n →
      ∃ k r, ¬ Narrow (zoom p k r) n K 0 ∧ ¬ Narrow (zoom p k r) n K 1 := by
  obtain ⟨N,hN⟩ := eventually_no_soft hp K
  refine ⟨N,fun n hn hc => ?_⟩
  by_contra! h
  apply hN n hn
  exact ⟨hc,fun k r => or_iff_not_imp_left.mpr (h k r)⟩

/-- Only finitely many cuts of any injective ranking can pass the criterion. -/
theorem eventually_no_good (hp : Function.Injective p) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ Good p n := by
  obtain ⟨N,hN⟩ := eventually_no_soft hp 0
  exact ⟨N,fun n hn h => hN n hn h.soft⟩

/-- The order on the infinite remainder may be rechosen independently
at each cut and separately at every node. -/
theorem eventually_no_binary (hp : Function.Injective p) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ Safe p n := by
  obtain ⟨N,hN⟩ := eventually_no_good hp
  exact ⟨N,fun n hn hs => hN n hn (hs.good hp)⟩

/-- Thus every sufficiently late cut of an avoiding enumeration has a
conflict, not merely an unbounded sequence of runs of such cuts. -/
theorem eventually_incompatible (f : ℕ ≃ ℤ) (hf : ¬ HasMonotoneAP f 4) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ Compatible f.symm n := by
  obtain ⟨N,hN⟩ := eventually_no_good f.symm.injective
  exact ⟨N,fun n hn hc =>
    hN n hn ⟨closed_of_fourFree f.symm.injective ((fourFree_iff f).mpr hf) n,hc⟩⟩

end Erdos195
