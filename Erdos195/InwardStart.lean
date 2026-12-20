import Erdos195.InwardCascade

/-!
# Starting the cascade with no separation hypothesis

At finitely many levels the asymptotic phases are enough: we can
stock all required residue classes before the launch. Reflections
double the excess over a fixed threshold. A finite number of steps bridge the
gap between an ordinary record and the uniform transfer cost.
-/

namespace Erdos195.Inward.View

variable {K w : ℕ} {v : View K} {j T H F : ℤ} {n k : ℕ}

theorem stock (v : View K) (k : ℕ) : ∃ T : ℤ, ∃ t : ℕ, v.Low t T k := by
  classical
  let q : ℤ := 2^k
  have hq : 0 < q := by unfold q; positivity
  choose a ha he using (fun r => v.unbounded r q v.V hq)
  let S := Finset.Icc 0 (q-1)
  let T := S.sup (fun r => (v.u (a r)).natAbs)
  let t := S.sup (fun r => v.p (a r))
  refine ⟨T,t+1,fun r => ?_⟩
  have hr : r%q ∈ S := Finset.mem_Icc.mpr
    ⟨Int.emod_nonneg _ hq.ne',by have := Int.emod_lt_of_pos r hq; omega⟩
  have hm : (v.u (a (r%q))).natAbs ≤ T :=
    Finset.le_sup (f := fun z => (v.u (a z)).natAbs) hr
  have ht : v.p (a (r%q)) ≤ t := Finset.le_sup (f := fun z => v.p (a z)) hr
  obtain ⟨i,hi⟩ := he (r%q)
  refine ⟨a (r%q),by omega,⟨ha _,by omega⟩,i-r/q,?_⟩
  change _ = r+q*(i-r/q)
  rw [hi,mul_sub]
  have := Int.emod_add_mul_ediv r q
  omega

theorem High.lower (h : v.High n H k) (hm : T ≤ H) : v.High n T k := by
  intro r
  obtain ⟨a,ha,hu,he⟩ := h r
  exact ⟨a,ha,hm.trans hu,he⟩

private theorem reserve (v : View K) (k : ℕ) :
    ∃ L : ℤ, 1 ≤ L ∧ ∀ b, L ≤ v.u b → ∀ T : ℤ, L ≤ T → v.Low (v.p b) T k := by
  obtain ⟨T,t,h⟩ := v.stock k
  obtain ⟨U,hu⟩ := v.fence t
  let L := max 1 (max T (U+1))
  refine ⟨L,le_max_left _ _,fun b hb B hB r => ?_⟩
  have ht : t ≤ v.p b := by
    by_contra! h'
    have := hu b h'
    unfold L at *
    omega
  obtain ⟨a,ha,hw,he⟩ := h r
  exact ⟨a,ha.trans_le ht,⟨hw.1,hw.2.trans ((le_max_of_le_right (le_max_left _ _)).trans hB)⟩,he⟩

/-- Choose two low representatives exactly one residue period apart.
Their physical heights and their ranks are uniformly bounded. -/
private theorem twins (v : View K) (k : ℕ) :
    ∃ T : ℤ, 1 ≤ T ∧ ∀ b, T ≤ v.u b → ∀ r : ℤ,
      ∃ a z, v.p a < v.p b ∧ (v.V ≤ v.u a ∧ v.u a ≤ T) ∧ (∃ i : ℤ, a = r+2^k*i) ∧
        |z-a| = 2^k ∧ v.p (3*b-2*z) < v.p (3*b-2*a) := by
  classical
  let q : ℤ := 2^k
  have hq : 0 < q := by unfold q; positivity
  choose a ha he using (fun r => v.unbounded r q v.V hq)
  let S := Finset.Icc 0 (q-1)
  let t (r : ℤ) := max (v.p (a r)) (v.p (a r+q))
  let p := S.sup t
  obtain ⟨U,hu⟩ := v.fence (p+1)
  refine ⟨max 1 (U+1),le_max_left _ _,fun b hb r => ?_⟩
  have hr : r%q ∈ S := Finset.mem_Icc.mpr
    ⟨Int.emod_nonneg _ hq.ne',by have := Int.emod_lt_of_pos r hq; omega⟩
  let x := a (r%q)
  have ht : max (v.p x) (v.p (x+q)) ≤ p := Finset.le_sup (f := t) hr
  have ht' : p < v.p b := by
    by_contra! h'
    have := hu b (by omega)
    omega
  have h₁ := hu x (by omega)
  have h₂ := hu (x+q) (by omega)
  have h₃ : v.V ≤ v.u x := ha _
  have h₄ := v.mono (show x < x+q by omega)
  obtain ⟨i,hi⟩ := he (r%q)
  have hx : x = r+q*(i-r/q) := by
    unfold x
    rw [hi,mul_sub]
    have := Int.emod_add_mul_ediv r q
    omega
  rcases v.line.total (show 3*b-2*x ≠ 3*b-2*(x+q) by omega) with h|h
  · exact ⟨x+q,x,by omega,⟨by omega,by omega⟩,
      ⟨i-r/q+1,by change x+q = r+q*_; rw [mul_add,mul_one]; omega⟩,
      by change |x-(x+q)| = q; rw [abs_of_nonpos (by omega)]; omega,h⟩
  exact ⟨x,x+q,by omega,⟨h₃,by omega⟩,⟨i-r/q,hx⟩,by change |x+q-x| = q; rw [abs_of_nonneg (by omega)]; omega,h⟩

private theorem launch (h : v.Phase j) (k : ℕ) (allow : v.Allows (2*2^(k+1))) :
    ∃ L : ℤ, 1 ≤ L ∧ ∀ b, 2*L ≤ v.u b → b%2 ≠ j →
      (v.down j).High (v.p b) (2*v.u b-L) k := by
  obtain ⟨T,ht,hr⟩ := v.twins (k+1)
  obtain ⟨B,hb⟩ := h.sign
  obtain ⟨A,_,hA⟩ := room_cost K (2*2^(k+1)) (by positivity)
  let L := max (max T B) (A*v.d^(K+1))
  have he : T ≤ L := by unfold L; omega
  have hh : B ≤ L := by unfold L; omega
  have hn : A*v.d^(K+1) ≤ L := le_max_right _ _
  refine ⟨L,ht.trans he,fun b hu hp r => ?_⟩
  obtain ⟨a,z,ha,hw,⟨i,hi⟩,hz,hq⟩ := hr
    b (by omega) (2*b-(2*r+j))
  have hj := h.bit
  rw [show (2:ℤ)^(k+1)*i = 2*(2^k*i) by ring] at hi
  have hc := v.third a b
  have hd := v.fourth a b
  have hh' := v.pos
  have hg := hA v (2*b-a) allow (by omega) (by omega)
  have hy : 2*b-a < 3*b-2*a :=
    v.mono.lt_iff_lt.mp (by omega)
  have := abs_le.mp hz.le
  have hf := hg.nonminimal hy (by omega) (by omega) ((hb _ (by omega)).mpr (by omega))
    hq (by omega) (by omega) (by omega)
  have h₀ : v.p (2*b-a) < v.p b :=
    (v.line.total (by omega : b ≠ 2*b-a)).resolve_left (fun h' => v.free a b ha h' hf)
  have hx : 2*(r+2^k*(-i))+j = 2*b-a := by rw [mul_neg]; omega
  refine ⟨r+2^k*(-i),?_,?_, -i,rfl⟩
  · change v.p (2*(r+2^k*(-i))+j) < _
    rwa [hx]
  · change 2*v.u b-L ≤ v.u (2*(r+2^k*(-i))+j)
    rw [hx]; omega

theorem warm (v : View K) (u : Charge K w) (s : ℕ)
    (allow : v.Allows (2*2^(s+(w+10)+1))) :
    ∃ L : ℤ, 1 ≤ L ∧ ∀ (n : ℕ) (H F : ℤ), L ≤ F → 2*L ≤ H →
      2^w*F ≤ 2^s*(H-L) → v.Floor n F → v.High n H (s+(w+10)) → False := by
  induction s generalizing v with
  | zero =>
    obtain ⟨L,hl,hr⟩ := v.reserve (w+10)
    let U := max L ((v.d*2^(w+10))^(K+1))
    have hlu : L ≤ U := le_max_left _ _
    refine ⟨U,hl.trans hlu,fun n H F he hu hg hf hh => ?_⟩
    have fund : v.Funds F (w+10) := (le_max_right _ _).trans he
    rw [Nat.zero_add] at hh
    obtain ⟨b,hb,hm,_⟩ := hh 0
    rw [pow_zero,one_mul] at hg
    exact u.bounded (Net.time (hr b (by omega) F (hlu.trans he)) hb.le) fund hf (High.lower hh (by omega))
  | succ s ih =>
    obtain ⟨j,hj⟩ := v.settled
    have sub : v.Allows (2*2^(s+(w+10)+1)) := by
      exact allow.imp_right (fun h => le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega)) (by decide)) h)
    obtain ⟨T,ht,hr⟩ := launch hj (s+(w+10)) sub
    obtain ⟨U,hu,hc⟩ := ih (v.down j) sub
    let L := max T U
    have hl : T ≤ L := le_max_left _ _
    have hl' : U ≤ L := le_max_right _ _
    refine ⟨L,ht.trans hl,fun n H F he hv hg hf hh => ?_⟩
    have := hj.bit
    obtain ⟨b,hb,hm,hp⟩ := Net.pick hh (by omega) (show 0 ≤ 1-j ∧ 1-j < 2 by omega)
    have hhi := Net.time (hr b (by omega) (by omega)) hb.le
    apply hc n (2*v.u b-T) F (by omega) (by omega) _ (hf.down _) hhi
    rw [show (2:ℤ)^(s+1)*(H-L) = 2^s*(2*(H-L)) by ring] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))

def load (w : ℕ) : ℤ := 2*2^(w+(w+10)+1)

theorem Phase.prepare (h : v.Phase j) (u : Charge K w) (allow : v.Allows (load w)) :
    ∃ M : ℤ, 1 ≤ M ∧ ∀ b, M ≤ v.u b → b%2 ≠ j →
      (∀ a, v.p a < v.p b → a%2 = j → -v.u b ≤ v.u a) → False := by
  obtain ⟨T,ht,hr⟩ := launch h (w+(w+10)) allow
  obtain ⟨U,hu,hc⟩ := (v.down j).warm u w allow
  let M := 2*(T+U)
  refine ⟨M,by unfold M; omega,fun b hb hp hf => ?_⟩
  have hj := h.bit
  unfold M at hb
  apply hc (v.p b) (2*v.u b-T) (v.u b) (by omega) (by omega) _
    (fun a ha => hf (2*a+j) ha (by omega)) (hr b (by omega) hp)
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

end Erdos195.Inward.View
