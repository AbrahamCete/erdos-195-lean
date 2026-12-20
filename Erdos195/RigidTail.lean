import Erdos195.Remainder

/-! # The obstruction for arbitrary triple-free tail orders -/

namespace Erdos195

namespace TripleFreeTail

variable {p : Ranking} {n : ℕ} {R : RelationZ} {a b d x y : ℤ}

def Reversal (p : Ranking) (n : ℕ) (R : RelationZ) (f x y : ℤ) : Prop :=
  n ≤ p x ∧ n ≤ p y ∧ x%2 = f ∧ y%2 ≠ f ∧ R y x

/-- Only one pair can go against the parity separation on the ray. Both
endpoints are forced to be extremal relative to all distant points in
their own parity. -/
theorem rigidity_of_ray (h : TripleFreeTail p n R)
    (hs : ∃ M : ℤ, ∀ x ≥ M, n ≤ p x) :
    ∃ f M : ℤ, 0 ≤ f ∧ f < 2 ∧
      (∀ x y, n ≤ p x → M ≤ y → x < y → x%2 ≠ y%2 → (R x y ↔ x%2 = f)) ∧
      ∀ x y u v, Reversal p n R f x y → Reversal p n R f u v → x = u ∧ y = v := by
  obtain ⟨f,M,hf,hf',hcomp⟩ := h.distant_of_ray hs
  refine ⟨f,M,hf,hf',hcomp,?_⟩
  rintro x y u v ⟨hx,hy,hxf,hyf,hyx⟩ ⟨hu,hv,huf,hvf,hvu⟩
  constructor
  · by_contra hnu
    obtain ⟨z,hz,_,_,hpz,hr⟩ := h.not_both_last_of_ray hs hx hu hnu (by omega)
      (max M (max y v+1))
    rcases hr with hr | hr
    · exact (hcomp y z hy (by omega) (by omega) (by omega)).not.mpr hyf (h.trans hyx hr)
    · exact (hcomp v z hv (by omega) (by omega) (by omega)).not.mpr hvf (h.trans hvu hr)
  · by_contra hnv
    obtain ⟨z,hz,_,_,hpz,hr⟩ := h.rev.not_both_last_of_ray hs hy hv hnv (by omega)
      (max M (max x u+1))
    rcases hr with hr | hr
    · exact h.asymm (h.trans hr hyx)
        ((hcomp x z hx (by omega) (by omega) (by omega)).mpr hxf)
    · exact h.asymm (h.trans hr hvu)
        ((hcomp u z hu (by omega) (by omega) (by omega)).mpr huf)

theorem rigidity (h : TripleFreeTail p n R) (hp : Function.Injective p) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧
      ∀ x y u v, Reversal p n R f x y → Reversal p n R f u v → x = u ∧ y = v := by
  obtain ⟨f,_,hf,hf',_,he⟩ := h.rigidity_of_ray (full_ray hp n)
  exact ⟨f,hf,hf',he⟩

/-- The map (a,b) ↦ (2b−a,3b−2a) is invertible. Therefore one direction
of the exposed pairs has at most one pair. -/
theorem narrow (h : TripleFreeTail p n R) (hp : Function.Injective p)
    (hr : ∀ a b, Exposed p n a b → R (3*b-2*a) (2*b-a)) :
    Narrow p n 1 0 ∨ Narrow p n 1 1 := by
  obtain ⟨f,hf,hf',hu⟩ := h.rigidity hp
  have he (a b : ℤ) (hb : b%2 = 1-f) (hab : Exposed p n a b) :
      Reversal p n R f (2*b-a) (3*b-2*a) := by
    have := hab.1
    exact ⟨hab.2.2.2.1,hab.2.2.2.2,by omega,by omega,hr a b hab⟩
  suffices hh : Narrow p n 1 (1-f) by
    rcases show 1-f = 0 ∨ 1-f = 1 by omega with hi | hi
    · left; rwa [← hi]
    · right; rwa [← hi]
  by_cases q : Quiet p n (1-f)
  · exact q.narrow
  unfold Quiet at q
  push Not at q
  obtain ⟨a,b,hb,hab⟩ := q
  refine ⟨{a},{b},by simp,by simp,?_⟩
  intro u v hv huv
  have := hu _ _ _ _ (he a b hb hab) (he u v hv huv)
  simp only [Finset.mem_singleton]
  omega

end TripleFreeTail

/-- Any strict total order extending the given finite prefix and avoiding
ordered fours. The remainder need not be well-ordered or an enumeration. -/
structure Completion (p : Ranking) (n : ℕ) (R : RelationZ) : Prop extends Line R where
  agree : ∀ a b, p a < n → p a < p b → R a b
  free : ∀ a b, R a b → R b (2*b-a) → R (2*b-a) (3*b-2*a) → False

namespace Completion

variable {p : Ranking} {n : ℕ} {R : RelationZ}

theorem closed (h : Completion p n R) (hp : Function.Injective p) : Closed p n := by
  intro a b hab hbc hc
  by_contra! hcd
  have he : p (2*b-a) ≠ p (3*b-2*a) := hp.ne (by
    intro he
    have := show a = b by omega
    exact (ne_of_lt hab) (congrArg p this))
  exact h.free a b (h.agree _ _ (by omega) hab) (h.agree _ _ (by omega) hbc)
    (h.agree _ _ hc (by omega))

theorem reverse_pair (h : Completion p n R) (a b : ℤ) (he : Exposed p n a b) :
    R (3*b-2*a) (2*b-a) := by
  obtain ⟨he,hab,hb,hc,_⟩ := he
  exact (h.flip (by omega)).mpr (h.free a b (h.agree _ _ (by omega) hab)
    (h.agree _ _ hb (by omega)))

theorem affine (h : Completion p n R) (u v : ℤ) (hv : v ≠ 0) :
    Completion (fun x => p (u+v*x)) n (fun x y => R (u+v*x) (u+v*y)) := by
  refine ⟨h.toLine.pull (s := fun x => u+v*x)
    (fun _ _ h => mul_left_cancel₀ hv (add_left_cancel h)),fun _ _ => h.agree _ _,?_⟩
  intro x y hxy hyz hzw
  have ht := h.free _ _ hxy
  rw [show 2*(u+v*y)-(u+v*x) = u+v*(2*y-x) by ring,
      show 3*(u+v*y)-2*(u+v*x) = u+v*(3*y-2*x) by ring] at ht
  exact ht hyz hzw

theorem soft (h : Completion p n R) (hp : Function.Injective p)
    (ht : TripleFreeTail p n R) : Soft p n 1 := by
  refine ⟨h.closed hp,?_⟩
  intro k r
  have hz : zoom p k r = (fun x => p (r+2^k*x)) := by
    funext x
    unfold zoom
    rw [add_comm]
  have hi := zoom_inj hp k r
  rw [hz] at hi ⊢
  exact (ht.affine r (2^k) (by positivity)).narrow hi
    (h.affine r (2^k) (by positivity)).reverse_pair

end Completion

/-- Even allowing *all* total orders without triples on the remainder,
no sufficiently late prefix can have such a four-free completion. -/
theorem eventually_no_triple_free_tail {p : Ranking} (hp : Function.Injective p) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R, Completion p n R → ¬ TripleFreeTail p n R := by
  obtain ⟨N,hN⟩ := eventually_no_soft hp 1
  exact ⟨N,fun n hn _ h ht => hN n hn (h.soft hp ht)⟩

/-- For any fixed positive m, every sufficiently late prefix forces an
ordered triple of new points in *each* class modulo m, in every four-free
linear completion. In particular these triples can be made disjoint. -/
theorem outlying_triples {p : Ranking} (hp : Function.Injective p)
    (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R, Completion p n R →
      ∀ r : Fin m, ∃ a b : ℤ,
        a%(m:ℤ) = r.val ∧ b%(m:ℤ) = r.val ∧ (2*b-a)%(m:ℤ) = r.val ∧
        n ≤ p a ∧ n ≤ p b ∧ n ≤ p (2*b-a) ∧ R a b ∧ R b (2*b-a) := by
  let q (r : Fin m) (x : ℤ) := p (r.val+(m:ℤ)*x)
  have hi (r : Fin m) : Function.Injective (q r) := by
    intro x y he
    exact mul_left_cancel₀ (by omega : (m:ℤ) ≠ 0) (add_left_cancel (hp he))
  choose N hN using fun r => eventually_no_triple_free_tail (hi r)
  refine ⟨Finset.univ.sup N,?_⟩
  intro n hn R h r
  let A (x : ℤ) := (r.val:ℤ)+(m:ℤ)*x
  have hc := h.affine r.val m (by omega)
  have bad : ¬ TripleFreeTail (q r) n (fun x y => R (A x) (A y)) :=
    hN r n ((Finset.le_sup (f := N) (Finset.mem_univ r)).trans hn) _ hc
  by_contra ht
  apply bad
  refine ⟨hc.toLine,?_⟩
  intro a b ha hb hx hab hbx
  have hr (x : ℤ) : A x%(m:ℤ) = r.val := by
    unfold A
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  apply ht
  refine ⟨A a,A b,hr _,hr _,?_⟩
  rw [show 2*A b-A a = A (2*b-a) by unfold A; ring]
  exact ⟨hr _,ha,hb,hx,hab,hbx⟩

end Erdos195
