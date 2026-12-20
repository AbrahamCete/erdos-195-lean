import Erdos195.TwoSidedFan
import Erdos195.Probe

/-!
# Reading a priority on a bounded ray

The two tests of cleanliness below are disjoint: triples across zero
are not tested. No condition on the order outside [-9M,9M] is used.
-/

namespace Erdos195

def CleanRays (p : Ranking) (n : ℕ) (R : RelationZ) : Prop :=
  ∀ a b, n ≤ p a → n ≤ p b → n ≤ p (2*b-a) →
    (0 < a ∧ 0 < 2*b-a ∨ a < 0 ∧ 2*b-a < 0) →
    R a b → R b (2*b-a) → False

/-- Only four-term progressions in the indicated window are tested. -/
structure Window (p : Ranking) (n : ℕ) (R : RelationZ) (B : ℤ) : Prop extends Line R where
  agree : ∀ a b, p a < n → p a < p b → R a b
  free : ∀ a b, InBox (-B) B a → InBox (-B) B (3*b-2*a) →
    R a b → R b (2*b-a) → R (2*b-a) (3*b-2*a) → False

/-- Hypotheses for the local obstruction. -/
structure Lab (p : Ranking) (n : ℕ) (R : RelationZ) (M : ℤ) : Prop where
  pos : 0 < M
  bounded : BoundedCut p n M
  order : Window p n R (5*M)
  right : CleanOn p n R 1 (9*M)
  left : CleanOn p n R (-(9*M)) (-1)

variable {p : Ranking} {n : ℕ} {R : RelationZ} {M e : ℤ}

theorem Completion.window (h : Completion p n R) (B : ℤ) : Window p n R B :=
  ⟨h.toLine,h.agree,fun a b _ _ => h.free a b⟩

theorem Lab.side (h : Lab p n R M) (he : e = 1 ∨ e = -1) :
    CleanOn (fun x => p (e*x)) n (fun x y => R (e*x) (e*y)) 1 (9*M) := by
  rcases he with rfl | rfl
  · simpa using h.right
  · refine ⟨h.order.toLine.pull (s := fun x => -1*x) (by intro x y he; dsimp at he; omega),?_⟩
    intro x y hx hy hz ha hb hc hxy hyz
    rw [show -1*(2*y-x) = 2*(-1*y)-(-1*x) by ring] at hc hyz
    unfold InBox at *
    exact h.left.free _ _ (by unfold InBox; omega) (by unfold InBox; omega)
      (by unfold InBox; omega) ha hb hc hxy hyz

theorem Lab.new (h : Lab p n R M) (he : e = 1 ∨ e = -1) (x : ℤ) (hx : M < e*x) :
    n ≤ p x := by
  by_contra! hbad
  have := h.bounded _ hbad
  unfold InBox at this
  rcases he with rfl | rfl <;> omega

/-- For an unbroken chord the padding is one more step. When its
initial point precedes the unbroken interval we need two more steps. -/
def Lit (M u v : ℤ) : Prop :=
  0 < u ∧ u < v ∧ M < v ∧ ((M < u ∧ 2*v-u ≤ 9*M) ∨ 3*v-2*u ≤ 9*M)

theorem CleanOn.inspect (h : CleanOn p n R 1 (9*M)) (hM : 0 < M)
    (out : ∀ x, M < x → n ≤ p x) (c d : ℤ) (hd : 0 < d) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ ∀ x y, n ≤ p (c+d*x) →
      Lit M (c+d*x) (c+d*y) → x%2 ≠ y%2 →
      (R (c+d*x) (c+d*y) ↔ x%2 = f) := by
  let L := (M-c)/d+1
  let H := (9*M-c)/d
  have low (x : ℤ) : L ≤ x ↔ M < c+d*x := by
    unfold L
    rw [Int.add_one_le_iff,Int.ediv_lt_iff_lt_mul hd,mul_comm x]
    omega
  have high (x : ℤ) : x ≤ H ↔ c+d*x ≤ 9*M := by
    unfold H
    rw [Int.le_ediv_iff_mul_le hd,mul_comm x]
    omega
  let Q : RelationZ := fun x y => R (c+d*x) (c+d*y)
  have hs : Segment Q L H := by
    refine ⟨h.toLine.pull (s := fun i => c+d*i)
      (fun _ _ he => mul_left_cancel₀ hd.ne' (add_left_cancel he)),?_⟩
    intro x t hx ht hu
    have hl := (low x).mp hx
    have hh := (high _).mp hu
    have h₁ : c+d*(x+t) = c+d*x+d*t := by ring
    have h₂ : c+d*(x+2*t) = c+d*x+2*(d*t) := by ring
    have h₃ : 0 < d*t := mul_pos hd ht
    have he := h.turn (x := c+d*x) (y := c+d*(x+t))
      (by unfold InBox; omega) (by unfold InBox; omega) (by unfold InBox; omega)
      (out _ hl) (out _ (by omega)) (out _ (by omega)) (by omega)
    rw [show 2*(c+d*(x+t))-(c+d*x) = c+d*(x+2*t) by ring] at he
    exact he
  obtain ⟨f,hf,hf',he⟩ := hs.parity
  refine ⟨f,hf,hf',?_⟩
  intro x y hx hlit hp
  obtain ⟨hx',hxy,hy,hu⟩ := hlit
  have hlt : x < y := lt_of_mul_lt_mul_left (by omega : d*x < d*y) hd.le
  change Q x y ↔ _
  rcases hu with ⟨hv,hu⟩ | hu
  · have hh : 2*y-x ≤ H := by rw [high,show c+d*(2*y-x) = 2*(c+d*y)-(c+d*x) by ring]; omega
    rw [hs.odd ((low x).mpr hv) hlt hp hh,he _ ((low x).mpr hv) (by omega)]
  · have hh : 2*(2*y-x)-y ≤ H := by
      rw [high,show c+d*(2*(2*y-x)-y) = 3*(c+d*y)-2*(c+d*x) by ring]
      omega
    have hv := (low y).mpr hy
    have ht := h.turn (x := c+d*x) (y := c+d*y)
      (by unfold InBox; omega) (by unfold InBox; omega) (by unfold InBox; omega)
      hx (out _ hy) (out _ (by omega)) (by omega)
    rw [show 2*(c+d*y)-(c+d*x) = c+d*(2*y-x) by ring] at ht
    change Q x y ↔ ¬ Q y (2*y-x) at ht
    rw [ht,hs.odd hv (by omega : y < 2*y-x) (by omega) hh,he _ hv (by omega)]
    omega

namespace Cascade.Beam

/-- The measured coordinate of a point in the view is its actual value. -/
structure Sound (s : Beam) (p : Ranking) (n : ℕ) : Prop where
  old : ∀ x, x ∈ s.S ↔ p (s.u x) < n
  slope : ∃ c d : ℤ, 0 < d ∧ ∀ x, s.u x = c+d*x

structure Signal (s : Beam) (R : RelationZ) (M e f : ℤ) : Prop where
  lo : 0 ≤ f
  hi : f < 2
  inspect : ∀ x y, x ∉ s.S → Lit M (e*s.u x) (e*s.u y) → x%2 ≠ y%2 →
    (R (s.u x) (s.u y) ↔ x%2 = f)

variable {s : Beam}

theorem Sound.seen (h : s.Sound p n) (k : ℕ) (r : ℤ) : (s.seen k r).Sound p n := by
  obtain ⟨c,d,hd,he⟩ := h.slope
  refine ⟨fun _ => h.old _,c+d*r,d*2^k,by positivity,?_⟩
  intro x
  change s.u (2^k*x+r) = _
  rw [he]
  ring

theorem Sound.inj (h : s.Sound p n) : Function.Injective s.u := by
  obtain ⟨c,d,hd,hv⟩ := h.slope
  intro x y he
  rw [hv,hv] at he
  exact mul_left_cancel₀ hd.ne' (add_left_cancel he)

theorem Sound.signal (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1) :
    ∃ f, s.Signal R M e f := by
  obtain ⟨c,d,hd,hv⟩ := h.slope
  have out (u : ℤ) (hu : M < u) : n ≤ p (e*u) :=
    w.new he _ (by rcases he with rfl | rfl <;> omega)
  obtain ⟨f,hf,hf',hc⟩ := (w.side he).inspect w.pos out (e*c) d hd
  refine ⟨f,hf,hf',?_⟩
  intro x y hx hlit hp
  have inv (a : ℤ) : e*c+d*(e*a) = e*s.u a := by rw [hv]; ring
  have dbl (a : ℤ) : e*(e*s.u a) = s.u a := by rcases he with rfl | rfl <;> simp
  have even (a : ℤ) : e*a%2 = a%2 := by rcases he with rfl | rfl <;> omega
  specialize hc (e*x) (e*y)
  rw [inv,inv,dbl,dbl,even,even] at hc
  exact hc (le_of_not_gt (fun hm => hx ((h.old x).mpr hm))) hlit hp

end Cascade.Beam
end Erdos195
