import Erdos195.Prefix
import Mathlib.Tactic.Linarith

/-!
# Dyadic comparisons far beyond the prescribed strides

`Flat` tests only the short adjacent comparisons. `Across` asks
for control of odd chords, which may have quite different length.
Both endpoints are required to lie in the stated spatial band.
-/

namespace Erdos195.Chord

def Band (L U x : ℤ) := L ≤ x ∧ x ≤ U

def Fast (p : Ranking) (d x : ℤ) := p x < p (x+d)

def Dyadic (d : ℤ) := ∃ k : ℕ, d = 2^k

theorem Dyadic.twice {d : ℤ} (h : Dyadic d) : Dyadic (2*d) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k+1,(pow_succ' _ _).symm⟩

def Flat (p : Ranking) (L U D : ℤ) := ∀ (x d : ℤ), Band L U x → 0 < d → Dyadic d → d ≤ D →
  (Fast p d x ↔ ¬ Fast p d (x+d))

/-- Only four-term progressions inside the tested band, and only
those with small dyadic part of the step, are needed. -/
def Guard (p : Ranking) (L U D : ℤ) := ∀ b y x a d z : ℤ,
  Band L U b → Band L U y → Band L U x → Band L U a → Dyadic d → d < D →
  z%2 = 1 → y = x+d*z → b = 2*y-x → a = 2*x-y →
  p b < p y → p y < p x → p x < p a → False

def Across (p : Ranking) (L U d G : ℤ) := ∀ (x y z : ℤ), Band L U x → Band L U y →
  y = x+d*z → z%2 = 1 → |z| ≤ G → Fast p d x → p x < p y

variable {p : Ranking} {L U D d x y z G : ℤ}

theorem Band.shrink {L' U' : ℤ} (h : Band L U x) (hl : L' ≤ L) (hu : U ≤ U') :
    Band L' U' x := ⟨hl.trans h.1,h.2.trans hu⟩

theorem Guard.of_free (h4 : FourFree p) : Guard p L U D := by
  intro b y x a _ _ _ _ _ _ _ _ _ _ eb ea h₁ h₂ h₃
  have hh := h4 b y h₁
  rw [show 2*y-b = x by omega,show 3*y-2*b = a by omega] at hh
  exact hh h₂ h₃

theorem Guard.restrict {L' U' D' : ℤ} (h : Guard p L U D)
    (hl : L ≤ L') (hu : U' ≤ U) (hd : D' ≤ D) : Guard p L' U' D' := by
  intro b y x a d z hb hy hx ha ht he
  exact h b y x a d z (hb.shrink hl hu) (hy.shrink hl hu) (hx.shrink hl hu)
    (ha.shrink hl hu) ht (he.trans_le hd)

theorem Flat.weaken {D' : ℤ} (h : Flat p L U D) (hd : D' ≤ D) : Flat p L U D' :=
  fun x d ha hb hc ht => h x d ha hb hc (ht.trans hd)

private theorem follow (h : Flat p L U D) (hd : 0 < d) (pd : Dyadic d) (he : d ≤ D)
    (hx : Band L U x) (n : ℕ) (hy : x+d*n ≤ U) :
    Fast p d (x+d*n) ↔ if n%2 = 0 then Fast p d x else ¬ Fast p d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc] at hy ⊢
    have hj : Band L U (x+d*n) := ⟨hx.1.trans (le_add_of_nonneg_right (by positivity)),
      by omega⟩
    have ht := h _ _ hj hd pd he
    have hh := ih hj.2
    by_cases hn : n%2 = 0
    · simp only [hn,↓reduceIte] at hh
      rw [ite_eq_right (by omega : ¬ (n+1)%2 = 0)]
      tauto
    · rw [ite_eq_right hn] at hh
      rw [ite_eq_left (by omega : (n+1)%2 = 0)]
      tauto

theorem Flat.phase (h : Flat p L U D) (hd : 0 < d) (pd : Dyadic d) (he : d ≤ D)
    (hx : Band L U x) (hy : Band L U y) (hr : y = x+d*z) :
    Fast p d y ↔ if z%2 = 0 then Fast p d x else ¬ Fast p d x := by
  by_cases hn : 0 ≤ z
  · have eq : x+d*z.toNat = y := by rw [Int.toNat_of_nonneg hn,hr]
    have hh := follow h hd pd he hx z.toNat (by rw [eq]; exact hy.2)
    rw [eq] at hh
    split_ifs at hh ⊢ <;> omega
  · have eq : y+d*(-z).toNat = x := by rw [Int.toNat_of_nonneg (by omega),hr]; ring
    have hh := follow h hd pd he hy (-z).toNat (by rw [eq]; exact hx.2)
    rw [eq] at hh
    split_ifs at hh ⊢ <;> first | omega | tauto

theorem Flat.toggle (h : Flat p L U D) (hd : 0 < d) (pd : Dyadic d) (he : d ≤ D)
    (hx : Band L U x) (hy : Band L U y) (hr : y = x+d*z) (ho : z%2 = 1) :
    Fast p d y ↔ ¬ Fast p d x := by
  rw [h.phase hd pd he hx hy hr,ite_eq_right (by omega : ¬ z%2 = 0)]

theorem Flat.preserve (h : Flat p L U D) (hd : 0 < d) (pd : Dyadic d) (he : d ≤ D)
    (hx : Band L U x) (hy : Band L U y) (hr : y = x+2*d*z) :
    Fast p d y ↔ Fast p d x := by
  rw [h.phase hd pd he hx hy (show y = x+d*(2*z) by rw [hr]; ring),
    ite_eq_left (by omega : (2*z)%2 = 0)]

theorem Flat.unit (h : Flat p L U D) (hp : Function.Injective p)
    (hd : 0 < d) (pd : Dyadic d) (he : d ≤ D) : Across p L U d 1 := by
  intro x y z hx hy hr ho hu hf
  rcases abs_le.mp hu with ⟨_,_⟩
  rcases (show z = 1 ∨ z = -1 by omega) with hz|hz
  · simpa only [hr,hz,mul_one,Fast] using hf
  · have hn := (h.toggle hd pd he hx hy hr ho).not.mpr (not_not.mpr hf)
    have hne : p x ≠ p y := hp.ne (by rw [hr,hz]; simp; omega)
    rw [hz,mul_neg_one] at hr
    unfold Fast at hn
    rw [show y+d = x by omega] at hn
    omega

end Erdos195.Chord
