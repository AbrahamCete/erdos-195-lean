import Erdos195.RunEdge

/-!
# An upper Hölder bound from a one-sided Lipschitz bound

Even on a single arithmetic progression, a climb of at most one unit per
step can gain only two units in three steps if the labels contain no
strictly increasing four. Iterate at every ternary scale. Plateaux and
arbitrary downward jumps are allowed.
-/

namespace Erdos195.Climb

/-- The order restriction need hold only for progressions inside W. -/
def Clean (p : Ranking) (W : Finset ℤ) : Prop :=
  ∀ a b, a ∈ W → b ∈ W → 2*b-a ∈ W → 3*b-2*a ∈ W →
    p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

structure Slow (p : Ranking) (W : Finset ℤ) (x d : ℤ) (n : ℕ) : Prop where
  rise : ∀ i : ℕ, i < n → p (x+d*i+d) ≤ p (x+d*i)+1
  inside : ∀ i : ℕ, i ≤ n → x+d*i ∈ W

variable {p : Ranking} {W : Finset ℤ} {x d : ℤ} {n i j k : ℕ}

theorem Slow.init (h : Slow p W x d n) (hk : k ≤ n) : Slow p W x d k :=
  ⟨fun i hi => h.rise i (hi.trans_le hk),fun i hi => h.inside i (hi.trans hk)⟩

theorem Slow.shift (h : Slow p W x d n) (hi : i+k ≤ n) :
    Slow p W (x+d*i) d k := by
  constructor
  · intro t ht
    have hh := h.rise (i+t) (by omega)
    rw [Nat.cast_add,mul_add,← add_assoc] at hh
    exact hh
  · intro t ht
    have hh := h.inside (i+t) (by omega)
    rw [Nat.cast_add,mul_add,← add_assoc] at hh
    exact hh

private theorem scale (h4 : Clean p W) {s : ℤ} {b : ℕ}
    (hx : x ∈ W) (ha : x+s ∈ W) (hb : x+2*s ∈ W) (hc : x+3*s ∈ W)
    (h1 : p (x+s) ≤ p x+b)
    (h2 : p (x+2*s) ≤ p (x+s)+b)
    (h3 : p (x+3*s) ≤ p (x+2*s)+b) :
    p (x+3*s) ≤ p x+2*b := by
  by_contra! h
  have h' := h4 x (x+s)
  rw [show 2*(x+s)-x = x+2*s by ring, show 3*(x+s)-2*x = x+3*s by ring] at h'
  exact h' hx ha hb hc (by omega) (by omega) (by omega)

theorem power (h4 : Clean p W) (h : Slow p W x d (3^j)) :
    p (x+d*((3^j:ℕ):ℤ)) ≤ p x+2^j := by
  induction j generalizing x with
  | zero => simpa using h.rise 0 (by decide)
  | succ j ih =>
    rw [pow_succ 3] at h
    let m : ℕ := 3^j
    have h1 := ih (h.init (by omega))
    have h2 := ih (h.shift (i := m) (by unfold m;omega))
    have h3 := ih (h.shift (i := 2*m) (by unfold m;omega))
    change p (x+d*m+d*m) ≤ p (x+d*m)+2^j at h2
    change p (x+d*((2*m:ℕ):ℤ)+d*m) ≤ p (x+d*((2*m:ℕ):ℤ))+2^j at h3
    rw [show x+d*(m:ℤ)+d*m = x+2*(d*m) by ring] at h2
    rw [show d*((2*m:ℕ):ℤ) = 2*(d*m) by push_cast;ring,
      show x+2*(d*(m:ℤ))+d*m = x+3*(d*m) by ring] at h3
    rw [pow_succ 3,pow_succ' 2,show d*((3^j*3:ℕ):ℤ) = 3*(d*m) by unfold m;push_cast;ring]
    have hx : x ∈ W := by simpa using h.inside 0 (by omega)
    have ha := h.inside m (by unfold m;omega)
    have hb := h.inside (2*m) (by unfold m;omega)
    have hc := h.inside (3*m) (by unfold m;omega)
    rw [show d*((2*m:ℕ):ℤ) = 2*(d*m) by push_cast;ring] at hb
    rw [show d*((3*m:ℕ):ℤ) = 3*(d*m) by push_cast;ring] at hc
    exact scale h4 hx ha hb hc h1 h2 h3

theorem bound (h4 : Clean p W) (h : Slow p W x d n) (hn : n ≤ 3^j) :
    p (x+d*n) ≤ p x+2*2^j := by
  induction j generalizing x n with
  | zero =>
    have : n = 0 ∨ n = 1 := by rw [pow_zero] at hn;omega
    rcases this with rfl | rfl
    · simp
    · have h' := h.rise 0 (by decide)
      simp at h' ⊢
      omega
  | succ j ih =>
    let m : ℕ := 3^j
    rw [pow_succ 3] at hn
    rw [pow_succ 2]
    change n ≤ m*3 at hn
    by_cases h0 : n ≤ m
    · have := ih h h0
      omega
    have h1 : p (x+d*m) ≤ p x+2^j := power h4 (h.init (by unfold m at *;omega))
    by_cases h2 : n ≤ m*2
    · have hh := ih (h.shift (i := m) (k := n-m) (by omega)) (by change n-m ≤ m;omega)
      rw [add_assoc,← mul_add,← Nat.cast_add,Nat.add_sub_of_le (by omega)] at hh
      omega
    have h3 : p (x+d*m+d*m) ≤ p (x+d*m)+2^j :=
      power h4 (h.shift (i := m) (k := m) (by omega))
    have hh := ih (h.shift (i := m+m) (k := n-(m+m)) (by omega))
      (by change n-(m+m) ≤ m;omega)
    rw [add_assoc,← mul_add,← Nat.cast_add,Nat.add_sub_of_le (by omega),
      Nat.cast_add,mul_add,← add_assoc] at hh
    omega

end Erdos195.Climb
