import Erdos195.CapstanNine

/-!
# One anchor and a rank peak for a whole family of tests

For each multiplier k the first lift uses a block of nine multiples
of nine. At least one of the pullbacks 6t, 4t must fall below the peak.
A monochromatic triple of such pullbacks forces an internal four.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge

def Quiet (q : Ray) (n : ℕ) : Prop :=
  ∀ u, n ≤ u → u ≤ 6*n → q u < q (2*u) → q (2*u) < q (3*u) → False

def Stop (q : Ray) (n : ℕ) : Prop :=
  ∀ s g, n ≤ s → 0 < g →
    q s < q (s+g) → q (s+g) < q (s+g+g) → q (s+g+g) < q (s+g+g+g) → False

structure Peak (q : Ray) (n y : ℕ) : Prop where
  lo : 3*n ≤ y
  hi : y ≤ 6*n
  cap : ∀ z, 3*n ≤ z → z ≤ 6*n → q z ≤ q y

/-- At most seventeen positive offsets. Only the remainder of twice
the maximizer modulo nine enters in the first nine offsets. -/
def Test (y k f : ℕ) : Prop :=
  (∃ i, 1 ≤ i ∧ i ≤ 9 ∧ f + (2*y)%9 = 9*(i*k)) ∨
  (∃ h, 1 ≤ h ∧ h ≤ 4 ∧ (f = 4*(h*k) ∨ f = 6*(h*k)))

def Rise (q : Ray) (n f : ℕ) : Prop :=
  ∀ u, n ≤ u → u ≤ 6*n → q u < q (2*u+f)

variable {q : Ray} {n y k f u i : ℕ}

theorem Test.bounds (e : Test y k f) (p : 0 < k) : 1 ≤ f ∧ f ≤ 81*k := by
  rcases e with ⟨i,a,b,h⟩ | ⟨i,a,b,h⟩
  · have l := Nat.mul_le_mul_right k a
    have r := Nat.mul_le_mul_right k b
    omega
  · have l := Nat.mul_le_mul_right k a
    have r := Nat.mul_le_mul_right k b
    omega

theorem peak (q : Ray) (n : ℕ) : ∃ y, Peak q n y := by
  have i : (Finset.Icc (3*n) (6*n)).Nonempty :=
    ⟨3*n, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨y,h,r⟩ := Finset.exists_max_image _ q i
  exact ⟨y,(Finset.mem_Icc.mp h).1,(Finset.mem_Icc.mp h).2,
    fun z a b => r _ (Finset.mem_Icc.mpr ⟨a,b⟩)⟩

def Low (q : Ray) (n y u : ℕ) : Prop :=
  n ≤ u ∧ u ≤ 6*n ∧ q (2*u) ≤ q y ∧ q y < q (3*u)

def spot (y k i : ℕ) := 2*y/9 + i*k

/-- Only probes at the finite displayed sites are needed. The rank cap
need not hold at any other point. -/
structure Frame (q : Ray) (n y k : ℕ) : Prop where
  lo : 3*n ≤ y
  hi : y ≤ 6*n
  pos : 0 < k
  room : 54*k ≤ n
  tall : ∀ i, 1 ≤ i → i ≤ 9 → q y < q (9*spot y k i)
  cap : ∀ c i, (c = 2 ∨ c = 3) → 1 ≤ i → i ≤ 9 →
    3*n ≤ 2*(c*spot y k i) → 2*(c*spot y k i) ≤ 6*n →
      q (2*(c*spot y k i)) ≤ q y
  idle : ∀ c i, (c = 2 ∨ c = 3) → 1 ≤ i → i ≤ 9 →
    let u := c*spot y k i
    q u < q (2*u) → q (2*u) < q (3*u) → False
  climb : ∀ c i h, (c = 2 ∨ c = 3) → 1 ≤ i → i ≤ 9 → 1 ≤ h → h ≤ 4 →
    let u := c*spot y k i
    q u < q (2*u+2*(c*(h*k)))

theorem height (p : 0 < k)
    (b : 1 ≤ i) (w : i ≤ 9) :
    2*y < 9*spot y k i ∧ 9*spot y k i ≤ 2*y+81*k := by
  have := Nat.mul_le_mul_right k b
  have := Nat.mul_le_mul_right k w
  unfold spot
  omega

theorem site {c : ℕ} (l : 3*n ≤ y) (r : y ≤ 6*n) (p : 0 < k)
    (v : 54*k ≤ n) (e : c = 2 ∨ c = 3) (b : 1 ≤ i) (w : i ≤ 9) :
    n ≤ c*spot y k i ∧ c*spot y k i ≤ 6*n := by
  have := height (y := y) p b w
  rcases e with rfl|rfl <;> omega

theorem Frame.lows (a : Frame q n y k) (i : ℕ) (l : 1 ≤ i) (w : i ≤ 9) :
    Low q n y (3*spot y k i) ∨ Low q n y (2*spot y k i) := by
  let t := spot y k i
  have lo := a.lo
  have hi := a.hi
  have v := a.room
  have c := height (y := y) a.pos l w
  change 2*y < 9*t ∧ 9*t ≤ 2*y+81*k at c
  have h := a.tall i l w
  change Low q n y (3*t) ∨ Low q n y (2*t)
  by_cases m : q (2*(3*t)) ≤ q y
  · exact .inl ⟨by omega,by omega,m,by rw [← Nat.mul_assoc]; exact h⟩
  have j : 6*n < 6*t := lt_of_not_ge (fun z =>
    m (a.cap 3 i (.inr rfl) l w (by change 3*n ≤ 2*(3*t); omega)
      (by change 2*(3*t) ≤ 6*n; omega)))
  refine .inr ⟨by omega,by omega,a.cap 2 i (.inl rfl) l w ?_ ?_,?_⟩
  · change 3*n ≤ 2*(2*t); omega
  · change 2*(2*t) ≤ 6*n; omega
  rw [← Nat.mul_assoc,show 3*2=2*3 by decide,Nat.mul_assoc]
  exact lt_of_not_ge m

end Erdos195.Capstan
