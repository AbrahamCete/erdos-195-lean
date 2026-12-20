import Erdos195.Drum

/-!
# Consecutive sign patterns

The shorter pattern is a peak (or valley) of two-step arms on
five points. In the other pattern two rising (or two falling)
triples occupy six consecutive points of the line.
-/

namespace Erdos195.Drum

def Peak (R : RelationZ) := R 0 1 ∧ R 1 2 ∧ R 3 2 ∧ R 4 3

def Repeat (R : RelationZ) := R 0 1 ∧ R 1 2 ∧ R 3 2 ∧ R 3 4 ∧ R 4 5

def Pattern (q : Ranking) := Peak (clock q) ∨ Peak (dual (clock q)) ∨
    Repeat (clock q) ∨ Repeat (dual (clock q))

variable {p : Ranking}

private theorem read (hp : Function.Injective p) (h : FourFree p)
    (a : Beacon.Triple p 0 1) (b : Beacon.Triple p 2 1 ∨ Beacon.Triple p 3 1) :
    Pattern p := by
  have up : p 0 < p 1 → p 1 < p 2 → p 3 < p 2 := by
    intro u v
    have := h 0 1 u
    norm_num at this
    have := hp.ne (by decide : (2:ℤ) ≠ 3)
    omega
  have down : p 2 < p 1 → p 1 < p 0 → p 2 < p 3 := by
    intro u v
    have := hp.ne (by decide : (2:ℤ) ≠ 3)
    by_contra ht
    have hb := h 3 2 (by omega)
    norm_num at hb
    exact (hb u).not_gt v
  have tb : p 3 < p 2 → p 4 < p 3 → p 5 < p 4 → False := by
    intro u v w
    have hh := h 5 4 w
    norm_num at hh
    exact (hh v).not_gt u
  have ta : p 2 < p 3 → p 3 < p 4 → p 4 < p 5 → False := by
    intro u v w
    have hh := h 2 3 u
    norm_num at hh
    exact (hh v).not_gt w
  norm_num [Beacon.Triple] at a b
  unfold Pattern Peak Repeat dual clock
  rcases a with ⟨u,v⟩|⟨u,v⟩
  · have := up u v
    rcases b with (w|w)|(w|w)
    · omega
    · omega
    · omega
    · exact (tb this w.2 w.1).elim
  · have := down u v
    rcases b with (w|w)|(w|w)
    · omega
    · omega
    · exact (ta this w.1 w.2).elim
    · omega

theorem patterns (hp : Function.Injective p) (h : FourFree p) :
    ∃ x d : ℤ, 0 < d ∧ Pattern (Beacon.line p x d) := by
  obtain ⟨x,d,n,hd,hn,a,b⟩ := nearby hp h
  refine ⟨x,d,hd,read (Beacon.line_inj hp hd.ne' x) (Beacon.line_free h x d) ?_ ?_⟩
  · unfold Beacon.Triple Beacon.line
    unfold Beacon.Triple at a
    ring_nf at a ⊢
    exact a
  · rcases hn with rfl|rfl
    · left
      unfold Beacon.Triple Beacon.line
      unfold Beacon.Triple at b
      ring_nf at b ⊢
      exact b
    · right
      unfold Beacon.Triple Beacon.line
      unfold Beacon.Triple at b
      ring_nf at b ⊢
      exact b

/-- After any deadline, on any lattice, there is a further line
with one of the four patterns at indices starting from zero. The
whole further line avoids the deadline, not just its first points. -/
theorem lattice (hp : Function.Injective p) (h : FourFree p) (r m : ℤ) (hm : m ≠ 0)
    (N : ℕ) (D : ℤ) :
    ∃ a s : ℤ, 0 < s ∧ D < s ∧ Pattern (Beacon.line p (m*a+r) (m*s)) ∧
      ∀ i, N ≤ p (m*s*i+(m*a+r)) := by
  let q := Beacon.line p r m
  have hq := Beacon.line_inj hp hm r
  obtain ⟨B,hB⟩ := radius hq N
  let u := (B:ℤ)+D.natAbs+1
  have hu : 0 < u := by unfold u; omega
  let f := Beacon.line q u (2*u)
  have late (i : ℤ) : N ≤ f i := by
    apply hB
    by_cases hi : 0 ≤ i
    · have := mul_nonneg (show 0 ≤ 2*u by omega) hi
      unfold u at *
      omega
    · have := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (by omega : 0 ≤ 2*u)
      unfold u at *
      omega
  obtain ⟨x,d,hd,hp'⟩ := patterns (Beacon.line_inj hq (by omega : 2*u ≠ 0) u)
    (Beacon.line_free (Beacon.line_free h r m) u (2*u))
  have eq : Beacon.line f x d = Beacon.line p (m*(2*u*x+u)+r) (m*(2*u*d)) := by
    funext i; unfold f q Beacon.line; congr 1; ring
  have bound : 2*u ≤ 2*u*d := le_mul_of_one_le_right (by omega) (by omega)
  refine ⟨2*u*x+u,2*u*d,by omega,by unfold u at *; omega,by rw [← eq]; exact hp',?_⟩
  intro i
  have he := congrFun eq i
  exact (late (d*i+x)).trans_eq he

end Erdos195.Drum
