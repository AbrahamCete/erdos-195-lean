import Erdos195.DrumTransfer
import Erdos195.DrumSix

/-!
# Turn contraction on arbitrary lines

At spacing four, absence of the doubling configuration first raises
the spacing to seven and then to seventeen. For a turn of mesh h,
each of the two off-centre sublines of mesh 3h must then have a
turn within eight mesh units. Two such pairs of sublines intersect,
contradicting minimal spacing.
-/

namespace Erdos195.Drum

variable {R : RelationZ} {m k x d n : ℤ}

private theorem upgrade (p : Spaced R m) (q : m = 4 → Quiet R)
    (test : ∀ S, Spaced S m → (m = 4 → Quiet S) → Start S →
      (∃ i : ℤ, m ≤ i ∧ i ≤ k-1 ∧ Center S i 1) → False) : Spaced R k := by
  refine ⟨p.toLine,?_⟩
  intro x d n hd hn hn' a b
  by_cases e : n < m
  · exact p.separate _ _ _ hd hn e a b
  have P := p.view x hd
  have Q : m = 4 → Quiet (pull R x d) := fun he => (q he).view x hd
  have u : Center (pull R x d) 0 1 := center_pull.mpr (by simpa using a)
  have v : Center (pull R x d) n 1 := center_pull.mpr (by simpa using b)
  rcases P.total (show (-1:ℤ) ≠ 0 by decide) with h|h
  · exact test _ P Q ⟨h,u⟩ ⟨n,by omega,by omega,v⟩
  · exact test _ P.reverse (fun he => (Q he).reverse) ⟨h,(dual_center P.toLine (by decide)).mpr u⟩
      ⟨n,by omega,by omega,(dual_center P.toLine (by decide)).mpr v⟩

theorem Spaced.seven (p : Spaced R 4) (q : Quiet R) : Spaced R 7 :=
  upgrade p (fun _ => q) fun S h u a b =>
    rejectNear ⟨S,h,a,b,(u rfl 2 1 (by decide)).1,(u rfl 3 1 (by decide)).2⟩

theorem Spaced.six (p : Spaced R 6) : Spaced R 7 := by
  refine upgrade p (by omega) ?_
  rintro S h _ a ⟨i,hi,hk,b⟩
  rw [show i = 6 by omega] at b
  exact rejectSix ⟨S,h,a,b⟩

theorem Spaced.full (p : Spaced R 7) : Spaced R 17 :=
  upgrade p (by omega) fun S h _ a b => rejectWide ⟨S,h,a,b⟩

theorem Spaced.seventeen (p : Spaced R 4) (q : Quiet R) : Spaced R 17 :=
  (p.seven q).full

private theorem echo (p : Spaced R 17) (a : Start R) :
    ∃ i : ℤ, (-8 ≤ i ∧ i ≤ 7 ∧ i%3=1) ∧ Center R i 3 := by
  by_contra! h
  exact rejectThird ⟨R,p,a,h⟩

theorem Spaced.right (p : Spaced R 17) (hd : d ≠ 0) (a : Center R x d) :
    ∃ i : ℤ, (-8 ≤ i ∧ i ≤ 7 ∧ i%3=1) ∧ Center R (x+i*d) (3*d) := by
  have P := p.view x hd
  have u : Center (pull R x d) 0 1 := center_pull.mpr (by simpa using a)
  rcases P.total (show (-1:ℤ) ≠ 0 by decide) with h|h
  · obtain ⟨i,hi,hu⟩ := echo P ⟨h,u⟩
    exact ⟨i,hi,center_pull.mp hu⟩
  · obtain ⟨i,hi,hu⟩ := echo P.reverse ⟨h,(dual_center P.toLine (by decide)).mpr u⟩
    exact ⟨i,hi,center_pull.mp ((dual_center P.toLine (by decide)).mp hu)⟩

theorem Spaced.echo (p : Spaced R 17) (hd : d ≠ 0) (a : Center R x d)
    {r : ℤ} (hr : 1 ≤ r) (hr' : r ≤ 2) :
    ∃ i : ℤ, (-8 ≤ i ∧ i ≤ 8 ∧ i%3=r) ∧ Center R (x+i*d) (3*d) := by
  rcases (by omega : r = 1 ∨ r = 2) with rfl|rfl
  · obtain ⟨i,hi,hu⟩ := p.right hd a
    exact ⟨i,by omega,hu⟩
  · obtain ⟨i,hi,hu⟩ := p.right (neg_ne_zero.mpr hd) ((center_neg p.toLine hd).mpr a)
    rw [show 3*(-d)=-(3*d) by ring, center_neg p.toLine (by omega : 3*d ≠ 0)] at hu
    exact ⟨-i,by omega,by simpa using hu⟩

/-- Two centres contract to two distinct centres on a common subline. -/
theorem Spaced.contract (p : Spaced R 17) (hd : d ≠ 0) (hn : 0 < n)
    (a : Center R x d) (b : Center R (x+n*d) d) :
    ∃ y k : ℤ, 0 < k ∧ k < n ∧ Center R y (3*d) ∧ Center R (y+k*(3*d)) (3*d) := by
  have hl : 17 ≤ n := le_of_not_gt fun h => p.separate _ _ _ hd hn h a b
  obtain ⟨i,hi,ai⟩ := p.echo hd a (r := if n%3 = 1 then 2 else 1)
    (by split <;> omega) (by split <;> omega)
  obtain ⟨j,hj,bj⟩ := p.echo hd b (r := if n%3 = 2 then 2 else 1)
    (by split <;> omega) (by split <;> omega)
  let k := (n+j-i)/3
  have hdv : n+j-i = k*3 := by
    unfold k
    split_ifs at hi hj <;> omega
  refine ⟨x+i*d,k,by omega,by omega,ai,?_⟩
  rw [show x+i*d+k*(3*d) = x+i*d+k*3*d by ring, ← hdv,
    show x+i*d+(n+j-i)*d=x+n*d+j*d by ring]
  exact bj

theorem Spaced.single (p : Spaced R 17) (hd : d ≠ 0) (hn : 0 < n)
    (a : Center R x d) (b : Center R (x+n*d) d) : False := by
  induction e : n.toNat using Nat.strong_induction_on generalizing x d n with
  | h l ih =>
    obtain ⟨y,k,hk,hkn,ay,by'⟩ := p.contract hd hn a b
    exact ih k.toNat (by omega) (by omega : 3*d ≠ 0) hk ay by' rfl

/-- No hypothesis about the order type is needed at spacing six. -/
theorem Spaced.rigid (p : Spaced R 6) (hd : d ≠ 0) (hn : 0 < n)
    (a : Center R x d) (b : Center R (x+n*d) d) : False :=
  p.six.full.single hd hn a b

theorem Spaced.must_pulse (p : Spaced R 4) (hd : d ≠ 0) (hn : 0 < n)
    (a : Center R x d) (b : Center R (x+n*d) d) :
    ∃ u v, v ≠ 0 ∧ (Pulse R u v ∨ Pulse (dual R) u v) := by
  by_contra! h
  have hq : Quiet R := fun u v hv => h u v hv
  exact (p.seventeen hq).single hd hn a b

end Erdos195.Drum
