import Erdos195.DrumContract
import Erdos195.BeaconTriple

/-!
# An exact five- or six-point alternative

Every four-free enumeration of the integers would have a line with
two turns whose centres are separated by just two or three steps.
At two steps the triples meet at an endpoint and have opposite
orientation. At three they are consecutive disjoint triples with
the same orientation. The result holds inside every affine lattice.
-/

namespace Erdos195.Drum

variable {R : RelationZ} {p : Ranking} {x d n : ℤ}

def clock (p : Ranking) : RelationZ := fun a b => p a < p b

theorem line (hp : Function.Injective p) : Line (clock p) :=
  ⟨fun h => lt_asymm h,fun a b => lt_trans a b,fun ne => lt_or_gt_of_ne (hp.ne ne)⟩

/-- Either time orientation of a pulse gives unbounded spatial
predecessors of its fixed anchor. -/
theorem Pulse.escape (q : Pulse R x d) (p : Spaced R 4) (hd : d ≠ 0) (B : ℕ) :
    ∃ y : ℤ, B ≤ y.natAbs ∧ R y x := by
  have grow (k : ℕ) : ∃ w : ℤ, k < w.natAbs ∧ Pulse R x w := by
    induction k with
    | zero => exact ⟨d,by omega,q⟩
    | succ k ih =>
      obtain ⟨w,hw,u⟩ := ih
      have h := p.double (by omega : w ≠ 0) u
      exact ⟨2*(2*w),by omega,p.reverse.double (by omega : 2*w ≠ 0) h⟩
  obtain ⟨w,hw,u⟩ := grow B
  by_cases a : B ≤ (x+2*w).natAbs
  · exact ⟨_,a,u.high⟩
  · exact ⟨x-2*w,by omega,u.low⟩

theorem quiet (hp : Function.Injective p) (h : Spaced (clock p) 4) : Quiet (clock p) := by
  intro x d hd
  obtain ⟨B,hB⟩ := radius hp (p x)
  have no (s : ℤ) (hs : s ≠ 0) (u : Pulse (clock p) x s) : False := by
    obtain ⟨y,hy,hu⟩ := u.escape h hs B
    exact (hB y hy).not_gt hu
  exact ⟨no _ hd, fun q => no _ (by omega : 2*d ≠ 0) (h.reverse.double hd q)⟩

/-- Excluding gaps one through three would force at most one turn
per line, for every mesh, not merely on the binary tree. -/
theorem unique (hp : Function.Injective p) (h : Spaced (clock p) 4)
    (hd : d ≠ 0) (hn : 0 < n) (a : Center (clock p) x d)
    (b : Center (clock p) (x+n*d) d) : False :=
  (h.seventeen (quiet hp h)).single hd hn a b

private theorem center_of_triple (a : Beacon.Triple p x d) :
    Center (clock p) (x+d) d := by
  unfold Center clock
  rw [show x+d-d=x by omega,show x+d+d=x+2*d by omega]
  unfold Beacon.Triple at a
  omega

/-- No four-free premise: either an actual monotone four or one
of the two nearest possible nonadjacent pairs on a single line. -/
theorem close (hp : Function.Injective p) :
    ∃ x d n : ℤ, 0 < d ∧ 0 < n ∧ n ≤ 3 ∧ Center (clock p) x d ∧
      Center (clock p) (x+n*d) d := by
  by_contra! h
  have gap : Spaced (clock p) 4 := by
    refine ⟨line hp,?_⟩
    intro x d n hd hn hn' a b
    rcases lt_or_gt_of_ne hd with e|e
    · have z := (center_neg (line hp) hd).mpr b
      have z' := (center_neg (line hp) hd).mpr a
      exact h (x+n*d) (-d) n (by omega) hn (by omega) z (by simpa using z')
    · exact h x d n e hn (by omega) a b
  have safe : FourFree p := by
    intro a b hab hc hd
    have he : b-a ≠ 0 := by
      intro hq
      rw [show b=a by omega] at hab
      exact lt_irrefl _ hab
    apply gap.separate b (b-a) 1 he (by decide) (by decide)
    · unfold Center clock
      rw [show b-(b-a)=a by omega,show b+(b-a)=2*b-a by omega]
      omega
    · unfold Center clock
      rw [show b+1*(b-a)-(b-a)=b by omega,show b+1*(b-a)=2*b-a by omega,
        show 2*b-a+(b-a)=3*b-2*a by omega]
      omega
  obtain ⟨r,d,i,j,_,hd,hi,_,a,b,_⟩ := Beacon.three hp safe
  have u := center_of_triple a
  have v := center_of_triple b
  rw [show d*j+r+d=d*i+r+d+(j-i)*d by ring] at v
  exact unique hp gap hd.ne' (by omega : 0 < j-i) u v

private theorem turn_triple (hp : Function.Injective p) (hd : 0 < d)
    (a : Center (clock p) x d) : Beacon.Triple p (x-d) d := by
  unfold Center clock at a
  unfold Beacon.Triple
  rw [show x-d+d=x by omega,show x-d+2*d=x+d by omega]
  have := hp.ne (by omega : x-d ≠ x)
  have := hp.ne (by omega : x ≠ x+d)
  omega

theorem nearby (hp : Function.Injective p) (h : FourFree p) :
    ∃ x d n : ℤ, 0 < d ∧ (n = 2 ∨ n = 3) ∧ Beacon.Triple p x d ∧
      Beacon.Triple p (x+n*d) d := by
  obtain ⟨x,d,n,hd,hn,hk,a,b⟩ := close hp
  have skip : n ≠ 1 := by
    rintro rfl
    simp only [one_mul] at b
    unfold Center clock at a b
    rw [show x+d-d=x by omega] at b
    by_cases q : p x < p (x+d)
    · have h₀ := h (x-d) x (a.mpr q)
      rw [show 2*x-(x-d)=x+d by omega,show 3*x-2*(x-d)=x+d+d by omega] at h₀
      exact h₀ q (b.mp q)
    · have := hp.ne (by omega : x ≠ x+d)
      have := hp.ne (by omega : x+d ≠ x+d+d)
      have := hp.ne (by omega : x-d ≠ x)
      have h₀ := h (x+d+d) (x+d) (by omega)
      rw [show 2*(x+d)-(x+d+d)=x by omega,
        show 3*(x+d)-2*(x+d+d)=x-d by omega] at h₀
      exact h₀ (by omega) (by omega)
  exact ⟨x-d,d,n,hd,by omega,turn_triple hp hd a,
    by rw [show x-d+n*d=x+n*d-d by ring]; exact turn_triple hp hd b⟩

end Erdos195.Drum
