import Erdos195.BeaconStart

/-!
# A wrong-way triple is bracketed by two further turns on its own line

Only a uniform bound along dyadic lines enters the analytic part.
There is no bound on turns assumed on the final, usually non-dyadic line.
-/

namespace Erdos195.Beacon
open Chord

variable {p : Ranking} {V R a b j d : ℤ} {K : ℕ}

theorem separate (hp : Function.Injective p) (hv : 1 ≤ V) (hr : 4 ≤ R) :
    ∃ (k : ℕ) (r : ℤ), ∀ j : ℤ, 0 ≤ j ∧ j < 2 →
      ∃ a b, a < b ∧ a%2=j ∧ b%2≠j ∧
        Far V R (2^k*a+r) (2^k*b+r) ∧ ¬Safe (zoom p k r) a b := by
  by_contra! h
  apply no_table hp hv hr
  intro k r
  obtain ⟨i,hi,t⟩ := h k r
  refine ⟨i,hi,fun x y hx hy he => t _ _ ?_ hx hy he⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2:ℤ)^k by positivity)
  change Far V R (2^k*x+r) (2^k*y+r) at he
  rcases he with ⟨hu,hw⟩|⟨hu,hw⟩
  · have := mul_le_mul_of_nonneg_right hr (show 0 ≤ 2^k*x+r by omega)
    omega
  · have := mul_le_mul_of_nonpos_right hr (show 2^k*y+r ≤ 0 by omega)
    omega

/-- Two other turns, one strictly on each side of the specified start. -/
def Flanked (q : Ranking) := Turn q 1 0 ∧
  ∃ l u : ℤ, l < 0 ∧ 0 < u ∧ Turn q 1 l ∧ Turn q 1 u

theorem Flanked.trio (h : Flanked p) : Trio p := by
  obtain ⟨t,l,u,hl,hu,a,b⟩ := h
  exact ⟨l,0,u,hl,hu,a,t,b⟩

theorem Budget.flank (h : Budget p K) (f : Phase p j) (hd : 0 < d) (ho : d%2 = 1)
    (hx : Match p j d a) (hy : ¬Match p j d (a+d)) : Flanked (line p a d) := by
  let Q : ℤ → Prop := fun i => Match p j d (d*i+a)
  have hc : ∀ i, Cross Q i ↔ Turn (line p a d) 1 i := cross_iff f.bit ho _ _
  have x : Q 0 := by simpa [Q]
  have y : ¬Q 1 := by simpa [Q,add_comm]
  have runs : Runs Q := h.runs f hd ho a
  obtain ⟨l,hl,e⟩ := runs.1 0
  obtain ⟨u,hu,g⟩ := runs.2 1
  obtain ⟨i,_,hi,t⟩ := crossing e x hl
  obtain ⟨k,hk,_,v⟩ := crossing y g hu
  exact ⟨(hc _).mp (fun he => y (he.mp x)),i,k,hi,by omega,(hc i).mp t,(hc k).mp v⟩

theorem Budget.wrong (h : Budget p K) (f : Phase p j) (lt : a < b)
    (ha : a%2=j) (hb : b%2≠j) (hs : ¬Safe p a b) :
    (p a < p b ∧ Flanked (line p a (b-a))) ∨
    (p b < p a ∧ Flanked (line p (2*a-b) (b-a))) := by
  have ne := h.inj.ne lt.ne
  have e := h.inj.ne (show 2*b-a ≠ b by omega)
  have e' := h.inj.ne (show 2*a-b ≠ a by omega)
  unfold Safe at hs
  rcases lt_or_gt_of_ne ne with ht|ht
  · refine .inl ⟨ht,h.flank f (by omega) (by omega) ?_ ?_⟩
    · unfold Match Fast
      rw [show a+(b-a)=b by omega]
      omega
    · unfold Match Fast
      rw [show a+(b-a)=b by omega,show b+(b-a)=2*b-a by omega]
      omega
  · refine .inr ⟨ht,h.flank f (by omega) (by omega) ?_ ?_⟩
    · unfold Match Fast
      rw [show 2*a-b+(b-a)=a by omega]
      omega
    · unfold Match Fast
      rw [show 2*a-b+(b-a)=a by omega,show a+(b-a)=b by omega]
      omega

theorem Budget.sub (h : Budget p K) (k : ℕ) (r : ℤ) : Budget (zoom p k r) K := by
  induction k generalizing r with
  | zero =>
    have e : zoom p 0 r = (fun x => p (x+r)) := by funext x; simp [zoom]
    refine ⟨zoom_inj h.inj _ _,?_,?_⟩
    · rw [e]
      intro x y he
      have hh := h.free (x+r) (y+r) he
      rw [show 2*(y+r)-(x+r)=2*y-x+r by omega,
        show 3*(y+r)-2*(x+r)=3*y-2*x+r by omega] at hh
      exact hh
    · intro n i
      rw [show zoom (zoom p 0 r) n i=zoom p n (i+r) by funext x; simp [zoom,add_assoc]]
      exact h.few _ _
  | succ k ih =>
    rw [show zoom p (k+1) r=child (zoom p k r) 0 by
      funext a; unfold zoom child; congr 1; ring]
    exact (ih r).down 0

def Outlier (p : Ranking) (V R : ℤ) := ∃ x d : ℤ, 0 < d ∧ Flanked (line p x d) ∧
    ((p x < p (x+d) ∧ Far V R x (x+d)) ∨
     (p (x+2*d) < p (x+d) ∧ Far V R (x+d) (x+2*d)))

theorem Budget.outlier (h : Budget p K) (hv : 1 ≤ V) (hr : 4 ≤ R) :
    Outlier p V R := by
  obtain ⟨k,r,hk⟩ := separate h.inj hv hr
  have z := h.sub k r
  obtain ⟨i,hi⟩ := z.phase
  obtain ⟨a,b,lt,ha,hb,hf,hs⟩ := hk i hi.bit
  let d := (2:ℤ)^k*(b-a)
  have hd : 0 < d := mul_pos (by positivity) (by omega)
  have eq (x : ℤ) : line (zoom p k r) x (b-a) = line p (2^k*x+r) d := by
    funext y
    unfold line zoom d
    congr 1
    ring
  rcases z.wrong hi lt ha hb hs with ⟨he,hg⟩|⟨he,hg⟩
  · rw [eq] at hg
    refine ⟨2^k*a+r,d,hd,hg,.inl ?_⟩
    rw [show 2^k*a+r+d=2^k*b+r by unfold d; ring]
    exact ⟨he,hf⟩
  · rw [eq] at hg
    refine ⟨2^k*(2*a-b)+r,d,hd,hg,.inr ?_⟩
    rw [show 2^k*(2*a-b)+r+d=2^k*a+r by unfold d; ring,
      show 2^k*(2*a-b)+r+2*d=2^k*b+r by unfold d; ring]
    exact ⟨he,hf⟩

end Erdos195.Beacon
