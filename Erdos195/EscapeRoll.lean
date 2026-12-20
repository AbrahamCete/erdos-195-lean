import Erdos195.EscapeSpray

/-!
# Two reflections but only one coordinate compression

A slow point can address a predecessor down the path fast-slow-slow.
Reflect once more inside fast-slow and return to the coordinates of the
fast child, *still* at a slow point there. The asymptotic gain is 9/8.
-/

namespace Erdos195.Escape

variable {p : Ranking} {j k : ℤ}

theorem Phase.roll (e : Phase p j) (h : Road p) (e' : Phase (child p j) k) :
    ∃ U : ℤ, ∀ b : ℤ, U ≤ b → b%2 ≠ j →
      ∃ z : ℤ, 17*b ≤ 16*z ∧ z%2 ≠ k ∧ child p j z < p b := by
  obtain ⟨T,ht⟩ := e.ready h
  have hj := e.bit
  have hk := e'.bit
  have h₂ := (h.child j hj.1).child (1-k) (by omega)
  obtain ⟨l,hl⟩ := h₂.settle
  obtain ⟨S,hs⟩ := hl.ready h₂
  let r := j+2*(1-k)+4*(1-l)
  refine ⟨10*T+40*S+2000,fun b hb he => ?_⟩
  have := ht.pos
  have := hs.pos
  obtain ⟨c,hc,hm,hp⟩ := ht.hit (by omega) he r (by unfold r; omega)
  let v := (c-j-2*(1-k))/4
  have hv : v%2 ≠ l := by
    have := hl.bit
    unfold r at hm
    unfold v
    omega
  obtain ⟨w,hw,_,hw'⟩ := hs.hit (by unfold v; omega) hv l (by have := hl.bit; omega)
  refine ⟨2*w+(1-k),by unfold v at hw; omega,by omega,?_⟩
  have hq : 2*(2*v+(1-k))+j = c := by unfold r at hm; unfold v; omega
  change p (2*(2*w+(1-k))+j) < p (2*(2*v+(1-k))+j) at hw'
  rw [hq] at hw'
  exact hw'.trans hp

theorem Phase.cost (n : ℕ) {p : Ranking} {j : ℤ} (e : Phase p j) (h : Road p) :
    ∃ T : ℤ, ∀ b : ℤ, T ≤ b → b%2 ≠ j → (32+(n:ℤ))*b ≤ 32768*(p b:ℤ) := by
  induction n generalizing p j with
  | zero =>
    obtain ⟨T,ht⟩ := e.ready h
    refine ⟨10*T+300,fun b hb he => ?_⟩
    have := ht.cost hb he e.bit
    simp only [Nat.cast_zero,add_zero]
    omega
  | succ n ih =>
    have h' := h.child j e.bit.1
    obtain ⟨k,e'⟩ := h'.settle
    obtain ⟨S,hs⟩ := ih e' h'
    obtain ⟨U,hu⟩ := e.roll h e'
    refine ⟨max 1 (max S U),fun b hb he => ?_⟩
    obtain ⟨z,hz,hk,hp⟩ := hu b (by omega) he
    have hi := hs z (by omega) hk
    have hd := mul_le_mul_of_nonneg_left (show b ≤ z by omega) (by positivity : 0 ≤ (n:ℤ))
    rw [add_mul] at hi
    push_cast
    rw [add_mul,add_mul,one_mul]
    omega

/-- On the slow parity the ratio of original time to input tends to infinity. -/
theorem Phase.delay (e : Phase p j) (h : Road p) (D : ℕ) :
    ∃ T : ℤ, ∀ b : ℤ, T ≤ b → b%2 ≠ j → (D:ℤ)*b < p b := by
  obtain ⟨T,ht⟩ := e.cost (32768*D) h
  refine ⟨max 1 T,fun b hb he => ?_⟩
  have hu := ht b (by omega) he
  push_cast at hu
  rw [add_mul,mul_assoc] at hu
  omega

/-- For every fixed depth a single residue captures the tails of *all*
the sets of points reaching a linear time bound, simultaneously. -/
def Channel (p : Ranking) (m r : ℤ) : Prop :=
  ∀ D : ℕ, ∃ T : ℤ, ∀ x : ℤ, T ≤ x → (p x:ℤ) ≤ D*x → m ∣ x-r

theorem Road.channel (h : Road p) (n : ℕ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 2^n ∧ Channel p (2^n) r := by
  induction n generalizing p with
  | zero => exact ⟨0,by decide,by decide,fun _ => ⟨0,fun _ _ _ => by simp⟩⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := h.settle
    obtain ⟨r,hr,hr',hh⟩ := ih (h.child j hj.bit.1)
    have hbit := hj.bit
    refine ⟨2*r+j,by omega,by rw [pow_succ]; omega,fun D => ?_⟩
    obtain ⟨T,ht⟩ := hj.delay h D
    obtain ⟨U,hu⟩ := hh (3*D)
    refine ⟨max 4 (max T (2*U+1)),fun x hx hp => ?_⟩
    have he : x%2 = j := by
      by_contra hn
      exact not_lt_of_ge hp (ht x (by omega) hn)
    let y := (x-j)/2
    have hy : 2*y+j = x := by unfold y; omega
    have hb : (Erdos195.child p j y:ℤ) ≤ (↑(3*D):ℤ)*y := by
      rw [Erdos195.child,hy]
      push_cast
      rw [show 3*(D:ℤ)*y = D*(3*y) by ring]
      exact hp.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
    rw [pow_succ',show x-(2*r+j) = 2*(y-r) by omega]
    exact mul_dvd_mul_left _ (hu y (by omega) hb)

end Erdos195.Escape
