import Erdos195.SailReach
import Erdos195.TideRow

/-!
# A single surviving loss locks all losses to one dyadic column
-/

namespace Erdos195.Sail
open Chord Tide Surf

/-- Single turns count at depth ≤ q. From any level j below q an
extension by i bits is also charged if it supplies an entire packet. -/
structure Fare (w : Board) (Z : Stop) (a : ℕ → ℕ) (q n : ℕ) : Prop where
  near : 0 < q → Veil w Z q
  far : ∀ j < q, ∀ i ≤ n+2, ∀ x, Signal w (j+i) (a i) x → Z.mark (j+i) x

def Room (w : Board) (C t S : ℤ) :=
  w.lo ≤ t*S-C*S ∧ t*S+C*S+2*S-1 ≤ w.hi

def Fall (p : Ranking) (T : ℕ) (t S x : ℤ) :=
  t*S ≤ x ∧ x < t*S+S ∧ Lost p T S x

def Open (Z : Stop) (q : ℕ) (x : ℤ) := ¬ (Z.halo 2).mark q x

def width (P : ℕ) : ℤ := 2^P*(2^P*2)*2

variable {w : Board} {Z : Stop} {a : ℕ → ℕ} {n i q m T P : ℕ} {x y t r S C : ℤ}

theorem Open.down (h : Open Z (q+1) (2*x+r)) : Open (Z.part 1 r) q x := by
  rintro ⟨i,hi,hu⟩
  rw [Stop.part_more,pow_one] at hu
  exact h ⟨1+i,by omega,hu⟩

theorem Open.light (h : Open Z q x) : 2*Z.size < 1 := by
  by_contra! hbad
  apply h
  refine ⟨0,Nat.zero_le q,?_⟩
  rw [Stop.part_move (r := 0) (by simp),Stop.part_zero]
  exact hbad

theorem Fare.down (e : Fare w Z a (q+1) n) (r : ℤ) :
    Fare (w.down r) (Z.part 1 r) a q n := by
  refine ⟨fun _ => (e.near (by omega)).down r,?_⟩
  intro j hj i hi x he
  rw [Stop.part_mark,pow_one,show 1+(j+i)=j+1+i by omega]
  apply e.far _ (by omega) _ hi
  rw [show j+1+i=j+i+1 by omega]
  exact he.up

theorem Fare.alarm (e : Fare w Z a (q+1) n) : Alarm w Z a (n+2) := by
  simpa only [Alarm,zero_add] using e.far 0 (Nat.zero_lt_succ q)

theorem Room.down (h : Room w C t (2*S)) (hr : 0 ≤ r ∧ r < 2) :
    Room (w.down r) C t S := by
  simp only [Room,Board.down] at *
  rw [show t*(2*S) = 2*(t*S) by ring,show C*(2*S)=2*(C*S) by ring] at h
  omega

theorem Fall.down (h : Fall w.p T t (2*S) (2*x+r)) (hr : 0 ≤ r ∧ r < 2) :
    Fall (w.down r).p T t S x := by
  simp only [Fall,Lost,Board.down,child] at h ⊢
  rw [show t*(2*S)=2*(t*S) by ring,show 2*x+r+2*S=2*(x+S)+r by ring] at h
  omega

theorem one_parity (hs : 0 < S) (he : S%2 = 0)
    (room : Room w (width P) t S) (c : Cross w (2^P) 2 (2*S))
    (f : Flat w.p w.lo w.hi 2) (hx : Fall w.p T t S x) (hy : Fall w.p T t S y) :
    x%2 = y%2 := by
  have hw : 0 ≤ width P*S := by unfold width;positivity
  obtain ⟨hl,hu⟩ := room
  have slow (u v : ℤ) (lu : Fall w.p T t S u) (lv : Fall w.p T t S v)
      (ho : (v-u)%2 = 1) : ¬ Fast w.p 1 (u+S) := by
    obtain ⟨_,_,lu⟩ := lu
    obtain ⟨_,_,lv⟩ := lv
    intro ht
    have ee : 2^P*(2^P*2)*(2*S)=width P*S := by unfold width;ring
    have hh := c (u+S) v (by omega) (by rw [abs_le];omega) (by rw [ee];omega)
      (by rw [ee];omega) (Beacon.clip f (by rw [ee];omega) (by rw [ee];omega)) ht
    exact (not_lt.mpr lu.2) (hh.trans lv.1)
  by_contra ne
  have hx₀ := slow x y hx hy (by omega)
  have hy₀ := slow y x hy hx (by omega)
  exact hy₀ ((f.toggle (by decide : (0:ℤ)<1) Beacon.one (by decide)
    (x := x+S) (y := y+S) (z := y-x) ⟨by unfold Fall at hx;omega,by unfold Fall at hx;omega⟩
    ⟨by unfold Fall at hy;omega,by unfold Fall at hy;omega⟩ (by ring) (by omega)).mpr hx₀)


/-- A single loss whose ancestors all have conditional mass below a
half forces every loss, even a marked one, into the same residue. -/
theorem Fare.pin (hp : Function.Injective w.p) (e : Fare w Z a q n)
    (hf : 8 + bill a n ≤ (P : ℝ)) (hm : m+1 ≤ 2^n) (hq : q ≤ m)
    (room : Room w (width P) t (2^m)) (op : Open Z q x)
    (hx : Fall w.p T t (2^m) x) (hy : Fall w.p T t (2^m) y) : 2^q ∣ x-y := by
  induction q generalizing w Z x y m with
  | zero => simp
  | succ q ih =>
    cases m with
    | zero => omega
    | succ m =>
      have c : Cross w (2^P) 2 (2*2^(m+1)) := by
        apply reach hp e.alarm op.light (Int.add_one_le_of_lt (by positivity : (0:ℤ)<2*2^(m+1))) (by decide) _ hf
        rw [←pow_succ' (2:ℤ) (m+1)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hm) (by decide)
      have ex : x%2=y%2 := one_parity (by positivity) (by rw [pow_succ'];omega)
        room c ((e.near (by omega)).calm op.light).1 hx hy
      let r := x%2
      have hr : 0 ≤ r ∧ r < 2 := by unfold r;omega
      have xx : 2*(x/2)+r=x := by unfold r;omega
      have yy : 2*(y/2)+r=y := by unfold r;omega
      rw [pow_succ'] at room hx hy
      have lx : Fall (w.down r).p T t (2^m) (x/2) :=
        Fall.down (by rwa [xx]) hr
      have ly : Fall (w.down r).p T t (2^m) (y/2) :=
        Fall.down (by rwa [yy]) hr
      have op' : Open (Z.part 1 r) q (x/2) := Open.down (by rwa [xx])
      have h := ih (child_inj hp r) (e.down r) (by omega) (by omega)
        (room.down hr) op' lx ly
      rw [pow_succ',show x-y=2*(x/2-y/2) by omega]
      exact mul_dvd_mul_left _ h

end Erdos195.Sail
