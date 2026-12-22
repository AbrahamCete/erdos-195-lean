import Erdos195.SprocketPeak
import Erdos195.WinchFence
import Erdos195.BeaconTriple

/-!
# Maximizing an old triple while keeping its residue and size label

Every renewal multiplies the mesh by a divisor of 7!, preserves
the original residue and moves the center by at most twice the
increase in mesh. No assertion about nearby sites being old is used.
-/

namespace Erdos195.Sprocket
open Beacon

def Track (g d : ℕ) := g ∣ d ∧ ∃ k : ℕ, d ∣ g * 5040^k

variable {g d u : ℕ}

theorem Track.route (a : Track g d) : Winch.Route g d := by
  obtain ⟨i,k,b⟩ := a
  exact ⟨i,k,dvd_trans b (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd
    (show 5040 ∣ Nat.factorial 26 by decide) k))⟩

theorem Track.advance (a : Track g d) (v : u ∣ 5040) : Track g (d*u) := by
  obtain ⟨i,k,b⟩ := a
  refine ⟨Nat.dvd_mul_right_of_dvd i _,k+1,?_⟩
  rw [pow_succ,← Nat.mul_assoc]
  exact Nat.mul_dvd_mul b v

structure Site (r : ℤ) (g : ℕ) (y : ℤ) (d : ℕ) : Prop where
  pos : 0 < d
  track : Track g d
  residue : (g : ℤ) ∣ y-r
  center : (y-r).natAbs + 2*g ≤ 2*d

variable {r y t h : ℤ}

theorem Site.translate (a : Site r g y d) (i : ℤ) :
    (g : ℤ) ∣ d*i + y - r := by
  rw [add_sub_assoc]
  exact Int.dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr a.track.1) _) a.residue

theorem Site.move (a : Site r g y d) (w : Width t h) :
    Site r g (d*t+y) (d*h.natAbs) ∧ d < d*h.natAbs := by
  have ⟨l,m,b,_⟩ := w
  have p := a.pos
  have i : d < d*h.natAbs := by
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < h.natAbs by omega) p
  refine ⟨⟨by omega,a.track.advance m,a.translate _,?_⟩,i⟩
  rw [add_sub_assoc]
  have z := Int.natAbs_add_le ((d : ℤ)*t) (y-r)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at z
  have c := a.center
  have u := Nat.mul_le_mul_left d b
  rw [Nat.mul_left_comm d 2,Nat.mul_sub_one] at u
  omega

variable {p : Ranking} {T : ℕ}

def Seed (p : Ranking) (T : ℕ) (r : ℤ) (g : ℕ) : Prop :=
  ∀ i : ℤ, i.natAbs ≤ 1 → line p r g i ≤ T

theorem seed (a : p (r-g) ≤ T) (b : p r ≤ T) (c : p (r+g) ≤ T) : Seed p T r g := by
  intro i e
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
  · simpa [line,sub_eq_neg_add] using a
  · simpa [line] using b
  simpa [line,add_comm] using c

theorem mesh (a : Function.Injective p) (e : 0 < g) (b : Seed p T r g) :
    ∃ y d, Site r g y d ∧ Peak (line p y d) T := by
  let S : Set ℕ := {d | ∃ y, Site r g y d ∧ Seed p T y d}
  have fin : S.Finite := by
    have f := (Set.finite_Iic T).preimage a.injOn
    refine ((f.prod f).image fun z => (z.1-z.2).natAbs).subset ?_
    rintro u ⟨j,_,h⟩
    refine ⟨(u+j,j),⟨?_,?_⟩,?_⟩
    · show p (u+j) ≤ T
      simpa [line] using h 1 (by decide)
    · show p j ≤ T
      simpa [line] using h 0 (by decide)
    simp
  have base : g ∈ S :=
    ⟨r,⟨e,⟨dvd_refl _,0,by simp⟩,by simp,by simp⟩,b⟩
  obtain ⟨d,v,big⟩ := Finset.exists_max_image fin.toFinset id
    ⟨g,fin.mem_toFinset.mpr base⟩
  obtain ⟨y,k,s⟩ := fin.mem_toFinset.mp v
  refine ⟨y,d,k,s,?_⟩
  intro t h w i j l
  obtain ⟨n,z⟩ := k.move w
  have grow : d*h.natAbs ∈ S := by
    refine ⟨_,n,seed ?_ j ?_⟩
    · have hp := w.1
      unfold line at i
      rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_pos (by omega : 0 < h)]
      rwa [show (d:ℤ)*t+y-d*h = d*(t-h)+y by ring]
    have hp := w.1
    unfold line at l
    rw [Nat.cast_mul,Int.natCast_natAbs,abs_of_pos (by omega : 0 < h)]
    rwa [show (d:ℤ)*t+y+d*h = d*(t+h)+y by ring]
  exact (not_le_of_gt z) (big _ (fin.mem_toFinset.mpr grow))

/-- The two opposite reversals use one and the same peak, at the
prescribed time, on the prescribed translate of gℤ. -/
theorem pair (a : Function.Injective p) (f : FourFree p) (e : 0 < g) (b : Seed p T r g) :
    ∃ y d, Site r g y d ∧ Peak (line p y d) T ∧ First (line p y d) T ∧ Last (line p y d) T := by
  obtain ⟨y,d,k,w⟩ := mesh a e b
  exact ⟨y,d,k,w,w.opposite (line_inj a (by have := k.pos; omega) y) (line_free f _ _)⟩

end Erdos195.Sprocket
