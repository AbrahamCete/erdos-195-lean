import Erdos195.ReefFare
import Erdos195.RillWell
import Erdos195.FlarePort
import Erdos195.Relay

/-! # A comparison on a reserved line of columns -/

namespace Erdos195.Reef
open Direction Flare Tide

/-- Absence of the desired inward turns on the positive ray.
Even coefficients are permitted until the final normalization. -/
structure Quiet {N : ℕ} (p : Ranking) (a : Guide N) (W : ℤ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  still : ∀ (k : ℕ) (x z : ℤ), 0 < z → z ≤ alphabet N → a.cost k x ≤ allowance N →
    W ≤ x → 2^N*(2^k*z) ≤ x → ¬Desc p x (2^k*z)

/-- One affine sublattice, not necessarily through the origin. -/
structure Beam {N : ℕ} (a : Guide N) where
  k : ℕ
  z : ℤ
  r : ℤ
  pos : 0 < z
  small : z ≤ 2^33
  odd : Odd z
  toll : a.cost k r ≤ allowance N

namespace Beam
variable {N : ℕ} {a : Guide N} (v : Beam a) {p : Ranking} {x y W H : ℤ}

def mesh := 2^v.k*v.z
def u (i : ℤ) := v.r+v.mesh*i
def q (p : Ranking) : Ranking := fun i => p (v.u i)

theorem mesh_pos : 0 < v.mesh := mul_pos (by positivity) v.pos
theorem move (i j : ℤ) : v.u (i+j)=v.u i+v.mesh*j := by unfold u;ring
theorem sub (i j : ℤ) : v.u i-v.u j=v.mesh*(i-j) := by unfold u;ring
theorem mono : Monotone v.u := fun _ _ h =>
  add_le_add_right (mul_le_mul_of_nonneg_left h v.mesh_pos.le) _

theorem tollAt (i : ℤ) : a.cost v.k (v.u i) ≤ allowance N := by
  have he : a.cost v.k (v.u i) = a.cost v.k v.r :=
    a.congr ⟨v.z*i,by unfold u mesh;ring⟩
  exact he.trans_le v.toll

theorem inj (hp : Function.Injective p) : Function.Injective (v.q p) :=
  Rill.laneInj hp v.r v.mesh_pos

theorem free (hp : FourFree p) : FourFree (v.q p) := Rill.laneFree hp _ _

def Safe (W x : ℤ) := 2*W ≤ v.u x ∧ v.mesh*room N ≤ v.u x

def Close (x y : ℤ) := v.u y-v.u x ≤ 32*v.u x

theorem clear (h : Quiet p a W) (hs : v.Safe W x) (i t : ℤ)
    (hi : x-56000*wide N ≤ i) (ht : 0 < t) (ht' : t ≤ 56000*wide N) :
    ¬Desc (v.q p) i t := by
  have hz : v.z*t ≤ alphabet N :=
    (mul_le_mul v.small ht' ht.le (by positivity)).trans (cover_steps N)
  have he := v.mesh_pos
  have hl := mul_le_mul_of_nonneg_left
    (show x-i ≤ 56000*wide N by omega) he.le
  rw [←v.sub] at hl
  have hu := (mul_le_mul_of_nonneg_left (depth N) he.le).trans hs.2
  have hW : W ≤ v.u i := by linarith [hs.1]
  have hw := (mul_le_mul_of_nonneg_left (space N) he.le).trans hs.2
  have hm := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ v.mesh*2^N)
  have hc : 2^N*(v.mesh*t) ≤ v.u i := by linarith
  have hh := h.still _ _ _ (mul_pos v.pos ht) hz (v.tollAt i) hW (by
    rwa [←mul_assoc (2^v.k) v.z])
  rw [←mul_assoc,←show v.mesh=2^v.k*v.z from rfl] at hh
  simpa only [Desc,q,v.move,show 2*(v.mesh*t)=v.mesh*(2*t) by ring] using hh

theorem band_of_clear (inj : Function.Injective p) (free : FourFree p)
    (clear : ∀ i t : ℤ, x-56000*wide N ≤ i → 0 < t → t ≤ 56000*wide N →
      ¬Desc (v.q p) i t) (hh : 0 < H) (hw : H ≤ wide N) :
    Corridor (Earlier (v.q p)) x H := by
  have line : Line (Earlier (v.q p)) :=
    ⟨fun g => not_lt_of_gt g,fun g g' => lt_trans g g',
      fun g => lt_or_gt_of_ne ((v.inj inj).ne g)⟩
  refine ⟨line,hh,fun b hb => ⟨line,?_,?_⟩⟩
  · intro i t hi ht hu hh' hh''
    exact clear i t (by omega) ht (by omega) ⟨hh',hh''⟩
  intro i t _ ht _
  exact Guard.rising (p := v.q p) (a := i) (fun u _ => v.free free i u) ht

theorem band (h : Quiet p a W) (hs : v.Safe W x) (hh : 0 < H) (hw : H ≤ wide N) :
    Corridor (Earlier (v.q p)) x H :=
  v.band_of_clear h.inj h.free (v.clear h hs) hh hw

end Beam

end Erdos195.Reef
