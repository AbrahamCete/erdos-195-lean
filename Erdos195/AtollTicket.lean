import Erdos195.AtollRelay

/-! # The initial small-mesh step and the 32-bit startup -/

namespace Erdos195.Atoll
open Reef Branch Flare Shoal

variable {N : ℕ} {a : Guide N} {v : Beam a} {p : Ranking} {x y W : ℤ}

def Strong (v : Beam a) (W x : ℤ) := 2*W ≤ v.u x ∧ v.mesh*2^33*room N ≤ v.u x

theorem Strong.safe (h : Strong v W x) : Safe v W x :=
  ⟨h.1,(mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right v.mesh_pos.le (by decide : (1:ℤ) ≤ 2^33))
    (by have := rich N;omega)).trans h.2⟩

theorem entry (ha : Flexible a) (h : Quiet p a W) (hz : v.z=1)
    (ht : a.cost v.k v.r ≤ Guide.cap N+3) (hs : Strong v W x) (hc : v.Close x y)
    (r : ℤ) {f : ℤ} (hf : 1 < f) (hu : f ≤ 2^33) : Connect (v.q p) x y coin f r := by
  obtain ⟨d,hq,hw⟩ := launch v hz ht x r hf hu
  have he : v.mesh*d.q*room N ≤ v.u x := by
    refine le_trans ?_ hs.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq.trans_le hu) v.mesh_pos.le)
      (by have := rich N;omega)
  have hh : 5*d.q ≤ coin :=
    (mul_le_mul_of_nonneg_left (hq.trans_le hu) (by decide : (0:ℤ) ≤ 5)).trans (by decide)
  intro hl left right
  exact bridge d h hs.safe hc he hh hl left right
    (fun _ _ h₁ h₂ h₃ _ h₅ h₆ h₇ => relay ha h hw h₁ h₂ h₃ h₅ h₆ h₇)

theorem ticket (ha : Flexible a) (h : Quiet p a W) (hz : v.z=1)
    (ht : a.cost v.k v.r ≤ Guide.cap N+3)
    {D : ℤ} (hs : ∀ i ≥ x-100, Strong v W i)
    (hc : ∀ i j, x-100 ≤ i → j-i ≤ D → v.Close i j) : Ticket (v.q p) x D := by
  have hb (i : ℤ) (hi : x-100 ≤ i) :=
    (h.well (hs i hi).safe).ground (by decide : 0 < coin) le_rfl
  have send (i j g : ℤ) (hi : x-100 ≤ i) (hij : i < j) (hd : j-i ≤ D) (hp : i%2 ≠ j%2)
      (hg : 0 < g) (he : g%2=0) (hu : g ≤ jump)
      (hr : v.q p i < v.q p (i+g)) (hv : v.q p (j-1) < v.q p j) : v.q p i < v.q p j := by
    have hh := hu.trans (by decide : jump ≤ coin)
    unfold jump at hu
    exact (entry ha h hz ht (hs i hi) (hc i j hi hd) (i+g) (by omega : 1 < 2*g)
      (by omega)).leaving (hb i hi) le_rfl hij hp hg he hh hr hv
  refine ⟨⟨(h.short (hs _ le_rfl).safe).toRun,?_,?_⟩,?_,?_⟩
  · intro i j g hi hij hd hp hg he hu
    exact (entry ha h hz ht (hs i hi) (hc i j hi hd) (j-g) (by omega : 1 < 2*g)
      (by omega)).arriving (hb i hi) le_rfl hij hp hg he (hu.trans (by decide))
  · intro i j g hi hij hd hp hg he hu
    exact send i j g hi hij hd hp hg he (hu.trans (by decide))
  · have hh := ((hb x (by omega)).patch x le_rfl).either (a := x)
      (by have : 0 < coin := (by decide);omega) (by decide : 0 < jump)
      (by have : 2*jump ≤ 56000*coin := (by decide);omega)
    rwa [show x+2*jump=x+jump+jump by ring] at hh
  intro j hij hd hp
  exact send x j jump (by omega) hij hd hp (by decide) (by decide) le_rfl

end Erdos195.Atoll
