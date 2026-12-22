import Erdos195.SquallShape

/-! # A power of disjoint outward triples, strictly below square root -/

namespace Erdos195.Squall
open Finset Filter

def side (k : ℕ) := 2^(k/(8*deg))
def breadth (k : ℕ) := 2^(k/4)

def Swift (p : Ranking) (X N : ℕ) (W : Finset ℕ) (a : Tile) :=
  Rise p X a ∧ N^2 < a.2 ∧ a.2^deg ≤ X^(num+5) ∧ a.2 ∉ W

/-- The survivor count M·N is vertex-disjoint. No step used more
than M times, even after forbidding another N steps in advance. -/
def Quarter (p : Ranking) (X M N : ℕ) :=
  ∀ E W : Finset ℕ, E.card ≤ M*N → W.card ≤ N →
    ∃ S : Finset Tile, S.card=M*N ∧ Pack S E (Swift p X N W) ∧ Cap S M

variable {p : Ranking} {k B M N H : ℕ}

theorem Pulse.quarter (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (q : Shape (2^k) k B M N) :
    Quarter p (2^k) M N := by
  intro E W he hw
  have hn := q.size
  have hl := q.log
  have e : k*(E.card+3*(3*(M*N)+(2^k)*0)) ≤ M*N^2 := by
    calc
      _ ≤ k*(10*(M*N)) := Nat.mul_le_mul_left _ (by omega)
      _ = 10*k*(M*N) := by ring
      _ ≤ N*(M*N) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have v := h.serves hp h4 q.pos q.zoom q.mesh q.room q.allows e
  have g : (k+4)*(W.card+N) < N^2 := by
    calc
      _ ≤ (k+4)*(2*N) := Nat.mul_le_mul_left _ (by omega)
      _ = (2*(k+4))*N := by ring
      _ < N*N := Nat.mul_lt_mul_of_pos_right (by omega) hn
      _ = _ := (sq _).symm
  obtain ⟨S,hs,c,b⟩ := v.capped (reserve.bounded p k M (N^2) B 0 E) q.mesh
    (E := ∅) (u := M*N) q.zoom (by simp) g (by gcongr;omega)
  have f (i) (hi : i ∈ S) := mem_reserve.mp (c.valid i hi).1
  refine ⟨S,hs,⟨?_,fun i hi => (f i hi).2.1,c.separate⟩,b⟩
  intro i hi
  have u := (f i hi).1
  exact ⟨u.1,u.2.1,q.height u.2.2,(c.valid i hi).2⟩

private theorem floor_margin (hH : 0 < H) :
    ∀ᶠ i : ℕ in atTop, 2^99 * i^2 ≤ 2^(i/H) := by
  obtain ⟨J,c⟩ := Billow.margin ((2^100)^H) H
  refine eventually_atTop.mpr ⟨J,fun i hi => ?_⟩
  have hh := c i hi
  rw [←mul_pow] at hh
  by_contra! h
  have u : 2^(i/H+1) ≤ 2^100*i^2 := by rw [pow_succ'];omega
  have hhi : i < (i/H+1)*H := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_self _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hhi.le).trans
    (by rw [pow_mul];exact Nat.pow_le_pow_left u H)) hh)

theorem eventual_shape :
    ∀ᶠ k : ℕ in atTop, ∀ B, 0 < B → B < k^2 → Shape (2^k) k B (breadth k) (side k) := by
  filter_upwards [floor_margin (by decide : 0 < 8*deg),eventually_ge_atTop 2] with k hk hk'
  intro B hb h
  refine ⟨hb,Nat.two_pow_pos _,(Nat.mul_le_mul_left _ h.le).trans hk,?_,?_,?_⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) k
    unfold side
    omega
  · unfold breadth
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
  · unfold side
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)

end Erdos195.Squall
