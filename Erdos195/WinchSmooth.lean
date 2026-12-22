import Erdos195.WinchStep

/-!
# Multiplicative labels conserved by repeated renewals

A step may acquire new factors from {1,...,26} and no others. In
particular, initial steps coprime to 26! have disjoint descendants.
-/

namespace Erdos195.Winch

def Route (g h : ℕ) := g ∣ h ∧ ∃ k : ℕ, h ∣ g * (Nat.factorial 26)^k

variable {g h r u : ℕ}

theorem Route.refl (g : ℕ) : Route g g :=
  ⟨dvd_refl _,0,by simp⟩

theorem Route.small (g : ℕ) (p : 0 < u) (s : u ≤ 26) : Route g (u*g) := by
  refine ⟨Nat.dvd_mul_left _ _,1,?_⟩
  rw [pow_one,Nat.mul_comm u g]
  exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial p s)

theorem Route.trans (a : Route g h) (b : Route h r) : Route g r := by
  obtain ⟨x,i,u⟩ := a
  obtain ⟨y,j,v⟩ := b
  refine ⟨dvd_trans x y,i+j,?_⟩
  rw [pow_add,← Nat.mul_assoc]
  exact dvd_trans v (Nat.mul_dvd_mul u (dvd_refl _))

theorem Route.interval (p : 0 < g) (d : g ∣ h) (l : 0 < h) (u : h ≤ 26*g) :
    Route g h := by
  obtain ⟨x,e⟩ := d
  rw [Nat.mul_comm] at e
  subst h
  exact Route.small g (Nat.pos_of_mul_pos_right l) (Nat.le_of_mul_le_mul_right u p)

theorem Route.recover (a : Route g h) (b : Route r h)
    (q : g.Coprime (Nat.factorial 26)) : g ∣ r := by
  obtain ⟨k,v⟩ := b.2
  exact (q.pow_right k).dvd_of_dvd_mul_right (dvd_trans a.1 v)

theorem Route.unique (a : Route g h) (b : Route r h)
    (q : g.Coprime (Nat.factorial 26)) (v : r.Coprime (Nat.factorial 26)) : g = r :=
  Nat.dvd_antisymm (a.recover b q) (b.recover a v)

end Erdos195.Winch
