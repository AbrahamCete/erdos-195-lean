import Erdos195.FoamHole

/-! # A logarithmic global mask for common landings -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

variable {A : ℕ → ℕ} {a x y z w j J : ℕ}

theorem separate (h : Function.Injective A) (l : j+1 < J)
    (b : ¬ Fan A 2 (3^J) (x+1)) (c : ¬ Fan A 2 (3^J) (y+1))
    (e : ¬ Fan A 2 (3^J) (z+1)) (f : ¬ Fan A 2 (3^J) (w+1))
    (v : Fork (j+1) x y) (u : Fork (j+1) z w) : x%3=z%3 := by
  by_contra g
  obtain ⟨p,t⟩ := quad v u g
  obtain ⟨_,r⟩ := delayed p t
  obtain ⟨q,o,k⟩ := r.fan (by decide) le_rfl h
  obtain ⟨n,d,rfl⟩ := mem_image.mp o
  have i : Fan A 2 (3^J) (n+1) := k.zoom (by
    change 3*3^(j+1) ∣ 3^J
    rw [←pow_succ']
    exact pow_dvd_pow _ l)
  simp only [mem_insert,mem_singleton] at d
  rcases d with rfl|rfl|rfl|rfl <;> contradiction

theorem shrink (e : x%3 = a) (b : ¬ Fan A 2 (3^(J+1)) (x+1)) :
    ¬ Fan (fun i => A (3-1-a+3*i)) 2 (3^J) (x/3+1) := by
  intro v
  have w := v.chart (by omega : a < 3)
  rw [←pow_succ',←e,Nat.mod_add_div] at w
  exact b w

theorem branch (h : Function.Injective A) (l : j < J)
    (b : ¬ Fan A 2 (3^J) (x+1)) (c : ¬ Fan A 2 (3^J) (y+1))
    (e : ¬ Fan A 2 (3^J) (z+1)) (f : ¬ Fan A 2 (3^J) (w+1))
    (v : Fork j x y) (u : Fork j z w) : x%3^j=z%3^j := by
  induction j generalizing A x y z w J with
  | zero => simp [Nat.mod_one]
  | succ j ih =>
    cases J with
    | zero => omega
    | succ J =>
      have g := separate h l b c e f v u
      have m := ih (scale h (by decide : 0<3) (3-1-x%3)) (by omega : j<J)
        (shrink rfl b) (shrink v.first.symm c) (shrink g.symm e)
        (shrink (g.trans u.first).symm f) v.down u.down
      rw [pow_succ',Nat.mod_mul,Nat.mod_mul,m,g]

theorem ternary (h : Function.Injective A) (J : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ J+1 ∧ ∀ x : ℕ, ¬ Fan A 2 (3^J) (x+1) → x%3^J ∈ S := by
  apply Level.cover
  intro j l
  exact ⟨fun _ w => hole h (k := 2) (by decide) le_rfl l w,
    fun _ _ _ _ => branch h l⟩

end Erdos195.Foam
