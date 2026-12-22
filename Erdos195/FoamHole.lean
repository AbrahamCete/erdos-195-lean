import Erdos195.FoamRebase

/-! # Every coarse cylinder has a universal landing child -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

variable {A : ℕ → ℕ} {a d k j J : ℕ}

theorem first (h : Function.Injective A) (p : 0 < k) (v : k ≤ 2) :
    ∃ r : Fin (k+1), ∀ b : ℕ, b%(k+1)=r.val → Fan A k (k+1) (b+1) := by
  let x (i : Fin (k+1)) := i.val
  have g : Basis k (univ.image fun i => x i+1) :=
    transversals x fun i => Nat.mod_eq_of_lt i.isLt
  obtain ⟨q,o,w⟩ := (complete g).fan p v h
  obtain ⟨i,_,rfl⟩ := mem_image.mp o
  rw [mul_one] at w
  refine ⟨i,fun b e => w.same ?_⟩
  rw [Nat.add_mod,e,show x i = i.val from rfl,Nat.add_mod (↑i) 1,Nat.mod_eq_of_lt i.isLt]

theorem hole (h : Function.Injective A) (p : 0 < k) (v : k ≤ 2) (l : j < J)
    (w : a < (k+1)^j) :
    ∃ r : Fin (k+1), ∀ b : ℕ, b%(k+1)=r.val → Fan A k ((k+1)^J) (a+(k+1)^j*b+1) := by
  let d := (k+1)^j
  have g := scale h (show 0<d by unfold d;positivity) (d-1-a)
  obtain ⟨r,o⟩ := first g p v
  refine ⟨r,fun b e => ((o b e).chart w).zoom ?_⟩
  rw [←pow_succ]
  exact pow_dvd_pow _ l

theorem binary (h : Function.Injective A) (J : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 1 ∧ ∀ x : ℕ, ¬ Fan A 1 (2^J) (x+1) → x%2^J ∈ S := by
  have choose (j : ℕ) (l : j ≤ J) :
      ∃ r, ∀ x : ℕ, ¬ Fan A 1 (2^J) (x+1) → x%2^j = r := by
    induction j with
    | zero => exact ⟨0,fun _ _ => by simp [Nat.mod_one]⟩
    | succ j ih =>
      obtain ⟨r,u⟩ := ih (by omega)
      by_cases t : r < 2^j
      · obtain ⟨a,g⟩ := hole h (k := 1) (by decide) (by decide) l t
        refine ⟨r+2^j*(1-a.val),fun x b => ?_⟩
        have v := u x b
        have f : x/2^j%2 ≠ a.val := by
          intro c
          have z := g (x/2^j) c
          rw [← v] at z
          exact b (by simpa only [Nat.mod_add_div] using z)
        rw [pow_succ,Nat.mod_mul,v,show x/2^j%2=1-a.val by omega]
      exact ⟨0,fun x b => False.elim (t (u x b ▸ Nat.mod_lt x (by positivity)))⟩
  obtain ⟨r,e⟩ := choose J le_rfl
  exact ⟨{r},by simp,fun x b => mem_singleton.mpr (e x b)⟩

end Erdos195.Foam
