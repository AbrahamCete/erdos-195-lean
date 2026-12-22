import Erdos195.CableEdge

/-! # All anchors in one whole residue class, not only one transversal -/

namespace Erdos195.Cable
open Finset

variable {A : ℕ → ℕ} {k d z a : ℕ}

theorem transversals (x : Fin (k+1) → ℕ)
    (w : ∀ i, x i % (k+1) = i.val) :
    Basis k (univ.image fun i => x i+1) := by
  intro m
  let i : Fin (k+1) := ⟨k-m%(k+1),by omega⟩
  refine ⟨x i+1,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
  have u := Nat.mod_add_div m (k+1)
  have v := Nat.mod_add_div (x i) (k+1)
  have p := Nat.mod_lt m (show 0 < k+1 by omega)
  rw [w] at v
  refine ⟨m/(k+1)+x i/(k+1)+1,?_⟩
  rw [show i.val = k-m%(k+1) by rfl] at v
  rw [mul_add,mul_add,mul_one];omega

/-- For at least one child, *every* anchor in the child has a divergent
harmonic subseries of exact rises. -/
theorem whole (p : 0 < k) (v : k ≤ 2) (h : Function.Injective A) :
    ∃ r : Fin (k+1), ∀ b : ℕ, b % (k+1) = r.val → Heavy (Edge A k (b+1)) := by
  by_contra! no
  choose x u w using no
  obtain ⟨_,q,e⟩ := (transversals x u).edge p v h
  obtain ⟨i,_,rfl⟩ := mem_image.mp q
  exact w i e

theorem Heavy.zoom {P R : ℕ → Prop} (h : Heavy P) (hd : 0 < d)
    (g : ∀ t, P t → R (d*t)) : Heavy R := by
  intro v
  apply h
  exact (v.pull hd 0).mono (by simpa)

theorem whole_mesh (p : 0 < k) (v : k ≤ 2) (h : Function.Injective A)
    (l : a < d) :
    ∃ r : Fin (k+1), ∀ b : ℕ, b % (k+1) = r.val →
      Heavy (fun t => d ∣ t ∧ Edge A k (a+d*b+1) t) := by
  let z := d-1-a
  let B (i : ℕ) := A (z+d*i)
  have dp : 0 < d := by omega
  have g : Function.Injective B := by
    intro i j e
    exact Nat.eq_of_mul_eq_mul_left dp (Nat.add_left_cancel (h e))
  obtain ⟨r,q⟩ := whole p v g
  refine ⟨r,fun b e => (q b e).zoom dp ?_⟩
  rintro t ⟨c,u⟩
  have cap := Nat.mul_lt_mul_of_pos_left c dp
  rw [mul_add,mul_one] at cap
  have eq (m : ℕ) (mp : 0 < m) :
      m*(d*t)-(a+d*b+1)=z+d*(m*t-(b+1)) := by
    rw [mul_left_comm m,Nat.mul_sub,mul_add,mul_one]
    have w := Nat.mul_le_mul_left d (Nat.le_mul_of_pos_left t mp)
    unfold z;omega
  refine ⟨dvd_mul_right ..,by omega,?_⟩
  rwa [eq k p,eq _ (Nat.succ_pos k)]

end Erdos195.Cable
