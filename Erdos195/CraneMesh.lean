import Erdos195.CraneMask

/-! # Logarithmic exception sets for exact three-halves rises on every clock -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

variable {A : ℕ → ℕ} {a d b : ℕ}

/-- The clock can be reindexed before paying a fork. -/
theorem rescale (l : a < d)
    (v : Heavy (Edge (fun n => A (d-1-a+d*n)) 2 (b+1))) :
    Heavy (fun t => d ∣ t ∧ Edge A 2 (a+d*b+1) t) := by
  have p : 0 < d := by omega
  apply v.zoom p
  rintro t ⟨j,w⟩
  have h := Nat.mul_lt_mul_of_pos_left j p
  rw [mul_add,mul_one] at h
  have eq (m : ℕ) (mp : 0 < m) :
      m*(d*t)-(a+d*b+1)=d-1-a+d*(m*t-(b+1)) := by
    rw [mul_left_comm m,Nat.mul_sub,mul_add,mul_one]
    have := Nat.mul_le_mul_left d (Nat.le_mul_of_pos_left t mp)
    omega
  refine ⟨dvd_mul_right ..,by omega,?_⟩
  rwa [eq 2 (by decide),eq _ (by decide)]

theorem rises (i : Function.Injective A) : Comb (fun x => Heavy (Edge A 2 (x+1))) := by
  apply Pays.comb
  · intro d a l s j p v
    have g : Function.Injective (fun n => A (d-1-a+d*n)) := by
      intro m n e
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (Nat.add_left_cancel (i e))
    obtain ⟨q,o,w⟩ := edge p v g
    obtain ⟨b,t,rfl⟩ := mem_image.mp o
    exact ⟨b,t,(rescale l w).mono fun _ r => r.2⟩
  intro d a l
  obtain ⟨r,q⟩ := whole_mesh (by decide : 0<2) le_rfl i l
  exact ⟨r,fun b e => (q b e).mono fun _ f => f.2⟩

theorem clock_mask (i : Function.Injective A) (j : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ j+1 ∧ ∀ x : ℕ, ¬ Heavy (Edge A 2 (x+1)) → x%3^j ∈ S :=
  (rises i).cover j

open Erdos195.RayMerge Erdos195.Bow
variable {B : Ray}

theorem comb (i : Function.Injective A) (q : Function.Injective B) (h : NoCross A B) :
    Comb (Rich A B 2) := by
  apply (rises i).mono
  intro y f
  obtain ⟨L,u⟩ := late i q y
  refine (f.late L).mono ?_
  rintro t ⟨w,g⟩
  obtain ⟨s,tb,c⟩ := u t w
  exact read i h s tb c (by decide) le_rfl g

/-- At most j+1 classes can miss the divergent direct 2+2 law. This holds
on both rays separately, without asking either ray to be internally clean. -/
theorem valleys (i : Function.Injective A) (q : Function.Injective B) (h : NoCross A B)
    (j : ℕ) : ∃ S : Finset ℕ, S.card ≤ j+1 ∧
      ∀ y : ℕ, ¬ Rich A B 2 y → y % (3^j) ∈ S :=
  (comb i q h).cover j

end Erdos195.Crane
