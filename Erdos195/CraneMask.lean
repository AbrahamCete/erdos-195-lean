import Erdos195.CraneComb

/-! # One additional global residue per ternary digit -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

variable {P : ℕ → Prop}

structure Level (P : ℕ → Prop) (j : ℕ) : Prop where
  hole : ∀ a : ℕ, a < 3^j → ∃ r : Fin 3, ∀ b : ℕ, b%3=r.val → P (a+3^j*b)
  branch : ∀ x y z w, ¬ P x → ¬ P y → ¬ P z → ¬ P w →
    Fork j x y → Fork j z w → x%3^j = z%3^j

theorem Comb.level (h : Comb P) (j : ℕ) : Level P j :=
  ⟨h.porous (3^j),h.branch j⟩

theorem Level.choose {j : ℕ} (h : Level P j) :
    ∃ r : ℕ, r < 3^j ∧ ∀ x y, ¬ P x → ¬ P y → Fork j x y → x%3^j = r := by
  by_cases z : ∃ a b, ¬P a ∧ ¬P b ∧ Fork j a b
  · obtain ⟨a,b,c,e,v⟩ := z
    exact ⟨a%3^j,Nat.mod_lt _ (by positivity),fun x y l k u => h.branch x y a b l k c e u v⟩
  exact ⟨0,by positivity,fun x y l k u => False.elim (z ⟨x,y,l,k,u⟩)⟩

/-- At each old residue predict a single next digit. Across *all*
residues together one extra class suffices for every prediction error. -/
theorem Level.predict {j : ℕ} (h : Level P j) :
    ∃ f : ℕ → ℕ, ∃ b : ℕ, ∀ x : ℕ, ¬P x →
      x%(3^(j+1)) = f (x%3^j) ∨ x%(3^(j+1)) = b := by
  classical
  let d := 3^j
  obtain ⟨r,l,u⟩ := h.choose
  obtain ⟨a,w⟩ := h.hole _ l
  have pick (i : ℕ) : ∃ c : ℕ, ∀ x : ℕ, ¬P x → x%d=i → i ≠ r → x/d%3=c := by
    by_cases v : ∃ y : ℕ, ¬ P y ∧ y%d=i
    · obtain ⟨y,k,m⟩ := v
      refine ⟨y/d%3,fun x t e b => ?_⟩
      by_contra q
      exact b (e.symm.trans (u x y t k ⟨e.trans m.symm,q⟩))
    exact ⟨0,fun x t e _ => False.elim (v ⟨x,t,e⟩)⟩
  choose c g using pick
  refine ⟨fun i => i+d*(if i=r then (a.val+1)%3 else c i),
    r+d*((a.val+2)%3),fun x q => ?_⟩
  rw [pow_succ,Nat.mod_mul]
  change x%d+d*(x/d%3) = x%d+d*(if x%d=r then (a.val+1)%3 else c (x%d)) ∨
    x%d+d*(x/d%3) = r+d*((a.val+2)%3)
  split
  next b =>
    have t : x/d%3 ≠ a.val := by
      intro e
      have m := w (x/d) e
      rw [←b] at m
      exact q (by rwa [Nat.mod_add_div] at m)
    have z : x/d%3 = (a.val+1)%3 ∨ x/d%3 = (a.val+2)%3 := by omega
    rcases z with z|z
    · left;rw [z]
    right;rw [b,z]
  next b => exact Or.inl (by rw [g (x%d) x q rfl b])

theorem Level.cover (j : ℕ) (h : ∀ i < j, Level P i) :
    ∃ S : Finset ℕ, S.card ≤ j+1 ∧ ∀ x : ℕ, ¬P x → x%3^j ∈ S := by
  induction j with
  | zero => exact ⟨{0},by simp,by simp [Nat.mod_one]⟩
  | succ j ih =>
    obtain ⟨S,l,m⟩ := ih (fun i l => h i (by omega))
    obtain ⟨f,b,g⟩ := (h j (by omega)).predict
    refine ⟨insert b (S.image f),?_,fun x v => ?_⟩
    · exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans l) _)
    rcases g _ v with e|e
    · exact mem_insert_of_mem (mem_image.mpr ⟨_,m x v,e.symm⟩)
    rw [e];exact mem_insert_self ..

theorem Comb.choose (h : Comb P) (j : ℕ) :
    ∃ r : ℕ, r < 3^j ∧ ∀ x y, ¬ P x → ¬ P y → Fork j x y → x%3^j = r :=
  (h.level j).choose

theorem Comb.predict (h : Comb P) (j : ℕ) :
    ∃ f : ℕ → ℕ, ∃ b : ℕ, ∀ x : ℕ, ¬P x →
      x%(3^(j+1)) = f (x%3^j) ∨ x%(3^(j+1)) = b :=
  (h.level j).predict

theorem Comb.cover (h : Comb P) (j : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ j+1 ∧ ∀ x : ℕ, ¬P x → x%3^j ∈ S :=
  Level.cover j fun i _ => h.level i

end Erdos195.Crane
