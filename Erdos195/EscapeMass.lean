import Erdos195.EscapeNat

/-!
# Escape of mass and the two time directions

For every fixed C, a box [0,Cn]² in the graph of the rank function
contains o(n) points. This formulation is invariant under inversion.
A stronger, one-sided concentration assertion holds without restricting
the spatial coordinates to the box.
-/

namespace Erdos195.Escape

variable {p r : ℕ → ℕ} {S : Finset ℕ} {C D m a n : ℕ}

private theorem column (h : ∀ x ∈ S, x ≤ C*n ∧ x%m = a) :
    S.card ≤ C*n/m + 1 := by
  rw [← Finset.card_range (C*n/m+1)]
  refine Finset.card_le_card_of_injOn (fun x => x/m) (fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h x hx).1))) ?_
  intro x hx y hy he
  change x/m = y/m at he
  have h₁ := Nat.mod_add_div x m
  rw [(h x hx).2,he,← (h y hy).2,Nat.mod_add_div] at h₁
  exact h₁.symm

private theorem cost (hw : 2*D*C ≤ m) (hn : 2*D ≤ n) :
    D*(C*n/m + 1) ≤ n := by
  have hh := Nat.mul_le_mul_right (C*n/m) hw
  have hu := hh.trans (Nat.mul_div_le (C*n) m)
  by_cases hc : C = 0
  · subst C
    simpa using (by omega : D ≤ n)
  rw [mul_comm _ C,mul_assoc] at hu
  have hh' := Nat.le_of_mul_le_mul_left hu (by omega)
  rw [mul_add,mul_one]
  rw [mul_assoc] at hh'
  omega

/-- Among all names appearing by time Cn, all but o(n) are in the
specified residue, including names with no spatial size bound. -/
theorem Limit.outside (h : Limit p r) (k C D : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℕ,
      (∀ x ∈ S, p x ≤ C*n ∧ x%2^k ≠ r k) → D*S.card ≤ n := by
  obtain ⟨T,ht⟩ := (h k).2.2 (2*(D+1)*(C+1))
  refine ⟨2*(D+1)*(T+1),fun n hn S hs => ?_⟩
  let m := 2*(D+1)
  have hm : 0 < m := by unfold m; omega
  have hw (x : ℕ) (hx : x ∈ S) : x ≤ n/m := by
    refine (Nat.le_div_iff_mul_le hm).mpr ?_
    rw [mul_comm]
    by_cases hT : x < T
    · exact (Nat.mul_le_mul_left m (by omega : x ≤ T+1)).trans hn
    obtain ⟨hu,he⟩ := hs x hx
    have hh := lt_of_not_ge (mt (ht x (by omega)) he)
    have hh' := hh.trans_le (hu.trans (Nat.mul_le_mul_right n (Nat.le_succ C)))
    rw [mul_comm _ (C+1),mul_assoc] at hh'
    exact (Nat.lt_of_mul_lt_mul_left hh').le
  have hh : S.card ≤ n/m + 1 := by
    rw [← Finset.card_range (n/m+1)]
    exact Finset.card_le_card (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hw x hx)))
  have hb : m ≤ n :=
    (Nat.le_mul_of_pos_right m (Nat.succ_pos T)).trans hn
  refine (Nat.mul_le_mul_left D hh).trans ?_
  simpa only [one_mul] using cost (C := 1) (D := D) (n := n) (m := m)
    (by unfold m; omega) (by unfold m at hb; omega)

/-- The graph avoids the positive-density part of any linearly
expanding square. -/
theorem Limit.box (h : Limit p r) (C D : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℕ,
      (∀ x ∈ S, x ≤ C*n ∧ p x ≤ C*n) → D*S.card ≤ n := by
  let k := 2*(2*D)*C
  obtain ⟨T,ht⟩ := h.outside k C (2*D)
  refine ⟨max T (2*(2*D)),fun n hn S hs => ?_⟩
  let P := fun x : ℕ => x%2^k = r k
  have hf := ht n (by omega) (S.filter (fun x => ¬ P x)) (by
    intro x hx
    obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
    exact ⟨(hs x hx).2,hh⟩)
  have hh := column (C := C) (n := n) (S := S.filter P) (m := 2^k) (a := r k) (by
    intro x hx
    obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
    exact ⟨(hs x hx).1,hh⟩)
  have hu := (Nat.mul_le_mul_left (2*D) hh).trans (cost
    (show 2*(2*D)*C ≤ 2^k from (Nat.lt_two_pow_self (n := k)).le) (by omega))
  rw [← Finset.card_filter_add_card_filter_not (s := S) P,mul_add]
  rw [mul_assoc] at hf hu
  omega

/-- A finite number of channels still implies vanishing mass. -/
theorem Canopy.box (h : Canopy p) (C D : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset ℕ,
      (∀ x ∈ S, x ≤ C*n ∧ p x ≤ C*n) → D*S.card ≤ n := by
  induction h generalizing D with
  | one e => exact e.box C D
  | @split p _ _ ih ih' =>
    obtain ⟨T,ht⟩ := ih (2*D)
    obtain ⟨U,hu⟩ := ih' (2*D)
    refine ⟨max T U,fun n hn S hs => ?_⟩
    let P (x : ℕ) := x%2 = 0
    let g (x : ℕ) := x/2
    have hc : ∀ s : Finset ℕ, ∀ i : ℕ, (∀ x ∈ s, x%2 = i ∧ x ∈ S) →
        (∃ h : Set.InjOn g ↑s, ∀ x ∈ s.image g, x ≤ C*n ∧ p (2*x+i) ≤ C*n) := by
      intro s i hi
      refine ⟨?_,?_⟩
      · intro x hx y hy he
        have := (hi x hx).1
        have := (hi y hy).1
        unfold g at he
        omega
      · intro y hy
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨he,hx⟩ := hi x hx
        have hh := hs x hx
        unfold g
        rw [show 2*(x/2)+i = x by omega]
        exact ⟨by omega,hh.2⟩
    obtain ⟨ha,hb⟩ := hc (S.filter P) 0 (by
      intro x hx
      exact (Finset.mem_filter.mp hx).symm)
    obtain ⟨ha',hb'⟩ := hc (S.filter (fun x => ¬ P x)) 1 (by
      intro x hx
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hx
      unfold P at he
      exact ⟨by omega,hx⟩)
    simp only [add_zero] at hb
    have h₁ := ht n (by omega) _ hb
    have h₂ := hu n (by omega) _ hb'
    rw [Finset.card_image_of_injOn ha,mul_assoc] at h₁
    rw [Finset.card_image_of_injOn ha',mul_assoc] at h₂
    rw [← Finset.card_filter_add_card_filter_not (s := S) P,mul_add]
    omega

def Escapes (p : ℕ → ℕ) : Prop :=
  ∀ C D : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    D*((Finset.range n).filter (fun x => p x ≤ C*x)).card ≤ n

def Concentrated (f r : ℕ → ℕ) : Prop :=
  ∀ k D : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    D*((Finset.range n).filter (fun i => f i%2^k ≠ r k)).card ≤ n

theorem Canopy.rank (h : Canopy p) : Escapes p := by
  intro C D
  obtain ⟨T,ht⟩ := h.box (C+1) D
  refine ⟨T,fun n hn => ht n hn _ ?_⟩
  intro x hx
  obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
  have hx' := (Finset.mem_range.mp hx).le
  rw [add_mul,one_mul]
  exact ⟨by omega,(hh.trans (Nat.mul_le_mul_left C hx')).trans (by omega)⟩

theorem Canopy.inverse {f : ℕ ≃ ℕ} (h : Canopy f.symm) : Escapes f := by
  intro C D
  obtain ⟨T,ht⟩ := h.box (C+1) D
  refine ⟨T,fun n hn => ?_⟩
  rw [← Finset.card_image_of_injective _ f.injective]
  apply ht n hn
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
  have hi' := (Finset.mem_range.mp hi).le
  rw [f.symm_apply_apply,add_mul,one_mul]
  exact ⟨(hh.trans (Nat.mul_le_mul_left C hi')).trans (by omega),by omega⟩

theorem Limit.density {f : ℕ ≃ ℕ} (h : Limit f.symm r) : Concentrated f r := by
  intro k D
  obtain ⟨T,ht⟩ := h.outside k 1 D
  refine ⟨T,fun n hn => ?_⟩
  rw [← Finset.card_image_of_injective _ f.injective]
  apply ht n hn
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi,hh⟩ := Finset.mem_filter.mp hi
  rw [f.symm_apply_apply,one_mul]
  exact ⟨(Finset.mem_range.mp hi).le,hh⟩

theorem Limit.hits {f : ℕ ≃ ℕ} {r : ℕ → ℕ} (h : Limit f.symm r)
    (k T : ℕ) : ∃ x : ℕ, T ≤ x ∧ x%2^k = r k ∧ f.symm x ≤ x := by
  obtain ⟨U,hu⟩ := (h k).2.2 1
  let L := max T U
  have hh : ∃ i ≤ L, L ≤ f i := by
    by_contra! hsmall
    have hc : ((Finset.range (L+1)).image f).card ≤ (Finset.range L).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hsmall i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    rw [Finset.card_image_of_injective _ f.injective,Finset.card_range,Finset.card_range] at hc
    omega
  obtain ⟨i,hi,hx⟩ := hh
  have hp : f.symm (f i) ≤ 1*f i := by rw [f.symm_apply_apply,one_mul]; exact hi.trans hx
  exact ⟨f i,(le_max_left T U).trans hx,hu _ ((le_max_right T U).trans hx) hp,by simpa using hp⟩

theorem Limit.unique {f : ℕ ≃ ℕ} {u : ℕ → ℕ} (h : Limit f.symm r)
    (g : Limit f.symm u) : u = r := by
  funext k
  obtain ⟨U,hu⟩ := (g k).2.2 1
  obtain ⟨x,hx,he,hp⟩ := h.hits k U
  exact (hu x hx (by simpa using hp)).symm.trans he

end Erdos195.Escape

namespace Erdos195

open Escape

/-- An asymmetric four-free permutation with no decreasing three must
escape linearly bounded boxes in both directions. Its values converge
in density to a single 2-adic point. -/
theorem directional_escape {f : ℕ ≃ ℕ} (h : Forward f.symm)
    (h₃ : ∀ x t : ℕ, 0 < t → f.symm (x+2*t) < f.symm (x+t) →
      f.symm (x+t) < f.symm x → False) :
    Escapes f ∧ Escapes f.symm ∧ ∃! r, Limit f.symm r ∧ Concentrated f r := by
  rcases escape_or_square f.symm.injective h with ⟨r,hr⟩ | ⟨_,hs⟩
  · have hh : Canopy f.symm := .one hr
    exact ⟨hh.inverse,hh.rank,r,⟨hr,hr.density⟩,fun _ e => hr.unique e.1⟩
  obtain ⟨x,t,_,ht,_,_,h₁,h₂⟩ := hs 0 0
  exact (h₃ x t ht h₁ h₂).elim

/-- Failure of either density conclusion forces both inward recurrences. -/
theorem escape_or_recur {f : ℕ ≃ ℕ} (h : Forward f.symm) :
    (Escapes f ∧ Escapes f.symm) ∨ ∃ r, Coherent r ∧ Recurrent f.symm r ∧ Rooted f.symm r := by
  rcases escape_tree f.symm.injective h with ⟨hh,_⟩ | w
  · exact .inl ⟨hh.inverse,hh.rank⟩
  · exact .inr w

end Erdos195
