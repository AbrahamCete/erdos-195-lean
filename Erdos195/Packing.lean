import Erdos195.Spacing

/-!
# Interval estimates for spaced sets

No limiting or measurability conventions are needed. All estimates are
uniform in the location of the interval and use its integer diameter.
-/

namespace Erdos195.Thin

def ZeroBanach (S : Set ℤ) := ∀ D : ℕ, ∃ B : ℕ, ∀ w : ℕ, B ≤ w →
  ∀ a : ℤ, D * (S ∩ Set.Icc a (a+w)).ncard ≤ w

variable {S T : Set ℤ} {n : ℕ} {a : ℤ} {w : ℕ}

private theorem pack_finset (D : ℕ) (s : Finset ℤ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → D ≤ 8192*(x-y).natAbs)
    (l u : ℤ) (hl : ∀ x ∈ s, l ≤ x) (hu : ∀ x ∈ s, x ≤ u) :
    D*(s.card-1) ≤ 8192*(u-l).toNat := by
  induction s using Finset.induction_on_min generalizing l with
  | empty => simp
  | insert x s hx ih =>
    have hn : x ∉ s := fun he => (hx x he).false
    rw [Finset.card_insert_of_notMem hn, Nat.add_sub_cancel]
    by_cases hs : s.Nonempty
    · let y := s.min' hs
      have hy : y ∈ s := Finset.min'_mem _ _
      have hxy := hx y hy
      have hl' := hl x (Finset.mem_insert_self _ _)
      have hu' := hu y (Finset.mem_insert_of_mem hy)
      have hd := h x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) hxy.ne
      have hh := ih (fun a ha b hb => h a (Finset.mem_insert_of_mem ha)
        b (Finset.mem_insert_of_mem hb)) y (fun _ hz => Finset.min'_le _ _ hz)
        (fun z hz => hu z (Finset.mem_insert_of_mem hz))
      have hc := Finset.card_pos.mpr hs
      rw [show D*s.card = D*(s.card-1)+D by
        rw [← Nat.mul_succ, show (s.card-1).succ = s.card by omega]]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

def Distant (S : Set ℤ) (R D : ℕ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
  R ≤ x.natAbs → D ≤ 8192*(x-y).natAbs

def Vanish (S : Set ℤ) := ∀ D, ∃ R, Distant S R D

variable {R D : ℕ}

theorem Distant.pack (h : Distant S R D) (ht : T ⊆ S ∩ Set.Icc a (a+w))
    (hf : ∀ x ∈ T, R ≤ x.natAbs) :
    D*(T.ncard-1) ≤ 8192*w := by
  have hfin := ((Set.finite_Icc a (a+w)).inter_of_right S).subset ht
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hp := pack_finset (D) hfin.toFinset
    (fun x hx y hy hne => h x (ht (hfin.mem_toFinset.mp hx)).1 y
      (ht (hfin.mem_toFinset.mp hy)).1 hne (hf _ (hfin.mem_toFinset.mp hx))) a (a+w)
    (fun x hx => (ht (hfin.mem_toFinset.mp hx)).2.1)
    (fun x hx => (ht (hfin.mem_toFinset.mp hx)).2.2)
  simpa using hp

/-- A global bound with the central interval absorbed into the additive term. -/
theorem Distant.count (h : Distant S R D) (a : ℤ) (w : ℕ) :
    D*((S ∩ Set.Icc a (a+w)).ncard - (2*R+2)) ≤ 8192*w := by
  let B := Set.Icc (-(R:ℤ)) R
  let A := S ∩ Set.Icc a (a+w)
  have h₁ : B.Finite := Set.finite_Icc _ _
  have h₂ : (A \ B).Finite := ((Set.finite_Icc _ _).inter_of_right S).subset
    (Set.sdiff_subset (s := A) (t := B))
  have hc : B.ncard = 2*R+1 := by
    unfold B
    rw [← Finset.coe_Icc,Set.ncard_coe_finset,Int.card_Icc]
    omega
  have hu : A.ncard ≤ (A \ B).ncard + B.ncard := by
    have hs : A ⊆ (A \ B) ∪ B := by
      intro x hx
      by_cases hg : x ∈ B
      · exact .inr hg
      · exact .inl ⟨hx,hg⟩
    exact (Set.ncard_le_ncard hs (h₂.union h₁)).trans (Set.ncard_union_le _ _)
  have ht : ∀ x ∈ A \ B, R ≤ x.natAbs := by
    rintro x ⟨_,hx⟩
    rw [show B = Set.Icc (-(R:ℤ)) R from rfl,Set.mem_Icc] at hx
    omega
  apply le_trans _ (h.pack (a := a) (w := w) Set.sdiff_subset ht)
  apply Nat.mul_le_mul_left
  change A.ncard - (2*R+2) ≤ (A \ B).ncard-1
  omega

theorem Vanish.zero (h : Vanish S) : ZeroBanach S := by
  intro D
  obtain ⟨A,hA⟩ := h (16384*D)
  let R := 2*A+2
  refine ⟨2*(D*R),?_⟩
  intro w hw a
  let m := (S ∩ Set.Icc a (a+w)).ncard
  have hc : 16384*D*(m-R) ≤ 8192*w := hA.count a w
  rw [mul_assoc] at hc
  have hm := Nat.mul_le_mul_left D (show m ≤ m-R+R by omega)
  rw [mul_add] at hm
  change D*m ≤ w
  omega

theorem ZeroBanach.union (h : ZeroBanach S) (g : ZeroBanach T) : ZeroBanach (S ∪ T) := by
  intro D
  obtain ⟨B,hB⟩ := h (2*D)
  obtain ⟨C,hC⟩ := g (2*D)
  refine ⟨max B C,?_⟩
  intro w hw a
  rw [Set.union_inter_distrib_right]
  apply le_trans (Nat.mul_le_mul_left D (Set.ncard_union_le _ _))
  rw [mul_add]
  have hs := hB w ((le_max_left _ _).trans hw) a
  have ht := hC w ((le_max_right _ _).trans hw) a
  rw [mul_assoc] at hs ht
  omega

theorem Vanish.infinite_compl (h : Vanish S) : Sᶜ.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨R,hR⟩ := h 8193
  let x := max a (R:ℤ)+1
  by_cases hx : x ∈ S
  · refine ⟨x+1,?_,by unfold x; omega⟩
    intro hy
    have ht := hR x hx (x+1) hy (by omega) (by unfold x; omega)
    omega
  · exact ⟨x,hx,by unfold x; omega⟩

theorem Spaced.distant (h : Spaced S) (n : ℕ) :
    Distant S (threshold n) (n*2^n) := fun x hx y hy hn => h x hx y hy hn n

theorem Spaced.pack (h : Spaced S) (ht : T ⊆ S ∩ Set.Icc a (a+w))
    (hf : ∀ x ∈ T, threshold n ≤ x.natAbs) :
    n*2^n*(T.ncard-1) ≤ 8192*w := (h.distant n).pack ht hf

theorem Spaced.count (h : Spaced S) (a : ℤ) (w n : ℕ) :
    n*2^n*((S ∩ Set.Icc a (a+w)).ncard - (2*threshold n+2)) ≤ 8192*w :=
  (h.distant n).count a w

theorem Spaced.vanish (h : Spaced S) : Vanish S := by
  intro D
  refine ⟨threshold D,?_⟩
  intro x hx y hy hn ht
  exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^D)).trans (h x hx y hy hn D ht)

theorem Spaced.zero (h : Spaced S) : ZeroBanach S := h.vanish.zero

theorem Spaced.infinite_compl (h : Spaced S) : Sᶜ.Infinite := h.vanish.infinite_compl

end Erdos195.Thin
