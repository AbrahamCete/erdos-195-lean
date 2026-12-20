import Erdos195.HarbourThreshold

/-!
# A weak local block hypothesis on a genuine permutation

Only a positive block and comparisons out to four times its cap
are tested. There is no assumption about negative terms, the order
of any other large block, or the choice of a common binary order.
-/

namespace Erdos195.Harbour

open Sieve Ray Island

structure Rail (f : ℕ ≃ ℤ) (V B : ℕ) (e : Preference) (F : Set ℤ) : Prop where
  finite : F.Finite
  bound : ∀ x ∈ F, x.natAbs ≤ B
  inside : ∀ x ∈ F, ∀ y ∈ F, V < x → V < y →
    code e x < code e y → f.symm x < f.symm y
  cut : ∀ x ∈ F, ∀ y ∉ F, V < x → x < y → y ≤ (2:ℤ)*B → f.symm x < f.symm y
  lower : ∀ y ∈ F, ∀ x : ℤ, V < x → x < y → code e x < code e y → x ∈ F
  outside : ∀ x ∉ F, ∀ y ∉ F, V < x → x < y → y ≤ (4:ℤ)*B →
    code e x < code e y → f.symm x < f.symm y

def Aligned (f : ℕ ≃ ℤ) :=
  ∀ K : ℕ, ∃ V B e F, Rail f V B e F ∧ Core F (K*(V+1))

variable {f : ℕ ≃ ℤ} {V B W k : ℕ} {e : Preference} {F : Set ℤ}
  {A : Angle} {D : Set ℕ} {a b c : ℤ}

theorem Rail.four (h : Rail f V B e F) (hv : V ≤ W) (l : Leak A W D e F k b c) :
    Four f (2*b-c) b := by
  have ha := l.large
  have hb := l.first
  have hc := l.next
  have hB := h.bound b l.right
  have ho : code e (2*b-c) < code e b := (l.split.order_third _).mpr l.order
  have h₀ : 2*b-(2*b-c) = c := by omega
  have h₁ : 3*b-2*(2*b-c) = 2*c-b := by omega
  have hd := (l.split.third.order_last _).mpr ho
  rw [h₀,h₁] at hd
  have hn : 2*c-b ∉ F :=
    fun hu => l.absent (h.lower _ hu c (by omega) (by omega) hd)
  unfold Four
  rw [h₀,h₁]
  exact ⟨h.inside _ l.left _ l.right (by omega) (by omega) ho,
    h.cut _ l.right c l.absent (by omega) hc (by omega),
    h.outside c l.absent _ hn (by omega) (by omega) (by omega) hd⟩

namespace Run

variable {u g : ℕ → ℕ} {T : ℕ} {p : Run u g T} {i : ℕ} {x y : ℤ}

theorem from_pos (hf : p.deck.Orders f) (h : p.pos x < p.pos y) :
    f.symm x < f.symm y := by
  rcases lt_or_ge (f.symm x) (f.symm y) with hh | hh
  · exact hh
  rcases lt_or_eq_of_le hh with ht | ht
  · exact False.elim (lt_asymm h (hf _ _ ht))
  · exact False.elim ((ne_of_lt h) (congrArg p.pos (f.symm.injective ht.symm)))

theorem in_order (hf : p.deck.Orders f) (hx : p.stage x = i) (hy : p.stage y = i)
    (ho : code (p.R i).q x < code (p.R i).q y) : f.symm x < f.symm y := by
  apply from_pos hf
  apply Prod.Lex.lt_iff.mpr
  right
  refine ⟨hx.trans hy.symm,?_⟩
  change code (p.R (p.stage x)).q x < code (p.R (p.stage y)).q y
  rwa [hx,hy]

theorem old_bound (hx : p.stage x < i+1) : x.natAbs ≤ (p.R i).C :=
  p.small (Nat.le_of_lt_succ hx)

theorem row_mem (hi : (i+1)%2 = 0) (hx : x ∈ (p.R (i+1)).F)
    (hh : ((p.R i).C:ℤ) < x) : p.stage x = i+1 := by
  have hf : Face (i+1) x := by simp [Face,hi]; omega
  have hu := p.deck.first (i := i+1) ⟨hf,hx⟩
  exact (lt_or_eq_of_le hu).resolve_left (fun ht => by have := old_bound ht; omega)

theorem beyond (hx : x ∉ (p.R (i+1)).F) : i+1 < p.stage x := by
  by_contra! h
  rcases lt_or_eq_of_le h with ht | ht
  · have := old_bound ht
    have := p.growth i
    exact hx ((p.R (i+1)).cover (show x.natAbs ≤ 5*(p.R (i+1)).M by omega))
  · exact hx (p.on_row ht).2

end Run
end Erdos195.Harbour
