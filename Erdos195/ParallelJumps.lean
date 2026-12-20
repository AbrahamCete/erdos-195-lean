import Erdos195.CollisionGrid

/-! # Packing many equal-step monotone triples on disjoint supports -/

namespace Erdos195.Parallel

open Torrent Finset

def Witness (p : Ranking) (n : ℕ) (R : RelationZ) (M W h x : ℤ) :=
  -5*M ≤ x ∧ x+2*h ≤ W ∧ n ≤ p x ∧ n ≤ p (x+h) ∧ n ≤ p (x+2*h) ∧ Jump R h x

/-- All starts are left endpoints in the ordinary spatial order.
The disjunction selects a common temporal orientation for the whole family. -/
def Pack (p : Ranking) (n : ℕ) (R : RelationZ) (M W h : ℤ) (k : ℕ) :=
  ∃ A : Finset ℤ, A.card = k ∧
    (∀ x ∈ A, -5*M ≤ x ∧ x+2*h ≤ W ∧ n ≤ p x ∧ n ≤ p (x+h) ∧ n ≤ p (x+2*h)) ∧
    ((∀ x ∈ A, R x (x+h) ∧ R (x+h) (x+2*h)) ∨
     (∀ x ∈ A, R (x+2*h) (x+h) ∧ R (x+h) x)) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ i j : ℤ, 0 ≤ i → i ≤ 2 → 0 ≤ j → j ≤ 2 →
      x+i*h = y+j*h → x = y)

variable {p : Ranking} {R : RelationZ} {n k : ℕ} {M W h : ℤ}

private theorem third {Q : ℤ → Prop} (hq : Many (3*k) Q) (c : ℤ → ℤ) :
    ∃ r : ℤ, Many k (fun x => Q x ∧ c x % 3 = r) := by
  classical
  by_cases hk : k = 0
  · exact ⟨0,∅,by omega,by simp⟩
  obtain ⟨A,ha,hA⟩ := hq
  let f (x : ℤ) := (c x % 3).toNat
  have hm : Set.MapsTo f ↑A ↑(range 3) := fun x _ => mem_range.mpr (by unfold f; omega)
  by_contra! h
  have hn (r : ℕ) (_ : r ∈ range 3) : #{x ∈ A | f x = r} ≤ k-1 := by
    by_contra! hn
    refine h r ⟨A.filter (fun x => f x = r),by omega,?_⟩
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact ⟨hA x hx,by unfold f at hh; omega⟩
  have hh := sum_le_sum hn
  rw [← card_eq_sum_card_fiberwise hm,sum_const,smul_eq_mul,card_range] at hh
  omega

private theorem apart {x y i j : ℤ} (hh : 0 < h) (he : x/h%3 = y/h%3)
    (hi : 0 ≤ i) (hi' : i ≤ 2) (hj : 0 ≤ j) (hj' : j ≤ 2)
    (hxy : x+i*h = y+j*h) : x = y := by
  have hh' := congrArg (· / h) hxy
  rw [Int.add_mul_ediv_right _ _ hh.ne',Int.add_mul_ediv_right _ _ hh.ne'] at hh'
  rw [show i = j by omega] at hxy
  exact add_right_cancel hxy

theorem sparse (hr : Line R) (hh : 0 < h) (hs : ¬ Pack p n R M W h k) :
    Few (6*k) (Witness p n R M W h) := by
  intro hd
  apply hs
  have hc : ∃ t : Prop, Many (3*k) (fun x =>
      Witness p n R M W h x ∧ (Sign R h x ↔ t)) := by
    rcases hd.either (k := 3*k) (m := 3*k)
      (R := fun x => Witness p n R M W h x ∧ Sign R h x)
      (S := fun x => Witness p n R M W h x ∧ ¬ Sign R h x) (by omega)
      (fun x hx => (Classical.em (Sign R h x)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩))
      with hp | hn
    · exact ⟨True,hp.mono (fun _ hx => ⟨hx.1,iff_true_intro hx.2⟩)⟩
    · exact ⟨False,hn.mono (fun _ hx => ⟨hx.1,iff_false_intro hx.2⟩)⟩
  obtain ⟨t,ht⟩ := hc
  obtain ⟨r,hc⟩ := third ht (fun x => x/h)
  obtain ⟨A,ha,hA⟩ := hc.take le_rfl
  refine ⟨A,ha,?_,?_,?_⟩
  · intro x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := (hA x hx).1.1
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · by_cases ht : t
    · left
      intro x hx
      obtain ⟨⟨⟨_,_,_,_,_,hw⟩,hp⟩,_⟩ := hA x hx
      rw [show x+2*h = x+h+h by omega]
      exact ⟨hp.mpr ht,hw.mp (hp.mpr ht)⟩
    · right
      intro x hx
      obtain ⟨⟨⟨_,_,_,_,_,hw⟩,hp⟩,_⟩ := hA x hx
      rw [show x+2*h = x+h+h by omega]
      exact ⟨(hr.flip (by omega)).mpr (mt hw.mpr (mt hp.mp ht)),
        (hr.flip (by omega)).mpr (mt hp.mp ht)⟩
  · intro x hx y hy i j
    exact apart hh ((hA x hx).2.trans (hA y hy).2.symm)

end Erdos195.Parallel
