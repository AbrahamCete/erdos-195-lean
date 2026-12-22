import Erdos195.MastPower

/-! # Uniform ordering on any open cone forces a far radial order on a subgrid -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

/-- Positive rational bands whose powers overlap from exponent n onwards. -/
structure Reach (A B C n : ℕ) : Prop where
  pos : 0 < A
  lo : A < B
  span : B < C
  depth : 0 < n
  next : B^(n+1) ≤ A*C^n

variable {A B C n i L H x y : ℕ} {r : ℕ → ℕ → Prop}

theorem reach (p : 0 < A) (l : A < B) (h : B < C) :
    ∃ n : ℕ, Reach A B C n := by
  obtain ⟨n,hn,e⟩ := stretch h (by omega) B
  exact ⟨n,p,l,h,hn,by
    rw [pow_succ,mul_comm]
    exact e.le.trans (Nat.le_mul_of_pos_left _ p)⟩

theorem Reach.grow (s : Reach A B C n) : Reach A B C (n+1) where
  pos := s.pos
  lo := s.lo
  span := s.span
  depth := Nat.succ_pos _
  next := by
    rw [pow_succ B (n+1),pow_succ C,←mul_assoc]
    exact Nat.mul_le_mul s.next s.span.le

theorem Reach.cross (s : Reach A B C n)
    (low : B^n*x ≤ A^n*y) (high : A^L*y < B^L*x) :
    ∃ i : ℕ, 0 < i ∧ i ≤ L ∧ B^i*x ≤ A^i*y ∧ A^i*y ≤ C^i*x := by
  have ha := s.pos
  have hb := s.lo
  have hn : n < L := by
    by_contra! h
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le h
    rw [he,pow_add,pow_add,mul_right_comm,mul_right_comm (A^L)] at low
    have u := Nat.pow_le_pow_left hb.le e
    have lt := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right high
      (show 0<A^e by positivity)) (Nat.mul_le_mul_left _ u)
    exact (not_lt_of_ge low) lt
  have hle := hn.le
  clear hn
  induction hle using Nat.decreasingInduction with
  | self => exact False.elim ((not_lt_of_ge low) high)
  | of_succ j _ ih =>
    by_cases q : A^j*y ≤ C^j*x
    · exact ⟨j,s.depth,by omega,low,q⟩
    refine ih s.grow ?_ -- the next lower edge overlaps this upper edge
    · rw [pow_succ A,mul_right_comm]
      calc
        _ ≤ A*C^j*x := Nat.mul_le_mul_right _ s.next
        _ = C^j*x*A := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_ge q)

theorem divides (A C : ℕ) (p : n ≤ L) : clear A C n ∣ clear A C L := by
  induction L,p using Nat.le_induction with
  | base => exact dvd_refl _
  | succ i _ ih => rw [clear];exact dvd_mul_of_dvd_right ih _

/-- At one common denominator, *all* pairs in a finite grid above the
radial threshold are ordered. -/
theorem Reach.tail (s : Reach A B C n) (H : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ {r : ℕ → ℕ → Prop}, Track r → Band A B C (H*D) r →
      ∀ {x y : ℕ}, 0 < x → B^n*x ≤ y → y ≤ H → r (x*D) (y*D) := by
  have a := s.pos
  have c := s.span
  obtain ⟨L,_,e⟩ := stretch s.lo a H
  refine ⟨clear A C L,clear_pos a (by omega) _,?_⟩
  intro r h b x y p low high
  have q : A^L*y < B^L*x := by
    rw [mul_comm (A^L)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ high) (e.trans_le (Nat.le_mul_of_pos_right _ p))
  obtain ⟨i,hi,le,u,v⟩ := s.cross (low.trans (Nat.le_mul_of_pos_left _ (by positivity))) q
  exact b.chain h a s.lo c hi p (lt_of_lt_of_le (Nat.mul_pos (pow_pos (a.trans s.lo) _) p) low)
    (clear_pos a (by omega) _) (divides _ _ le) (Nat.mul_le_mul_right _ high) u v

end Erdos195.Boom
