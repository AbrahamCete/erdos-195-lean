import Erdos195.WinchEscape

/-!
# Quadratic paired demands with no double counting on either side
-/

namespace Erdos195.Winch
open Erdos195.RayMerge Finset

def tickets (N : ℕ) := (labels N) ×ˢ (range (24*N))

variable {A B : Ray} {T U N : ℕ}

theorem tickets_size (h : 21 ≤ N) : 24*N*N ≤ (tickets N).card := by
  rw [tickets,card_product,card_range,Nat.mul_comm (labels N).card]
  exact Nat.mul_le_mul_left _ (label_count h)

theorem ticket (p : ↥(tickets N)) :
    24*N < gauge N p.val.1 ∧ gauge N p.val.1 ≤ 48*N ∧
    (gauge N p.val.1).Coprime (Nat.factorial 26) ∧ p.val.2 < gauge N p.val.1 := by
  obtain ⟨e,f⟩ := mem_product.mp p.property
  obtain ⟨s,t⟩ := mem_filter.mp e
  have := mem_range.mp s
  have := mem_range.mp f
  refine ⟨?_,?_,t,?_⟩ <;> unfold gauge <;> omega

theorem distinct_tickets (p q : ↥(tickets N))
    (h : gauge N p.val.1 = gauge N q.val.1) (u : p.val.2 = q.val.2) : p = q := by
  apply Subtype.ext
  exact Prod.ext (by unfold gauge at h; omega) u

/-- In each direction the two endpoints of a direct arrow determine
the ticket uniquely. There is no bound on exterior old sites. -/
theorem mass (a : Function.Injective A) (b : Function.Injective B)
    (c : Clean A) (d : Clean B) (h : 21 ≤ N)
    (o : ∀ j < 100*N, B j ≤ T) (p : ∀ i < 100*N, A i ≤ U) :
    24*N*N ≤ (tickets N).card ∧
      ∃ V W : ↥(tickets N) → ℕ × ℕ, Function.Injective V ∧ Function.Injective W ∧
        ∀ s, Pair A B T U (gauge N s.val.1) s.val.2 (V s) (W s) ∧
          (U < A (V s).2 ∨ T < B (W s).2) := by
  have rows (s : ↥(tickets N)) :
      ∃ v w, Pair A B T U (gauge N s.val.1) s.val.2 v w ∧
        (U < A v.2 ∨ T < B w.2) := by
    obtain ⟨_,l,_,u⟩ := ticket s
    exact open_square a b c d (fun j k => o j (by omega)) (fun i k => p i (by omega)) u
  choose V W valid using rows
  refine ⟨tickets_size h,V,W,?_,?_,valid⟩
  · intro s t e
    have m := (valid s).1.left
    rw [e] at m
    obtain ⟨_,_,u,v⟩ := ticket s
    obtain ⟨_,_,w,x⟩ := ticket t
    obtain ⟨g,r⟩ := m.unique (valid t).1.left u w v x
    exact distinct_tickets _ _ g r
  intro s t e
  have m := (valid s).1.right
  rw [e] at m
  obtain ⟨_,_,u,v⟩ := ticket s
  obtain ⟨_,_,w,x⟩ := ticket t
  obtain ⟨g,r⟩ := m.unique (valid t).1.right u w (by omega) (by omega)
  exact distinct_tickets _ _ g (by omega)

end Erdos195.Winch
