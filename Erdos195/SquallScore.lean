import Erdos195.SquallLane

/-! # Charging the lost sites, not just the net change -/

namespace Erdos195.Squall
open Erdos195.Span Finset

def Period (M : ℕ → Prop) (d : ℕ) :=
  ∀ ⦃x y : ℕ⦄, x%d=y%d → (M x ↔ M y)

/-- One for an already stopped site, or for an old site on a live line. -/
noncomputable def tick (p : Ranking) (M : ℕ → Prop) (T x : ℕ) : ℕ := by
  classical
  exact if M x ∨ p x < T then 1 else 0

def lane (f : ℕ → ℕ) (a d m : ℕ) := ∑ i ∈ range m, f (a+d*i)

def count (f : ℕ → ℕ) (a m : ℕ) := ∑ i ∈ range m, f (a+i)

variable {p : Ranking} {X d B a c n T i : ℕ} {M : ℕ → Prop} {f : ℕ → ℕ}

theorem tick_one (h : M a ∨ p a < T) : tick p M T a = 1 := by
  unfold tick;exact ite_eq_left h

theorem tick_zero (h : ¬M a) (he : T ≤ p a) : tick p M T a = 0 := by
  unfold tick;exact ite_eq_right (not_or.mpr ⟨h,not_lt.mpr he⟩)

theorem tick_le : tick p M T a ≤ 1 := by unfold tick;split <;> omega

theorem tick_mono {N : ℕ → Prop} (h : ∀ i, M i → N i) :
    tick p M T a ≤ tick p N T a := by
  by_cases hh : M a ∨ p a < T
  · rw [tick_one (hh.imp_left (h _))];exact tick_le
  · push Not at hh;rw [tick_zero hh.1 hh.2];omega

theorem Period.at (e : Period M d) (a i : ℕ) : M (a+d*i) ↔ M a :=
  e (Nat.add_mul_mod_self_left ..)

theorem Deal.size (q : Deal X d B) : 0 < q.m := by have := q.width.pos;omega

theorem Deal.small (q : Deal X d B) : B*(d*q.m) ≤ X :=
  (show B*(d*q.m) ≤ 1048576*(d*q.m)*B by
    rw [mul_comm B, mul_assoc 1048576]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 1048576)).trans q.room

theorem Deal.short (q : Deal X d B) : d*q.m ≤ X :=
  (Nat.le_mul_of_pos_left _ q.pos).trans q.small

theorem board_lost {m k : ℕ} (b : Board (signed p a d) m n)
    (hc : n ≤ u^k) (T : ℕ) :
    #{i ∈ range m | p (↑(a+d*i)) < T ∧ T ≤ p (↑(a+d*i+n*(d*m)))} ≤
      65*w^k := by
  let s := signed p a d
  let t := 1-(T:ℤ)
  have hu := Tack.transport b k 0 n t le_rfl (by omega) le_rfl
    (by rw [sub_zero];change (n:ℤ) ≤ (u:ℤ)^k;exact_mod_cast hc)
  have hl : #{i ∈ range m | p (↑(a+d*i)) < T ∧ T ≤ p (↑(a+d*i+n*(d*m)))} ≤
      #(early s m n t \ early s m 0 t) := by
    apply card_le_card_of_injOn (fun i : ℕ => (i:ℤ))
    · intro i hi
      obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
      have hh := mem_range.mp hi
      have e : (i:ℤ) ∈ row m := mem_row.mpr ⟨by omega,by omega⟩
      have hr : (↑(a+d*i+n*(d*m)):ℤ) = a+d*((n:ℤ)*m+i) := by push_cast;ring
      rw [hr] at h₂
      rw [Nat.cast_add,Nat.cast_mul] at h₁
      change (i:ℤ) ∈ early s m n t \ early s m 0 t
      rw [mem_sdiff,mem_early,mem_new e]
      refine ⟨⟨e,?_⟩,?_⟩ <;> simp only [s,signed,t,zero_mul,zero_add] <;> omega
    · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
  refine hl.trans ?_
  unfold gain wt at hu
  change (↑(#(early s m n t \ early s m 0 t)):ℤ) ≤ 65*(↑w:ℤ)^k at hu
  exact_mod_cast hu

theorem Deal.row (q : Deal X d B) (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 2*X ≤ a) (hi : a+(n+1)*(d*q.m) ≤ 9*X)
    (e : Period M d) (h : Hit p X d B a → M a) (T : ℕ) :
    lane (tick p M T) a d q.m ≤
      lane (tick p M T) (a+n*(d*q.m)) d q.m + 65*w^q.k := by
  by_cases hh : M a
  · exact le_add_right (sum_le_sum fun i _ =>
      ((tick_le (a := a+d*i)).trans (tick_one (p := p) (T := T)
        (.inl (show M (a+n*(d*q.m)+d*i) by
          rw [e.at,show a+n*(d*q.m)=a+d*(n*q.m) by ring,e.at]
          exact hh))).ge))
  have hc : n ≤ u^q.k := by
    apply le_of_mul_le_mul_left _ (Nat.mul_pos q.mesh q.size)
    rw [add_mul] at hi
    have := q.gap
    rw [one_mul,mul_comm n] at hi
    omega
  have hu := board_lost (q.board hp h4 lo hi (fun g => hh (h g))) hc T
  let f (i : ℕ) := p (↑(a+d*i)) < T ∧ T ≤ p (↑(a+d*i+n*(d*q.m)))
  have ht (i : ℕ) : tick p M T (a+d*i) ≤ tick p M T (a+n*(d*q.m)+d*i) +
      (if f i then 1 else 0) := by
    rw [add_right_comm a (n*(d*q.m))]
    by_cases ha : p (↑(a+d*i)) < T
    · by_cases hb : T ≤ p (↑(a+d*i+n*(d*q.m)))
      · rw [ite_eq_left (show f i from ⟨ha,hb⟩)]
        exact tick_le.trans (Nat.le_add_left _ _)
      · rw [tick_one (.inr (not_le.mp hb))]
        exact tick_le.trans (Nat.le_add_right _ _)
    · rw [tick_zero (mt (e.at _ _).mp hh) (not_lt.mp ha)];omega
  unfold lane
  refine (sum_le_sum (s := range q.m) (fun i _ => ht i)).trans ?_
  rw [sum_add_distrib,sum_boole,Nat.cast_id]
  exact Nat.add_le_add_left hu _

end Erdos195.Squall
