import Erdos195.BillowAlarm

/-!
# Except for at most 3H sites, a shift loss rings an alarm

Use bins of length m h, subdivided into the h sublattices. Each
sublattice contains at most one silent loss in that bin.
-/

namespace Erdos195.Billow

open Outward Finset

variable {p : Ranking} {x y a L H h m j T : ℕ}

def bin (a m h x : ℕ) := ((x-a)/(m*h), x%h)

theorem subrow (hm : 0 < m) (hh : 0 < h) (ax : a ≤ x) (xy : x < y)
    (e : bin a m h x = bin a m h y) : ∃ i : ℕ, 0 < i ∧ i < m ∧ y = x+i*h := by
  obtain ⟨eq,er⟩ := Prod.mk.inj e
  have b := Nat.div_mul_le_self (x-a) (m*h)
  have c := Nat.lt_div_mul_add (a := y-a) (Nat.mul_pos hm hh)
  rw [← eq] at c
  let i := y/h-x/h
  have d : y = x+i*h := by
    have r := Nat.mod_add_div x h
    have s := Nat.mod_add_div y h
    have q := Nat.div_le_div_right (c := h) xy.le
    rw [er] at r
    rw [Nat.mul_comm i, show i = y/h-x/h from rfl, Nat.mul_sub]
    omega
  refine ⟨i,?_,Nat.lt_of_mul_lt_mul_right (a := h) (by omega),d⟩
  by_contra! no
  rw [show i = 0 by omega, zero_mul] at d
  omega

theorem silent (hp : Function.Injective p) (against : Against p)
    (hh : 0 < h) (ha : 262144*m*h ≤ a) (hm : m = 2^j)
    (lx : x ∈ loss p T a L (m*h)) (ly : y ∈ loss p T a L (m*h))
    (nx : ¬ Sounds p x h m) (e : bin a m h x = bin a m h y) : y ≤ x := by
  by_contra! xy
  obtain ⟨⟨ax,_⟩,b,c⟩ := mem_loss.mp lx
  obtain ⟨_,d,f⟩ := mem_loss.mp ly
  obtain ⟨i,hi,hi',rfl⟩ := subrow (by rw [hm]; positivity) hh ax xy e
  exact nx (sounds hp against hh (ha.trans ax) hm hi hi' b c d f)

open scoped Classical in
noncomputable def alarms (p : Ranking) (T a L m h : ℕ) :=
  (loss p T a L (m*h)).filter fun x => Sounds p x h m

open scoped Classical in
theorem bins (hp : Function.Injective p) (against : Against p)
    (hh : 0 < h) (hh' : h ≤ 2*H) (ha : 262144*m*h ≤ a)
    (hm : m = 2^j) (e : m*H = L) :
    (loss p T a L (m*h)).card ≤ (alarms p T a L m h).card + 3*H := by
  unfold alarms
  let f := fun x => Sounds p x h m
  rw [← card_filter_add_card_filter_not (s := loss p T a L (m*h)) f]
  apply Nat.add_le_add_left
  apply le_trans (b := ((range (L/(m*h)+1)) ×ˢ range h).card)
  · refine card_le_card_of_injOn (bin a m h) ?_ ?_
    · intro x mx
      obtain ⟨⟨_,xe⟩,_⟩ := mem_loss.mp (mem_filter.mp mx).1
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (show x-a ≤ L by omega))),mem_range.mpr (Nat.mod_lt x hh)⟩
    · intro x mx y my he
      obtain ⟨lx,nx⟩ := mem_filter.mp mx
      obtain ⟨ly,ny⟩ := mem_filter.mp my
      exact le_antisymm (silent hp against hh ha hm ly lx ny he.symm)
        (silent hp against hh ha hm lx ly nx he)
  · rw [card_product,card_range,card_range,Nat.add_mul,one_mul]
    have w : L/(m*h)*h ≤ H := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < m by rw [hm]; positivity)
      rw [e, show m*(L/(m*h)*h) = L/(m*h)*(m*h) by ring]
      exact Nat.div_mul_le_self _ _
    omega

end Erdos195.Billow
