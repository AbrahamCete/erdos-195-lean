import Erdos195.SquallCount

/-! # Split only where a short outward witness can still be hit -/

namespace Erdos195.Squall
open Erdos195.Span Finset

def loss (p : Ranking) (L T x : ℕ) :=
  if p x < T ∧ T ≤ p (↑(x+L)) then 1 else 0

def seen (E : Finset ℕ) (d a : ℕ) := E.filter fun x => x%d = a%d

/-- At every subdivision, each positive response has its own residue
represented in the same fixed set of erased sites. -/
def Listens (p : Ranking) (a R L D : ℕ) (E : Finset ℕ) :=
  ∀ c d, a ≤ c → c < a+R → 0 < d → D ∣ d → Echo p c d R L → (seen E d c).Nonempty

variable {p : Ranking} {X D d a b t R L k n r c j : ℕ} {E : Finset ℕ}

theorem lane.halves (f : ℕ → ℕ) (a d m : ℕ) :
    lane f a d (m*2) = lane f a (d*2) m + lane f (a+d) (d*2) m := by
  have he := count.split (fun i => f (a+d*i)) 0 2 m
  rw [mul_comm 2] at he
  simp only [count,lane,zero_add,sum_range_succ,range_zero,sum_empty] at he
  simp only [mul_add,mul_one] at he
  unfold lane
  simpa only [zero_add,one_mul,mul_assoc,add_assoc] using he

theorem seen.split (E : Finset ℕ) (a : ℕ) (hd : 0 < d) :
    #(seen E (d*2) a) + #(seen E (d*2) (a+d)) ≤ #(seen E d a) := by
  have hh : Disjoint (seen E (d*2) a) (seen E (d*2) (a+d)) := by
    refine disjoint_left.mpr ?_
    intro x h₁ h₂
    have he : a ≡ a+d [MOD d*2] :=
      (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    have hh := (Nat.modEq_iff_dvd' (Nat.le_add_right ..)).mp he
    rw [Nat.add_sub_cancel_left] at hh
    have := Nat.le_of_dvd hd hh
    omega
  rw [←card_union_of_disjoint hh]
  apply card_le_card
  have dv := dvd_mul_right d 2
  intro x hx
  rcases mem_union.mp hx with g|g
  · obtain ⟨h,h'⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨h,Nat.ModEq.of_dvd dv h'⟩
  obtain ⟨h,h'⟩ := mem_filter.mp g
  have h₀ : x%d = (a+d)%d := Nat.ModEq.of_dvd dv h'
  rw [Nat.add_mod_right] at h₀
  exact mem_filter.mpr ⟨h,h₀⟩

private theorem quiet_lane (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 2*X ≤ c) (room : 1048576*R ≤ X) (hd : 0 < d)
    (he : R=d*2^j) (hl : L=n*R) (hn : n ≤ u^k)
    (h : ¬Echo p c d R L) (T : ℕ) :
    lane (loss p L T) c d (2^j) ≤ 65*w^k := by
  subst L R
  have hw : Dy ((2^j:ℕ):ℤ) := ⟨j,by push_cast;rfl⟩
  have hu := board_lost (quiet hp h4 hw hd lo room h) hn T
  simpa only [lane,loss,sum_boole,Nat.cast_id] using hu

/-- A deleted point costs at most one extra lane test at each level.
No assumption is made about where the points lie or at which times
they were visited. -/
theorem bark (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 2*X ≤ a) (room : 1048576*R ≤ X)
    (hl : L=n*R) (hn : n ≤ u^k) (v : Listens p a R L D E) (T : ℕ)
    (hd : 0 < d) (he : R=d*2^j) (hr : r < d) (hd' : D ∣ d) :
    lane (loss p L T) (a+r) d (2^j) ≤ 65*w^k*(1+j*#(seen E d (a+r))) := by
  induction j generalizing d r with
  | zero =>
    have hv (i : ℕ) : loss p L T i ≤ 1 := by unfold loss;split <;> omega
    simp only [pow_zero,lane,sum_range_one,mul_zero,add_zero,zero_mul,mul_one]
    exact (hv _).trans (show 1 ≤ 65*w^k from Nat.mul_pos
      (by decide : 0 < 65) (pow_pos (by decide : 0 < w) k))
  | succ j ih =>
    by_cases h : Echo p (a+r) d R L
    · have h' : R=(d*2)*2^j := by rw [he,pow_succ];ring
      have hh := Nat.le_mul_of_pos_right d (by positivity : 0 < 2^(j+1))
      have ht := card_pos.mpr (v _ d (by omega) (by omega) hd hd' h)
      have e₁ := ih (d := d*2) (r := r) (by omega) h' (by omega) (dvd_mul_of_dvd_left hd' _)
      have e₂ := ih (d := d*2) (r := r+d) (by omega) h' (by omega) (dvd_mul_of_dvd_left hd' _)
      rw [pow_succ,lane.halves,add_assoc a r d]
      refine (Nat.add_le_add e₁ e₂).trans ?_
      rw [←mul_add]
      apply Nat.mul_le_mul_left
      have hu := Nat.mul_le_mul_left j (seen.split E (a+r) hd)
      rw [mul_add,add_assoc a r d] at hu
      rw [Nat.succ_mul]
      omega
    refine (quiet_lane hp h4 (by omega) room hd he hl hn h T).trans ?_
    exact Nat.le_mul_of_pos_right _ (by omega)

theorem seen.sum (d : ℕ) (E : Finset ℕ) (a : ℕ) :
    ∑ r ∈ range d, #(seen E d (a+r)) ≤ E.card := by
  let f (r x : ℕ) := x%d=(a+r)%d
  have one (x : ℕ) : #{r ∈ range d | f r x} ≤ 1 := by
    refine card_le_one.mpr ?_
    intro r hr s hs
    obtain ⟨hr,e⟩ := mem_filter.mp hr
    obtain ⟨hs,v⟩ := mem_filter.mp hs
    have hh := Nat.ModEq.add_left_cancel' a (show a+r ≡ a+s [MOD d] from e.symm.trans v)
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr),Nat.mod_eq_of_lt (mem_range.mp hs)] at hh
  calc
    _ = ∑ r ∈ range d, ∑ x ∈ E, if f r x then (1:ℕ) else 0 := by
      exact sum_congr rfl fun _ _ => by rw [sum_boole,Nat.cast_id];rfl
    _ = ∑ x ∈ E, ∑ r ∈ range d, if f r x then (1:ℕ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ E, 1 := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_boole,Nat.cast_id];exact one x
    _ = _ := by simp

theorem losses (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 2*X ≤ a) (room : 1048576*R ≤ X) (hd : 0 < D) (he : R=D*2^j)
    (hl : L=n*R) (hn : n ≤ u^k) (v : Listens p a R L D E) (T : ℕ) :
    count (loss p L T) a R ≤ 65*w^k*(D+j*E.card) := by
  have hh (r) (hr : r ∈ range D) := bark hp h4 lo room hl hn v T hd he (mem_range.mp hr) dvd_rfl
  conv => lhs;rw [he,count.split]
  apply (sum_le_sum hh).trans
  rw [←Finset.mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,
    mul_one,←Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (seen.sum D E a)) _)

end Erdos195.Squall
