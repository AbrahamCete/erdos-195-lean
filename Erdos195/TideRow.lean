import Erdos195.TideBoard

/-!
# When the price of splitting pays for each extra loss

Look from one row of length `2^m` to the next one. Its start is a
multiple of the length. A loss is an old position whose translate is
new. The two parities are independent rows after projecting.
-/

namespace Erdos195.Tide

open Finset Outward

def Lost (p : Ranking) (T : ℕ) (s x : ℤ) := p x < T ∧ T ≤ p (x+s)

def entry (p : Ranking) (T : ℕ) (s x : ℤ) :=
  if p x < T ∧ T ≤ p (x+s) then 1 else 0

def loss (p : Ranking) (T a S : ℕ) :=
  ∑ i ∈ range S, entry p T S (↑(a+i))

theorem flow (p : Ranking) (T a S : ℕ) :
    mass p T a S ≤ mass p T (a+S) S + loss p T a S := by
  unfold mass loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [show (↑(a+S+i):ℤ)=↑(a+i)+(S:ℤ) by omega]
  unfold entry
  split_ifs <;> omega

private theorem parity (f : ℕ → ℕ) (S : ℕ) :
    ∑ i ∈ range (2*S), f i =
    (∑ i ∈ range S, f (2*i)) + ∑ i ∈ range S, f (2*i+1) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ _ (2*S),ih,
        sum_range_succ,sum_range_succ _ S]
    omega

theorem loss_split (p : Ranking) (T a S : ℕ) :
    loss p T (2*a) (2*S) =
    loss (child p 0) T a S + loss (child p 1) T a S := by
  unfold loss
  rw [parity]
  congr 1
  · apply sum_congr rfl
    intro i _
    simp only [entry,child]
    rw [show (↑(2*a+2*i):ℤ) = 2*↑(a+i)+0 by omega,
      show 2*(↑(a+i):ℤ)+0+↑(2*S) = 2*(↑(a+i)+(S:ℤ))+0 by omega]
    congr 1
  · apply sum_congr rfl
    intro i _
    simp only [entry,child]
    rw [show (↑(2*a+(2*i+1)):ℤ) = 2*↑(a+i)+1 by omega,
      show 2*(↑(a+i):ℤ)+1+↑(2*S) = 2*(↑(a+i)+(S:ℤ))+1 by omega]
    congr 1

/-- The extra 262144 positions per unit of width allow two full
comparison margins, even for the outermost two points of the pair. -/
def Fit (w : Board) (a S : ℕ) :=
  w.lo ≤ (a:ℤ)-262144*S ∧ (a:ℤ)+262146*S-1 ≤ w.hi

def Both (w : Board) (a S T : ℕ) :=
  ∃ x y : ℤ, a ≤ x ∧ x < (a:ℤ)+S ∧ a ≤ y ∧ y < (a:ℤ)+S ∧
    (y-x)%2 = 1 ∧ Lost w.p T S x ∧ Lost w.p T S y

structure Rule (ok : Board → Prop) (fee : Board → ℕ → ℕ) : Prop where
  down : ∀ w, ok w → ∀ r, 0 ≤ r → r < 2 → ok (w.down r)
  sum : ∀ w m, fee (w.down 0) m + fee (w.down 1) m ≤ fee w (m+1)
  pay : ∀ w m n a T, m+2 ≤ 2^(n+1) → ok w → Fit w a (2^(m+1)) → Both w a (2^(m+1)) T →
    fee (w.down 0) n + fee (w.down 1) n < fee w (n+1)

variable {w : Board} {a S T : ℕ}

theorem Fit.down (h : Fit w (2*a) (2*S)) {r : ℤ} (hr : 0 ≤ r) (hr' : r < 2) :
    Fit (w.down r) a S := by
  simp only [Fit,Board.down] at *
  omega

theorem loss_witness {r : ℤ} (hr : 0 ≤ r) (hr' : r < 2)
    (h : 0 < loss (child w.p r) T a S) :
    ∃ x : ℤ, 2*a ≤ x ∧ x < (2:ℤ)*a+2*S ∧ x%2 = r ∧ Lost w.p T (2*S) x := by
  by_contra! hbad
  have he : loss (child w.p r) T a S = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    have hb := hbad (2*↑(a+i)+r) (by omega) (by omega) (by omega)
    have hn : ¬(child w.p r (↑(a+i)) < T ∧ T ≤ child w.p r (↑(a+i)+S)) := by
      simpa only [child,Lost,show 2*((↑(a+i):ℤ)+S)+r = 2*↑(a+i)+r+2*S by ring] using hb
    simp only [entry,hn,ite_false]
  omega

variable {ok : Board → Prop} {fee : Board → ℕ → ℕ}

theorem loss_le (p : Ranking) (T a S : ℕ) : loss p T a S ≤ S := by
  calc
    _ ≤ ∑ _ ∈ range S, 1 := by
      apply sum_le_sum
      intro i _
      unfold entry; split <;> omega
    _ = _ := by simp

private theorem scale {r u : ℕ} (h : r+1 ≤ 2^u) (m : ℕ) :
    m+r+1 ≤ 2^(m+u) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Nat.succ_add m u,pow_succ']; omega

/-- The accounting is deterministic. A branch with losses in both
children consumes at least one unit of the fee at this node. -/
theorem Rule.row (D : Rule ok fee) (hw : ok w) (T q m r u : ℕ)
    (hr : r+1 ≤ 2^u)
    (fit : Fit w (q*2^(m+r)) (2^(m+r))) :
    loss w.p T (q*2^(m+r)) (2^(m+r)) ≤ (1 + fee w (m+u)) * 2^r := by
  induction m generalizing w with
  | zero =>
    simp only [zero_add]
    exact (loss_le w.p T _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  | succ m ih =>
    rw [Nat.succ_add,pow_succ',show q*(2*2^(m+r))=2*(q*2^(m+r)) by ring] at fit ⊢
    rw [loss_split]
    have a₀ := ih (D.down w hw 0 (by decide) (by decide))
      (fit.down (by decide) (by decide))
    have a₁ := ih (D.down w hw 1 (by decide) (by decide))
      (fit.down (by decide) (by decide))
    change loss (child w.p 0) _ _ _ ≤ _ at a₀
    change loss (child w.p 1) _ _ _ ≤ _ at a₁
    rw [show m+1+u=m+u+1 by omega]
    have hp := Nat.mul_le_mul_right (2^r) (D.sum w (m+u))
    simp only [add_mul,one_mul] at a₀ a₁ hp ⊢
    by_cases h₀ : 0 < loss (child w.p 0) T (q*2^(m+r)) (2^(m+r))
    · by_cases h₁ : 0 < loss (child w.p 1) T (q*2^(m+r)) (2^(m+r))
      · obtain ⟨x,hx,hx',he,hl⟩ := loss_witness (w := w) (by decide) (by decide) h₀
        obtain ⟨y,hy,hy',ho,hr₁⟩ := loss_witness (w := w) (by decide) (by decide) h₁
        have hpay := D.pay w (m+r) (m+u) (2*(q*2^(m+r))) T
          (by have := scale hr (m+1); rw [Nat.succ_add m u] at this; omega)
          hw (by rw [pow_succ']; exact fit) (by
          rw [pow_succ']
          refine ⟨x,y,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
          · rw [Nat.cast_mul,Nat.cast_ofNat]; exact hl
          · rw [Nat.cast_mul,Nat.cast_ofNat]; exact hr₁)
        have hm := Nat.mul_le_mul_right (2^r) hpay
        simp only [Nat.succ_eq_add_one,add_mul,one_mul] at hm
        omega
      · omega
    · omega

end Erdos195.Tide
