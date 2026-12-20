import Erdos195.WakeReach

/-!
# Many ancestors must branch to sustain a positive fraction of losses

Count only the first `m` splits. After `s` branches along a path we
stop charging that loss. At a unary vertex there is just one residual
allowance; at a binary vertex the exponent in both allowances drops.
-/

namespace Erdos195.Wake
open Tide Chord

variable {w : Board} {a s m r u T : ℕ}

private theorem branch (hw : Tide.Safe w)
    (hs : m+r+2 ≤ 2^(m+u+1))
    (fit : Fit w (2*a) (2*2^(m+r)))
    (h₀ : 0 < loss (child w.p 0) T a (2^(m+r)))
    (h₁ : 0 < loss (child w.p 1) T a (2^(m+r))) :
    1/16 < meter w (m+u+1+3) := by
  obtain ⟨x,hx,hx',he,hl⟩ := loss_witness (w := w) (by decide) (by decide) h₀
  obtain ⟨y,hy,hy',ho,hr⟩ := loss_witness (w := w) (by decide) (by decide) h₁
  refine payment hw hs (a := 2*a) (T := T) (by rw [pow_succ']; exact fit) ?_
  rw [pow_succ']
  refine ⟨x,y,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [Nat.cast_mul,Nat.cast_ofNat]; exact hl
  · rw [Nat.cast_mul,Nat.cast_ofNat]; exact hr

private theorem combine (L R A B X M : ℝ) (r s : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ X) (hm : 0 ≤ M)
    (hl : L ≤ X) (hr : R ≤ X)
    (pay : 0 < L → 0 < R → 1/16 < M)
    (l : ∀ t : ℕ, (t:ℝ)*L ≤ 16*X*A + t*2^(r+t))
    (h : ∀ t : ℕ, (t:ℝ)*R ≤ 16*X*B + t*2^(r+t)) :
    (s:ℝ)*(L+R) ≤ 16*(2*X)*(M+(A+B)/2) + s*2^(r+s) := by
  have xa := mul_nonneg hx ha
  have xb := mul_nonneg hx hb
  have xm := mul_nonneg hx hm
  rcases le_or_gt L 0 with h₀|h₀
  · linarith only [xa,xm,h s,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) s) h₀]
  rcases le_or_gt R 0 with h₁|h₁
  · linarith only [xb,xm,l s,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) s) h₁]
  cases s with
  | zero => norm_num; positivity
  | succ s =>
    rw [← Nat.add_assoc,pow_succ,Nat.cast_succ]
    have px := mul_le_mul_of_nonneg_left (pay h₀ h₁).le hx
    linarith only [px,l s,h s,hl,hr,show (0:ℝ) ≤ 2^(r+s) by positivity]

private theorem room (h : r+1 ≤ 2^u) (m : ℕ) :
    m+r+1 ≤ 2^(m+u) := by
  induction m with
  | zero => simpa
  | succ m ih => rw [Nat.succ_add m u,pow_succ']; omega

theorem row (hw : Tide.Safe w) (T q m r u : ℕ)
    (hr : r+1 ≤ 2^u) (fit : Fit w (q*2^(m+r)) (2^(m+r))) (s : ℕ) :
    (s:ℝ)*loss w.p T (q*2^(m+r)) (2^(m+r))
      ≤ 16*2^(m+r)*toll w (m+u+3) + s*2^(r+s) := by
  induction m generalizing w s with
  | zero =>
    simp only [zero_add]
    refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (charge w (u+3)).1) ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := (loss_le w.p T (q*2^r) (2^r)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right r s))
    exact_mod_cast h
  | succ m ih =>
    rw [Nat.succ_add,pow_succ',show q*(2*2^(m+r))=2*(q*2^(m+r)) by ring] at fit
    rw [Nat.succ_add m r,pow_succ' (2:ℕ),show q*(2*2^(m+r))=2*(q*2^(m+r)) by ring,
      loss_split,Nat.cast_add,pow_succ' (2:ℝ),show m+1+u+3=m+u+3+1 by omega,balance]
    refine combine _ _ _ _ _ _ r s (charge (w.down 0) (m+u+3)).1
      (charge (w.down 1) (m+u+3)).1 (by positivity) (nonneg w (m+u+3+1)) ?_ ?_ ?_ ?_ ?_
    · exact_mod_cast loss_le _ _ _ _
    · exact_mod_cast loss_le _ _ _ _
    · intro h₀ h₁
      rw [show m+u+3+1=m+u+1+3 by omega]
      exact branch hw (by have := room hr (m+1); rw [Nat.succ_add m u] at this; omega)
        fit (T := T) (by exact_mod_cast h₀) (by exact_mod_cast h₁)
    · intro t
      have hh := ih (w := w.down 0) (dyadicRule.down w hw 0 (by decide) (by decide))
        (fit.down (by decide) (by decide)) t
      change (_:ℝ)*loss (child w.p 0) T _ _ ≤ _ at hh
      exact hh
    · intro t
      have hh := ih (w := w.down 1) (dyadicRule.down w hw 1 (by decide) (by decide))
        (fit.down (by decide) (by decide)) t
      change (_:ℝ)*loss (child w.p 1) T _ _ ≤ _ at hh
      exact hh

end Erdos195.Wake
