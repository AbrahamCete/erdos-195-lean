import Erdos195.WakeRow

/-! # The uniform one-step price of losing rank mass -/

namespace Erdos195.Wake
open Tide Outward

variable {w : Board} {p : Ranking} {X k s r u T : ℕ}

noncomputable def cost (w : Board) (s u : ℕ) :=
  1/(2:ℝ)^s + 32*scale w (s+s+u+3)/s

theorem cost_nonneg (w : Board) (s u : ℕ) : 0 ≤ cost w s u := by
  have hn := (nonneg w (s+s+u+3)).trans (bound w (s+s+u+3))
  unfold cost; positivity

theorem fraction (hw : Tide.Safe w) (T q : ℕ) (hs : 0 < s) (hr : r+1 ≤ 2^u)
    (fit : Fit w (q*2^(s+s+r)) (2^(s+s+r))) :
    (loss w.p T (q*2^(s+s+r)) (2^(s+s+r)) : ℝ) ≤ 2^(s+s+r)*cost w s u := by
  have h := row hw T q (s+s) r u hr fit s
  have hx := mul_le_mul_of_nonneg_left (charge w (s+s+u+3)).2
    (show (0:ℝ) ≤ 16*2^(s+s+r) by positivity)
  have he : (2:ℝ)^(s+s+r)/2^s = 2^(r+s) := by
    rw [show s+s+r=r+s+s by omega,pow_add _ (r+s),mul_div_cancel_right₀ _ (by positivity)]
  have hs' : (0:ℝ) < s := by positivity
  apply le_of_mul_le_mul_left _ hs'
  rw [cost,mul_add ((2:ℝ)^(s+s+r))]
  rw [mul_one_div,he,← mul_div_assoc,mul_add,mul_div_cancel₀ _ hs'.ne']
  linarith

private theorem rate {a b d x v : ℝ} (hx : 0 < x)
    (h : 2*a ≤ b+824633720832*d) (hd : d ≤ (x/262144)*v) :
    a/(2*x) ≤ b/(4*x) + 786432*v := by
  field_simp
  linarith

theorem local_drop (hw : Tide.Safe (octave p X))
    (hs : 0 < s) (hr : r+1 ≤ 2^u) (hx : X = 262144*2^(s+s+r)) (T : ℕ) :
    density p T X ≤ density p T (2*X) + 786432*cost (octave p X) s u := by
  let V := cost (octave p X) s u
  let C := ⌊(2:ℝ)^(s+s+r)*V⌋₊
  have rd : RowBound p T X (2^(s+s+r)) C := by
    rintro a ⟨q,hq⟩ hl hu
    rw [mul_comm] at hq
    subst a
    refine (flow p T _ _).trans (Nat.add_le_add_left (Nat.le_floor ?_) _)
    exact fraction hw T q hs hr (by simp only [Fit,Tide.octave]; omega)
  have h := rd.octave hx
  have hp : 0 < X := by rw [hx]; positivity
  unfold density
  rw [show 2*(2*X) = 4*X by omega,Nat.cast_mul,Nat.cast_ofNat,
    show (2:ℝ)*(2*(X:ℝ)) = 4*X by ring]
  apply rate (d := C) (by positivity) (by exact_mod_cast h)
  rw [show (X:ℝ)/262144 = 2^(s+s+r) by rw [hx]; push_cast; ring]
  exact Nat.floor_le (mul_nonneg (by positivity) (cost_nonneg _ _ _))

theorem step (hp : Function.Injective p) (h : RayFree p)
    (hs : 0 < s) (hk : s+s+18 ≤ k) (hu : k < 2^u) (T : ℕ) :
    density p T (2^k) ≤ density p T (2^(k+1)) + 786432*cost (octave p (2^k)) s u := by
  rw [pow_succ' _ k]
  refine local_drop (r := k-(s+s+18)) ⟨hp,h.sealed k⟩ hs (by omega) ?_ T
  have h₀ : (262144:ℕ) = 2^18 := by decide
  rw [h₀,← pow_add]; congr 1; omega

end Erdos195.Wake
