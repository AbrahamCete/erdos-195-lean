import Erdos195.SurfInvoice

/-! # A local rule for a cheap cell, at any sufficiently large scale -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Swell Flare Finset

noncomputable def hit (Z : Stop) (n : ℕ) := Z.share (3*n)
noncomputable def bill (C : ℝ) (h n : ℕ) := C*((n:ℝ)+h+1)^2

structure Plan (b h : ℕ) (C : ℝ) : Prop where
  positive : 1 ≤ C
  works : ∀ {p Z n}, Function.Injective p → FourFree p → b ≤ n+1 →
    Veil p Z 0 (3*(n+1)) h → bill C h (n+1) * hit Z (n+1+h) ≤ 1 →
    Gate (Earlier p) (8^n)

variable {Z : Stop} {Γ : ℕ → ℕ} {R n k i j h b : ℕ} {C E : ℝ}
    {p : Ranking} {x : ℤ}

theorem hit_mono (Z : Stop) : Monotone (hit Z) :=
  fun _ _ h => Z.mono (Nat.mul_le_mul_left 3 h)

theorem hit_nonneg (Z : Stop) (i : ℕ) : 0 ≤ hit Z i := Z.share_pos _
theorem hit_size (Z : Stop) (i : ℕ) : hit Z i ≤ Z.size := Z.share_size _

theorem Veil.log (v : Veil p Z 0 n h) : Filed p (ledger Z (n+h)) 0 n h := by
  classical
  intro a z i ha hz hb hi hd
  refine ⟨a%2^i,?_,Int.modEq_iff_dvd.mp (Int.emod_emod _ _)⟩
  rw [ledger,ite_eq_left hi]
  exact mem_filter.mpr ⟨mem_mod _ _,(Period.mod (Z.tile i) a).mpr (v _ _ _ ha hz hb hi hd)⟩

private theorem scale (hΓ : ∀ i, Γ i ≤ R*(i+1)) (hE : 1 < E)
    (hx : bill (36*R*E) h n * hit Z (n+h) ≤ 1) :
    Small Γ (ledger Z (3*n+h)) E := by
  intro s
  apply le_trans (mul_le_mul_of_nonneg_left (tab Z hΓ _ s) (by linarith : 0 ≤ E))
  apply le_trans _ hx
  have hn : (((3*n+h:ℕ):ℝ)+1) ≤ 3*((n:ℝ)+h+1) := by push_cast;linarith
  have hv : Z.share (3*n+h) ≤ hit Z (n+h) := Z.mono (by omega)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) (by positivity))
      hv (Z.share_pos _) (by positivity)) (by linarith : 0 ≤ E))
  unfold bill;exact le_of_eq (by ring)

theorem plan : ∃ b h C, Plan b h C := by
  obtain ⟨J,Y,R,hr,_,w⟩ := log_schedule (by decide : 0 < 1)
  obtain ⟨b,h,⟨v⟩⟩ := w.mint
  obtain ⟨b',E,u⟩ := office v
  refine ⟨b',h+80,36*R*E,?_,?_⟩
  · have hh : (2:ℝ) ≤ R := by exact_mod_cast hr
    nlinarith [u.price]
  intro p Z n hp h4 hn hZ hx
  have hΓ (i : ℕ) : dial R J 1 i ≤ R*(i+1) := by
    simpa using dial_bound (J := J) hr (by decide : 0 < 1) i
  have hh := u.works hp h4 (by omega) hZ.log (scale hΓ u.price hx)
  rw [pow_mul,pow_succ',show (2:ℤ)^3=8 by decide] at hh
  exact valve hh

end Erdos195.Surf
