import Erdos195.RillWell

/-! # The short relay supplies one panel on each dyadic subrow -/

namespace Erdos195.Rill
open Direction Flare

variable {p : Ranking} {O Z M a b f x y g m L : ℤ}

private theorem lower (hf : 0 < f) (hM : f ≤ 36*M) (hZ : 10^6 ≤ Z)
    (ha : O ≤ a) (hb : -128 ≤ b) : O-Z*M ≤ a+f*b := by
  have hh : 10^6*M ≤ Z*M := mul_le_mul_of_nonneg_right hZ (by omega)
  linarith [mul_le_mul_of_nonneg_left hb hf.le]

private theorem deck (h : Well p O Z M) (ha : O ≤ a)
    (hf : 0 < f) (hM : f*m ≤ 36*M) (hm : 1 ≤ m) (ho : Limited f 36)
    (hx : -128 ≤ x) (hy : y-x ≤ 2*m+128)
    (hg : 0 < g) (hu : 100*g ≤ Z) :
    Relay.Deck (Earlier (lane p a f)) x y (2*g) 1024 := by
  have hz := h.big
  have hM' := (le_mul_of_one_le_right hf.le hm).trans hM
  have serve (u : ℤ) (hl : x ≤ u) (k : ℕ) (hw : f*(2*g*4^k) ≤ Z*M) :
      Corridor (Relay.zoom (Earlier (lane p a f)) u (2*g*4^k)) 0 (4*1024) := by
    have hh : Limited (f*(2*g*4^k)) Z := by
      obtain ⟨z,i,hz,hz',eq⟩ := ho
      refine ⟨z*(2*g),i+2*k,by positivity,by linarith [mul_le_mul_of_nonneg_right hz' hg.le],?_⟩
      rw [eq,pow_add,pow_mul,show (2:ℤ)^2=4 by decide];ring
    have eq : Relay.zoom (Earlier (lane p a f)) u (2*g*4^k) =
        Earlier (lane p (a+f*u) (f*(2*g*4^k))) := by
      funext i j; simp only [Relay.zoom,Earlier,lane];ring_nf
    rw [eq]
    exact h.corridor (by positivity) hw hh (by
      rw [mul_zero,add_zero]; exact lower hf hM' hz ha (by omega)) (by decide) (by omega)
  constructor
  · intro u hl
    have hh : f*(2*g*4^0) ≤ Z*M := by
      have := mul_le_mul (show 2*g*36 ≤ Z by omega) (le_refl M) (by omega) (by omega)
      linarith [mul_le_mul_of_nonneg_right hM' hg.le]
    simpa only [pow_zero,mul_one] using serve u hl 0 hh
  intro u hl k hk
  apply serve u hl
  have hh : 10^6*M ≤ Z*M := mul_le_mul_of_nonneg_right hz (by omega)
  linarith [mul_le_mul_of_nonneg_left hk hf.le,mul_le_mul_of_nonneg_left hy hf.le]

theorem Well.service (h : Well p O Z M) (ha : O ≤ a)
    (hf : 0 < f) (hM : f*m ≤ 36*M) (hm : 1 ≤ m) (ho : Limited f 36)
    (hu : 100*L ≤ Z) :
    Edges (Earlier (lane p a f)) (-128) (2*m+128) L ∧ Run (lane p a f) (-128) 0 := by
  have hz := h.big
  have hM' := (le_mul_of_one_le_right hf.le hm).trans hM
  have he : f ≤ Z*M := by
    have := mul_le_mul_of_nonneg_right hz (by omega : 0 ≤ M);omega
  have hd : Limited f Z := by
    obtain ⟨z,k,hz,hz',eq⟩ := ho
    exact ⟨z,k,hz,by omega,eq⟩
  have band (b : ℤ) (hb : -128 ≤ b) (H : ℤ) (hh : 0 < H) (hw : H ≤ Z) :
      Corridor (Earlier (lane p a f)) b H :=
    h.corridor hf he hd (lower hf hM' hz ha hb) hh hw
  refine ⟨⟨?_,?_⟩,band _ le_rfl _ (by positivity) (by norm_num;omega),laneInj h.inj _ hf⟩
  · intro x y g hx hy ht hp hg he hu'
    exact Relay.arriving (band _ hx Z (by omega) le_rfl)
      (deck h ha hf hM hm ho hx ht hg (by omega)) (n := 10) (by decide) (by decide)
      hy hp hg he (by omega)
  intro x y g hx hy ht hp hg he hu'
  exact Relay.leaving (band _ hx Z (by omega) le_rfl)
    (deck h ha hf hM hm ho hx ht hg (by omega)) (n := 10) (by decide) (by decide)
    hy hp hg he (by omega)

theorem Well.panels {n J : ℕ} (h : Well p O Z M) (ha : O ≤ a)
    (hf : 0 < f) (hf' : f ≤ 36) (hm : 2^n ≤ M) (hc : 100*(2^J+18) ≤ Z) :
    Ladder (Panel J) (Earlier (lane p a f)) n := by
  intro i j he r hr hr'
  have hv : f*2^i*2^j ≤ 36*M := by
    rw [mul_assoc,←pow_add,he]
    exact mul_le_mul hf' hm (by positivity) (by decide)
  have heq : Sub (Earlier (lane p a f)) r (2^i) =
      Earlier (lane p (a+f*r) (f*2^i)) := by
    funext x y;simp only [Sub,Earlier,lane];ring_nf
  rw [heq]
  have hi : 0 < (2:ℤ)^J := by positivity
  obtain ⟨e,w⟩ := h.service (a := a+f*r) (ha.trans (le_add_of_nonneg_right (by positivity)))
    (by positivity) hv (one_le_pow₀ (by decide)) ⟨f,i,hf,hf',rfl⟩ hc
  exact e.panel w (laneFree h.free _ _) (by omega) (by omega)

end Erdos195.Rill
