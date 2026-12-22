import Erdos195.ChordBand

/-!
# A single reflection and a shorter inversion

An incorrect odd chord can be shortened by a comparison in one child.
If neither endpoint can move, one of the reflected endpoints can:
otherwise the two reflections and the original chord give an ordered four.
-/

namespace Erdos195.Chord

variable {p : Ranking} {L U D d x y z G Q H F : ℤ}

def Core (L U H x : ℤ) := Band (L+H) (U-H) x

theorem Core.relax (hx : Core L U H x) (h : F ≤ H) : Core L U F x :=
  hx.shrink (by omega) (by omega)

theorem Core.band (hx : Core L U H x) (h : 0 ≤ H) : Band L U x :=
  hx.shrink (by omega) (by omega)

theorem Core.move (hx : Core L U H x) (hd : 0 < d)
    (hz : |z| ≤ G) (h : F + d*G ≤ H) : Core L U F (x+d*z) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hh := mul_le_mul_of_nonneg_left hl hd.le
  rw [mul_neg] at hh
  have := mul_le_mul_of_nonneg_left hu hd.le
  rcases hx with ⟨_,_⟩
  exact ⟨by omega,by omega⟩

private theorem hop_pos {n : ℕ} (hq : 1 ≤ Q) (hz : 1 < z) (ho : z%2 = 1) (hu : 2*z ≤ (n+1)*Q+2) :
    ∃ m : ℤ, m%2 = 1 ∧ |m| ≤ Q ∧ |2*m| ≤ z+1 ∧ |z-2*m| ≤ z ∧
      2*|z-2*m| ≤ n*Q+2 := by
  rw [add_mul,one_mul] at hu
  have := mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ Q by omega)
  refine ⟨2*min ((z-1)/4) ((Q-1)/2)+1,?_,?_,?_,?_,?_⟩ <;>
    rw [min_def] <;> split <;> first | omega | (simp only [abs_eq_max_neg]; omega)

/-- An odd displacement fitting one fewer long hop. The one-child
sweep also uses this choice at the endpoint in its selected parity. -/
theorem hop {n : ℕ} (hq : 1 ≤ Q) (hz : 1 < |z|) (ho : z%2 = 1) (hu : 2*|z| ≤ (n+1)*Q+2) :
    ∃ m : ℤ, m%2 = 1 ∧ |m| ≤ Q ∧ |2*m| ≤ |z|+1 ∧ |z-2*m| ≤ |z| ∧
      2*|z-2*m| ≤ n*Q+2 := by
  obtain ⟨m,hm,hl,hr,ht,hb⟩ := hop_pos hq hz (by rw [abs_eq_max_neg]; omega) hu
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at *
    exact ⟨m,hm,hl,hr,ht,hb⟩
  rw [abs_of_nonpos h] at *
  refine ⟨-m,by omega,by simpa only [abs_neg] using hl,
    by simpa only [mul_neg,abs_neg] using hr,?_⟩
  rw [show z-2*(-m) = -(-z-2*m) by ring,abs_neg]
  exact ⟨ht,hb⟩

/-- After n rounds we control the odd chords allowed by the
maximum length G and by the available budget of n child hops. -/
def Sweep (p : Ranking) (L U d G Q : ℤ) (n : ℕ) :=
  ∀ x y z : ℤ, Core L U (3*d*G*n) x → Core L U (3*d*G*n) y →
    y = x+d*z → z%2 = 1 → |z| ≤ G → 2*|z| ≤ n*Q+2 → Fast p d x → p x < p y

private theorem direct (h : Flat p L U D)
    (hd : 0 < d) (pd : Dyadic d) (he : 2*d ≤ D) (hg : 1 ≤ G) (hq : 1 ≤ Q)
    (child : Across p L U (2*d) Q) {n : ℕ} (ih : Sweep p L U d G Q n)
    (hx : Core L U (3*d*G*n+2*d*G) x) (hy : Core L U (3*d*G*n+2*d*G) y)
    (hr : y = x+d*z) (ho : z%2 = 1) (hz : 1 < |z|) (ht : |z| ≤ G)
    (hb : 2*|z| ≤ (n+1)*Q+2) (hf : Fast p d x)
    (ha : Fast p (2*d) x ∨ ¬Fast p (2*d) y) : p x < p y := by
  obtain ⟨m,hm,hl,hu,hs,hb'⟩ := hop hq hz ho hb
  have h₀ : 0 ≤ 3*d*G*n := by positivity
  have ix := hx.band (by positivity)
  have iy := hy.band (by positivity)
  have tx := hx.relax (show 3*d*G*n ≤ 3*d*G*n+2*d*G by
    exact le_add_of_nonneg_right (by positivity))
  have ty := hy.relax (show 3*d*G*n ≤ 3*d*G*n+2*d*G by
    exact le_add_of_nonneg_right (by positivity))
  have hh : 3*d*G*n+d*(2*G) ≤ 3*d*G*n+2*d*G := by apply le_of_eq; ring
  rcases ha with ha|ha
  · have t := hx.move hd (show |2*m| ≤ 2*G by omega) hh
    have it := t.band h₀
    have eq : x+d*(2*m) = x+2*d*m := by ring
    have e₁ := child _ _ _ ix it eq hm hl ha
    have e₂ := (h.preserve hd pd (by omega) ix it eq).mpr hf
    exact e₁.trans (ih _ _ (z-2*m) t ty (by rw [hr]; ring) (by omega) (hs.trans ht) hb' e₂)
  · have t := hy.move hd (show |-(2*m)| ≤ 2*G by rw [abs_neg]; omega) hh
    have it := t.band h₀
    have eq : y+d*(-(2*m)) = y+2*d*(-m) := by ring
    have e₁ := (h.toggle (by omega : 0 < 2*d) pd.twice he iy it eq (by omega)).mpr ha
    have e₂ := child _ _ m it iy (by ring) hm hl e₁
    exact (ih _ _ (z-2*m) tx t (by rw [hr]; ring) (by omega) (hs.trans ht) hb' hf).trans e₂

theorem sweep (h : Flat p L U D) (hp : Function.Injective p) (h4 : Guard p L U D)
    (hd : 0 < d) (pd : Dyadic d) (he : 2*d ≤ D) (hg : 1 ≤ G) (hq : 1 ≤ Q)
    (child : Across p L U (2*d) Q) (n : ℕ) : Sweep p L U d G Q n := by
  induction n with
  | zero =>
    intro x y z hx hy hr ho _ hb hf
    rw [Nat.cast_zero,zero_mul] at hb
    exact h.unit hp hd pd (by omega) x y z (hx.band (by positivity))
      (hy.band (by positivity)) hr ho (by omega) hf
  | succ n ih =>
    intro x y z hx hy hr ho ht hb hf
    rw [Nat.cast_succ] at hb hx hy
    by_cases hz : |z| ≤ 1
    · exact h.unit hp hd pd (by omega) x y z (hx.band (by positivity))
        (hy.band (by positivity)) hr ho hz hf
    have hc : 3*d*G*n+2*d*G+d*G = 3*d*G*(n+1) := by ring
    have hw : 3*d*G*n+2*d*G ≤ 3*d*G*(n+1) := by
      rw [← hc]
      exact le_add_of_nonneg_right (by positivity)
    have tx := hx.relax hw
    have ty := hy.relax hw
    by_cases ha : Fast p (2*d) x ∨ ¬Fast p (2*d) y
    · exact direct h hd pd he hg hq child ih tx ty hr ho (by omega) ht hb hf ha
    push Not at ha
    let a := 2*x-y
    let b := 2*y-x
    have ea : a = x+d*(-z) := by unfold a; rw [hr]; ring
    have eb : b = y+d*z := by unfold b; rw [hr]; ring
    have ta : Core L U (3*d*G*n+2*d*G) a := by
      rw [ea]
      exact hx.move hd (show |-z| ≤ G by rwa [abs_neg]) hc.le
    have tb : Core L U (3*d*G*n+2*d*G) b := by
      rw [eb]
      exact hy.move hd ht hc.le
    have ix := tx.band (by positivity)
    have iy := ty.band (by positivity)
    have ia := ta.band (by positivity)
    have ib := tb.band (by positivity)
    have fa : ¬ Fast p (2*d) a := by
      rw [h.toggle (by omega : 0 < 2*d) pd.twice he iy ia
        (show a = y+2*d*(-z) by unfold a; rw [hr]; ring) (by omega)]
      exact not_not.mpr ha.2
    have fb : Fast p (2*d) b :=
      (h.toggle (by omega : 0 < 2*d) pd.twice he ix ib
        (show b = x+2*d*z by unfold b; rw [hr]; ring) ho).mpr ha.1
    have hb' : Fast p d b :=
      (h.preserve hd pd (by omega) ix ib
        (show b = x+2*d*z by unfold b; rw [hr]; ring)).mpr hf
    have h₁ := direct h hd pd he hg hq child ih tx ta ea (by omega)
      (by rw [abs_neg]; omega) (by rwa [abs_neg]) (by rwa [abs_neg]) hf (.inr fa)
    have h₂ := direct h hd pd he hg hq child ih tb ty
      (show y = b+d*(-z) by unfold b; rw [hr]; ring) (by omega)
      (by rw [abs_neg]; omega) (by rwa [abs_neg]) (by rwa [abs_neg]) hb' (.inl fb)
    rcases lt_or_gt_of_ne (hp.ne (show x ≠ y by
      intro heq
      have hh := mul_eq_zero.mp (show d*z = 0 by omega)
      omega)) with hh|hh
    · exact hh
    · exact False.elim (h4 b y x a d z ib iy ix ia pd (by omega) ho hr rfl rfl h₂ hh h₁)

end Erdos195.Chord
