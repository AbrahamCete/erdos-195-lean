import Erdos195.ShortcutProof

/-!
# Square-root gains without rising four-term progressions

The labels must climb at most one unit per step, but may fall arbitrarily
far. Only strictly rising progressions are excluded: neither distinct
labels nor the exclusion of falling progressions is needed. The small
scales use ternary subdivision, and the large ones use a 49-point grid.
-/

namespace Erdos195.Shortcut

def UnitRise (q : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i, i < n → q (i+1) ≤ q i + 1

variable {q : ℕ → ℕ} {n i j l x : ℕ}

theorem UnitRise.span (hr : UnitRise q n) (hij : i ≤ j) (hj : j ≤ n) :
    q j ≤ q i + (j-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := hr j (by omega)
    omega

/-- Elementary ternary estimate, used only to start the induction. -/
private theorem ternary (hs : Safe q n) (hr : UnitRise q n) (hx : x+l ≤ n)
    (hj : l < 3^j) : q (x+l)+2 ≤ q x + 2*2^j := by
  induction j generalizing x l with
  | zero =>
    have : l = 0 := by simpa using hj
    simp [this]
  | succ j ih =>
    rw [pow_succ] at hj
    let m := l/3
    have hm : 3*m ≤ l ∧ l ≤ 3*m+2 ∧ m < 3^j := by unfold m; omega
    have h1 := ih (x := x) (by omega) hm.2.2
    have h2 := ih (x := x+m) (by omega) hm.2.2
    have h3 := ih (x := x+2*m) (by omega) hm.2.2
    rw [show x+m+m = x+2*m by omega] at h2
    rw [show x+2*m+m = x+3*m by omega] at h3
    have h4 := hr.span (i := x+3*m) (by omega) hx
    rw [pow_succ]
    by_contra! h
    exact hs x m (by omega) (by omega) (by omega) (by omega)

private theorem small (hs : Safe q n) (hr : UnitRise q n) (hx : x+l ≤ n)
    (hj : l < 3^j) (hj' : j ≤ 14) : (q (x+l) - q x)^2 ≤ 1024*l := by
  induction j with
  | zero =>
    have : l = 0 := by simpa using hj
    simp [this]
  | succ j ih =>
    by_cases h : l < 3^j
    · exact ih h (by omega)
    have ha := ternary hs hr hx hj
    have hd : (2*2^(j+1))^2 ≤ 1024*3^j := by
      have hx' : ∀ i : Fin 14, (2*2^((i : ℕ)+1))^2 ≤ 1024*3^(i : ℕ) := by decide
      exact hx' ⟨j,by omega⟩
    exact (Nat.pow_le_pow_left (by omega : q (x+l)-q x ≤ 2*2^(j+1)) 2).trans
      (hd.trans (Nat.mul_le_mul_left 1024 (by omega)))

private theorem scaled {a z w m h : ℕ} (hh : 48*h ≤ l)
    (ha : a^2 ≤ 1024*(m*h)) (hz : 1024*l ≤ z^2) (hw : 1000000*m ≤ 48*w^2) :
    1000*a ≤ w*z := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (1000*a)^2 = 1000000*a^2 := by ring
    _ ≤ 1000000*(1024*(m*h)) := Nat.mul_le_mul_left _ ha
    _ = (1000000*m)*(1024*h) := by ring
    _ ≤ (48*w^2)*(1024*h) := Nat.mul_le_mul_right _ hw
    _ = w^2*(1024*(48*h)) := by ring
    _ ≤ w^2*z^2 := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 1024 hh).trans hz)
    _ = (w*z)^2 := by ring

/-- Restrict to a forward arithmetic grid. -/
theorem Safe.grid (hs : Safe q n) {m h : ℕ} (hgrid : x + m*h ≤ n) :
    Safe (fun a => q (x+a*h)) m := by
  intro i d hi
  have ha := Nat.mul_le_mul_right h hi
  rw [add_mul,mul_assoc] at ha
  have he := hs (x+i*h) (d*h) (by omega)
  simpa only [add_mul, mul_assoc, add_assoc] using he

/-- A square-root gain bound on every interval. -/
theorem square_on (hs : Safe q n) (hr : UnitRise q n) (hx : x+l ≤ n) :
    (q (x+l) - q x)^2 ≤ 1024*l := by
  induction l using Nat.strong_induction_on generalizing x with
  | h l ih =>
    by_cases h : l < 3^14
    · exact small hs hr hx h le_rfl
    by_contra! ht
    let m := l/48
    let z := q (x+l)-q x
    have hz : 1024*l < z^2 := ht
    have hg : 47000 < z := by
      by_contra! hsmall
      have := Nat.pow_le_pow_left hsmall 2
      omega
    have hm : 48*m ≤ l ∧ l ≤ 48*m+47 ∧ 0 < m := by unfold m; omega
    have hlast := hr.span (i := x+48*m) (by omega) hx
    refine Frame.impossible ⟨fun i => q (x+i*m), z, hs.grid (by omega), ?_, ?_⟩
    · intro i j w hw
      obtain ⟨hij,hj,hd,hw⟩ := hw
      have hlen : (j-i)*m < l :=
        (Nat.mul_lt_mul_of_pos_right hd hm.2.2).trans_le hm.1
      have hstep : x+i*m+(j-i)*m = x+j*m := by
        rw [add_assoc, ← add_mul, Nat.add_sub_of_le hij]
      have hp := Nat.mul_le_mul_right m hj
      have ha := ih ((j-i)*m) hlen (x := x+i*m) (by omega)
      rw [hstep] at ha
      have hw' := scaled hm.1 ha hz.le hw
      rw [Nat.mul_sub] at hw'
      omega
    · simp only [zero_mul, add_zero]
      unfold z at *
      omega

theorem square (hs : Safe q n) (hr : UnitRise q n) :
    (q n - q 0)^2 ≤ 1024*n := by
  simpa only [zero_add] using square_on hs hr (x := 0) (l := n) (by omega)

end Erdos195.Shortcut

namespace Erdos195.Climb

/-- Apply the square bound to an integer progression, in either direction. -/
theorem Slow.square {p : Ranking} {W : Finset ℤ} {x d : ℤ} {n : ℕ}
    (h : Slow p W x d n) (h4 : Clean p W) : (p (x+d*n) - p x)^2 ≤ 1024*n := by
  let q := fun i : ℕ => p (x+d*i)
  have hr : Shortcut.UnitRise q n := by
    intro i hi
    simpa [q,mul_add,add_assoc] using h.rise i hi
  have hs : Shortcut.Safe q n := by
    intro i k hi
    have ha := h4 (x+d*i) (x+d*((i+k:ℕ):ℤ))
    rw [show 2*(x+d*((i+k:ℕ):ℤ))-(x+d*i) = x+d*((i+2*k:ℕ):ℤ) by push_cast; ring,
        show 3*(x+d*((i+k:ℕ):ℤ))-2*(x+d*i) = x+d*((i+3*k:ℕ):ℤ) by push_cast; ring] at ha
    exact ha (h.inside i (by omega)) (h.inside (i+k) (by omega))
      (h.inside (i+2*k) (by omega)) (h.inside (i+3*k) hi)
  simpa [q] using Shortcut.square hs hr

end Erdos195.Climb
