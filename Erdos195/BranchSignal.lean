import Erdos195.BranchAccess

/-! # Activating a phase from one low marker -/

namespace Erdos195.Branch.Grid
open Beacon Flare

variable {M : Budget} {T x y j a : ℤ} {k n : ℕ} {v : Grid M k}

private theorem thick {p : Ranking} (w : Run p (x-100) n) (hr : Rise p x) :
    ∃ b, x-6 ≤ b ∧ b ≤ x ∧ b%2=x%2 ∧
      ∀ i : ℤ, 0 ≤ i → i ≤ 3 → Rise p (b+2*i) := by
  by_cases h : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → Rise p (x+2*i)
  · exact ⟨x,by omega,le_rfl,rfl,h⟩
  push Not at h
  obtain ⟨i,_,_,he'⟩ := h
  have he : ¬ Rise p (x+2*i) := not_lt.mpr he'
  have hn : x+2*i ≠ x := fun e => he (by rwa [e])
  have ht := (w.either (by omega : x-100 ≤ x+2*i)).resolve_left he
  refine ⟨x-6,le_rfl,by omega,by omega,fun j hj hj' => ?_⟩
  by_contra ht'
  have hn' : x-6+2*j ≠ x := fun e => ht' (by rwa [e])
  have hs := (w.either (by omega : x-100 ≤ x-6+2*j)).resolve_left ht'
  have : (1:ℤ) ≤ 2^n := step
  exact w.band.zigzag (by omega : x-100 ≤ x-6+2*j+1) (by omega : x-6+2*j+1 < x)
    (by omega : x < x+2*i+1) (by omega) (by omega) (by omega) hs hr ht

def Marker (v : Grid M k) (T a : ℤ) := -T ≤ v.u a ∧ v.u a ≤ T ∧
  ∀ b, b%2 ≠ a%2 → 2*T ≤ v.u b → v.q a < v.q b

private theorem send (lv : v.Live 0) (hc : fee M k ≤ T) (h : Marker v T a)
    (hx : 8*T ≤ v.u x) (hp : a%2 ≠ x%2) (hr : Rise v.q x) :
    ∃ y, x < y ∧ y%2 = x%2 ∧ Rise v.q y := by
  have hd := v.enough
  have h₀ := step (k := k)
  obtain ⟨hl,hu,he⟩ := h
  obtain ⟨D,n,hs,w⟩ := v.room (x := x) lv (by omega)
  obtain ⟨b,hb,hb',hb'',hB⟩ := thick w.toRun hr
  have ha : a < x-100 := v.strict.lt_iff_lt.mp (by rw [v.sub,mul_comm (2^k)];omega)
  have hg : b-a+6 ≤ D := by
    apply Int.le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^k)
    rw [mul_add,v.diff]
    have := v.mono hb'
    omega
  have hi : ∀ i : ℤ, 0 ≤ i → i ≤ 3 → v.q a < v.q (b+2*i) := by
    intro i hi _
    have ht := v.mono (by omega : x-6 ≤ b+2*i)
    rw [v.sub] at ht
    exact he _ (by omega) (by omega)
  obtain ⟨y,hy,_,hr',hy'⟩ := w.echo (v.guard a) (by omega) (by omega) hg
    (by omega) (.inr hi) hB
  exact ⟨y,by omega,by omega,hy'⟩

def Signal (v : Grid M k) (T j : ℤ) :=
  ∀ x, T ≤ v.u x → (Rise v.q x ↔ x%2 = j)

theorem activate (lv : v.Live 0) (hf : Phase v.q j) (hc : fee M k ≤ T) (h : Marker v T a)
    (he : a%2 = j) : Signal v (8*T) j := by
  obtain ⟨B,hB⟩ := hf.eventual
  have good (x : ℤ) (hx : 8*T ≤ v.u x) (hr : Rise v.q x) : x%2 = j := by
    by_contra hne
    suffices hh : ∀ m : ℕ, ∃ y ≥ x+m, y%2 = x%2 ∧ Rise v.q y by
      obtain ⟨y,hy,hp,ht⟩ := hh (B-x).toNat
      exact hne (hp.symm.trans ((hB y (by omega)).mp ht))
    intro m
    induction m with
    | zero => exact ⟨x,by simp,rfl,hr⟩
    | succ m ih =>
      obtain ⟨y,hy,hp,ht⟩ := ih
      obtain ⟨z,hz,hz',hz''⟩ := send lv hc h (hx.trans (v.mono (by omega : x ≤ y)))
        (by omega) ht
      exact ⟨z,by omega,hz'.trans hp,hz''⟩
  intro x hx
  refine ⟨good x hx,fun hs => ?_⟩
  have := v.enough
  have := step (k := k)
  obtain ⟨_,_,_,w⟩ := v.room (x := x) lv (by omega)
  exact (w.either (by omega : x-100 ≤ x)).resolve_right fun hu => by
    have := good (x+1) (hx.trans (v.mono (by omega))) hu
    omega

end Erdos195.Branch.Grid
