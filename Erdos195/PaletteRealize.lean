import Erdos195.PaletteSafety
import Erdos195.Palette

/-!
# Every binary palette can be scheduled with arbitrary finite budgets
-/

namespace Erdos195.Palette

def Priority (f : ℤ → ℕ) (H p : ℕ → ℕ) : Prop :=
  ∀ x y : ℕ, x ≤ H y → f x < f y → p x < p y

variable {p q r H : ℕ → ℕ} {f : ℤ → ℕ} {a b j k : ℕ}

private theorem read (ha : a%2 = j) : part j f ((a/2:ℕ):ℤ) = f a := by
  unfold part
  rw [show 2*((a/2:ℕ):ℤ)+(j:ℤ) = a by omega]

private theorem together (g : Agrees r j p) (e : Priority (part j f) (fun y => H (2*y+j)) p)
    (ha : a%2 = j) (hb : b%2 = j) (hl : a ≤ H b) (ht : f a < f b) : r a < r b := by
  apply (g.compare ha hb).mpr
  apply e
  · simp only [show 2*(b/2)+j = b by omega]
    omega
  rwa [read ha,read hb]

theorem combine (hj : j ≤ 1) (g : Agrees r j p) (e : Agrees r (1-j) q)
    (d : Speed r j (fun y => max (H y) (2*y)))
    (hs : Before (part j f) (part (1-j) f))
    (h₁ : Priority (part j f) (fun y => H (2*y+j)) p)
    (h₂ : Priority (part (1-j) f) (fun y => H (2*y+(1-j))) q) :
    Priority f H r := by
  intro a b hl ht
  by_cases ha : a%2 = j
  · by_cases hb : b%2 = j
    · exact together g h₁ ha hb hl ht
    exact d a b ha hb (hl.trans (le_max_left _ _))
  have he : a%2 = 1-j := by omega
  by_cases hb : b%2 = j
  · have hh := hs ((b/2:ℕ):ℤ) ((a/2:ℕ):ℤ)
    rw [read hb,read he] at hh
    exact (ht.not_ge hh).elim
  exact together e h₂ he (by omega) hl ht

private theorem join (hj : j ≤ 1) (hs : Before (part j f) (part (1-j) f))
    {u v : ℕ ≃ ℕ} (h₁ : Safe u.symm ∧ Priority (part j f) (fun y => H (2*y+j)) u.symm)
    (h₂ : Safe v.symm ∧ Priority (part (1-j) f) (fun y => H (2*y+(1-j))) v.symm) :
    ∃ z : ℕ ≃ ℕ, Safe z.symm ∧ Priority f H z.symm := by
  obtain ⟨r,g,e,d⟩ := merge u.symm v.symm hj (fun y => max (H y) (2*y))
  exact ⟨r.symm,safe hj g e d h₁.1 h₂.1,combine hj g e d hs h₁.2 h₂.2⟩

/-- Even the speed function can be chosen after the palette. -/
theorem Binary.realize (g : Binary k f) (H : ℕ → ℕ) :
    ∃ z : ℕ ≃ ℕ, Safe z.symm ∧ Priority f H z.symm := by
  induction k generalizing f H with
  | zero =>
    obtain ⟨z,hz,_⟩ := Album.permutation Album.ones
    exact ⟨z,⟨hz.forward,hz.backward⟩,fun x y _ hh => (hh.ne (g x y)).elim⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih g.2.1 (fun y => H (2*y+0))
    obtain ⟨v,hv⟩ := ih g.2.2 (fun y => H (2*y+1))
    rcases g.1 with h|h
    · exact join (H := H) (j := 0) (by decide) h (u := u) (v := v) hu hv
    exact join (H := H) (j := 1) (by decide) h (u := v) (v := u) hv hu

end Erdos195.Palette
