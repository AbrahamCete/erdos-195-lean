import Erdos195.Prefix

/-!
# Alternations at selected time cuts

The chronological threshold is the time of a mark `w`. A wave reads
from left to right in space; its labels alternate old and new. There is
no restriction on the time ordering of marks within the old group.
-/

namespace Erdos195.Runs

def Side (p : Ranking) (w : ℤ) (s : Bool) (x : ℤ) : Prop :=
  p x ≤ p w ↔ s = true

inductive Wave (p : Ranking) (w : ℤ) : ℤ → ℤ → Bool → ℕ → Prop
  | nil (a b : ℤ) (s : Bool) : Wave p w a b s 0
  | step {a b : ℤ} {s : Bool} {n : ℕ} (x : ℤ)
      (lo : a ≤ x) (hi : x < b) (label : Side p w s x)
      (tail : Wave p w (x+1) b (!s) n) : Wave p w a b s (n+1)

/-- A bound for just one starting phase. -/
def Cap (p : Ranking) (w a b : ℤ) (s : Bool) (k : ℕ) : Prop :=
  ∀ n : ℕ, Wave p w a b s n → n ≤ k

/-- Admissibility is imposed at the marks only. This matters when
passing to a smaller set of ranks inside a contiguous interval. -/
def Marked (p : Ranking) (a b : ℤ) (s : Bool) (k : ℕ) (M : Finset ℤ) : Prop :=
  ∀ w ∈ M, a ≤ w ∧ w < b ∧ Cap p w a b s k

variable {p : Ranking} {w a b x y l r : ℤ} {s u : Bool} {k n : ℕ} {M : Finset ℤ}

theorem Wave.widen (h : Wave p w a b s n) (hl : l ≤ a) (hr : b ≤ r) :
    Wave p w l r s n := by
  induction h generalizing l with
  | nil => exact .nil _ _ _
  | step x lo hi label _ ih =>
    exact .step x (hl.trans lo) (hi.trans_le hr) label (ih le_rfl hr)

theorem Cap.restrict (h : Cap p w a b s k) (hl : a ≤ l) (hr : r ≤ b) :
    Cap p w l r s k :=
  fun n hw => h n (hw.widen hl hr)

theorem Marked.sub (h : Marked p a b s k M) (hl : a ≤ l) (hr : r ≤ b) :
    Marked p l r s k (M.filter fun w => l ≤ w ∧ w < r) := by
  intro w hw
  obtain ⟨hw,h1,h2⟩ := Finset.mem_filter.mp hw
  exact ⟨h1,h2,(h w hw).2.2.restrict hl hr⟩

/-- Two unlike labels to the right allow one to finish any wave. -/
theorem Wave.append (h : Wave p w l r s n) (hr : l ≤ r)
    (hx : r ≤ x) (hxy : x < y) (hy : y < b)
    (h1 : Side p w u x) (h2 : Side p w (!u) y) :
    Wave p w l b s (n+1) := by
  induction h with
  | nil l r s =>
    by_cases hs : s = u
    · exact .step x (by omega) (by omega) (hs.symm ▸ h1) (.nil _ _ _)
    · have he : s = !u := by cases s <;> cases u <;> simp_all
      exact .step y (by omega) hy (he.symm ▸ h2) (.nil _ _ _)
  | step z lo hi label _ ih =>
    exact .step z lo (by omega) label (ih (by omega) hx)

theorem Cap.before (h : Cap p w a b s (k+1)) (h1 : Side p w s x)
    (h2 : Side p w (!s) y) (hxy : x < y) (hy : y < b)
    (hl : a ≤ l) (hx : l ≤ x) : Cap p w l x s k := by
  intro n hw
  have hh := h (n+1) ((hw.append hx le_rfl hxy hy h1 h2).widen hl le_rfl)
  omega

theorem Cap.after (h : Cap p w a b s (k+1)) (h1 : Side p w s x)
    (hx : a ≤ x) (hb : x < b) (hr : r ≤ b) : Cap p w (x+1) r (!s) k := by
  intro n hw
  have hh := h (n+1) (.step x hx hb h1 (hw.widen le_rfl hr))
  omega

theorem Marked.zero (hp : Function.Injective p) (h : Marked p a b s 0 M) :
    M.card ≤ 1 := by
  have highest (x y : ℤ) (hx : x ∈ M) (hy : y ∈ M) : p y ≤ p x := by
    obtain ⟨lx,rx,c⟩ := h x hx
    obtain ⟨ly,ry,_⟩ := h y hy
    cases s
    · by_contra! hlt
      exact absurd (c 1 (.step y ly ry (by simp [Side,hlt.not_ge]) (.nil _ _ _))) (by decide)
    · exact absurd (c 1 (.step x lx rx (by simp [Side]) (.nil _ _ _))) (by decide)
  exact Finset.card_le_one.mpr fun x hx y hy => hp (le_antisymm
    (highest y x hy hx) (highest x y hx hy))

end Erdos195.Runs
