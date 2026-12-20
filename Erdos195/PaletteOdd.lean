import Erdos195.Palette

/-!
# An odd period collapses

The fastest colour is closed under doubling around a point of that colour.
If there is any slower point, the union of slower colours is symmetric
about some slower point, so the fastest colour has that symmetry too.
Together these two maps generate all positive odd multiples on a line.
-/

namespace Erdos195.Palette

variable {f t : ℤ → ℕ} {a c : ℤ}

private theorem multiples
    (hd : ∀ x, f x = f a → f (2*x-a) = f a)
    (hs : ∀ x, f x = f a → f (2*c-x) = f a) (n : ℕ) :
    f (c+(2*(n:ℤ)+1)*(a-c)) = f a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    let x := c+(2*((n/2:ℕ):ℤ)+1)*(a-c)
    have hx : f x = f a := ih (n/2) (by omega)
    rcases show (n:ℤ) = 2*((n/2:ℕ):ℤ) ∨ (n:ℤ) = 2*((n/2:ℕ):ℤ)+1 by omega with he|he
    · convert hd x hx using 2
      unfold x
      rw [he]
      ring
    · convert hs _ (hd _ (hs _ hx)) using 2
      unfold x
      rw [he]
      ring

theorem Controls.odd (h : Controls f t) (n : ℕ)
    (hp : Period (2*(n:ℤ)+1) f) : Binary 0 f := by
  obtain ⟨a,ha,hr⟩ := h.root
  have he (x : ℤ) : f x = f a := by
    by_contra hn
    obtain ⟨c,hc,hs⟩ := h.centre (f a+1) ⟨x,by have := ha x; omega⟩
    have hg (y : ℤ) (hy : f y = f a) : f (2*c-y) = f a := by
      by_contra hq
      have := ha (2*c-y)
      have := hs (2*c-y) (by omega)
      rw [sub_sub_cancel] at this
      omega
    have hd (y : ℤ) (hy : f y = f a) : f (2*y-a) = f a :=
      le_antisymm ((hr y).trans hy.le) (ha _)
    have hw := multiples hd hg n
    have hz := hp (c+(2*(n:ℤ)+1)*(a-c)) c ⟨a-c,by ring⟩
    omega
  exact fun x y => (he x).trans (he y).symm

end Erdos195.Palette
