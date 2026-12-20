import Erdos195.Palette

/-!
# Separated threshold cuts and the three-colour obstruction

Assume both child palettes already split.  A threshold cannot cut both
children: in the child opposite a symmetry centre, reflection exchanges
the grandchildren.  A constant child between two different labels in
its sibling is excluded separately.
-/

namespace Erdos195.Palette

variable {f t : ℤ → ℕ} {x y u v : ℤ} {k j : ℕ}

private theorem fill (h : Before (part j f) (part k f)) (hu : u%2 = (j:ℤ))
    (hv : v%2 = (k:ℤ)) : f u ≤ f v := by
  have hw := h (u/2) (v/2)
  unfold part at hw
  rwa [show 2*(u/2)+(j:ℤ) = u by omega,show 2*(v/2)+(k:ℤ) = v by omega] at hw

theorem Split.align (s : Split f) (h : f x < f y) (hd : x%2 ≠ y%2)
    (hu : u%2 = x%2) (hv : v%2 = y%2) : f u ≤ f v := by
  rcases s with s|s
  · by_cases hx : x%2 = 0
    · exact fill s (by omega) (by omega)
    exact (h.not_ge (fill s (by omega) (by omega))).elim
  · by_cases hx : x%2 = 1
    · exact fill s (by omega) (by omega)
    exact (h.not_ge (fill s (by omega) (by omega))).elim

def Mixed (f : ℤ → ℕ) (k : ℕ) : Prop := ∃ x y, f x < k ∧ k ≤ f y

private theorem Split.no_mixed (s : Split f) {c : ℤ} (hc : c%2 = 1)
    (hr : ∀ a, k ≤ f a → k ≤ f (c-a)) (h : Mixed f k) : False := by
  obtain ⟨a,b,ha,hb⟩ := h
  have aux (q : ℤ) (hq : k ≤ f q) (hd : a%2 ≠ q%2) : False := by
    have hl := s.align (ha.trans_le hq) hd
      (u := c-q) (v := c-a) (by omega) (by omega)
    have hu := hr (c-a) ((hr q hq).trans hl)
    rw [sub_sub_cancel] at hu
    omega
  by_cases hd : a%2 = b%2
  · exact aux (c-b) (hr b hb) (by omega)
  exact aux b hb hd

theorem Controls.no_both (h : Controls f t) (h₀ : Split (part 0 f))
    (h₁ : Split (part 1 f)) (m₀ : Mixed (part 0 f) k) (m₁ : Mixed (part 1 f) k) :
    False := by
  have he : ∃ x, k ≤ f x := by
    obtain ⟨a,b,_,hb⟩ := m₀
    exact ⟨2*b+0,hb⟩
  obtain ⟨u,_,hw⟩ := h.centre k he
  by_cases hu : u%2 = 1
  · refine h₀.no_mixed hu (fun x hx => ?_) m₀
    unfold part at hx ⊢
    rw [show 2*(u-x)+((0:ℕ):ℤ) = 2*u-(2*x+0) by omega]
    exact hw _ hx
  refine h₁.no_mixed (c := u-1) (by omega) (fun x hx => ?_) m₁
  unfold part at hx ⊢
  rw [show 2*(u-1-x)+((1:ℕ):ℤ) = 2*u-(2*x+1) by omega]
  exact hw _ hx

/-- Two grandchildren on opposite sides in rank leave no intermediate
label at their arithmetic mean. -/
theorem Controls.no_middle (h : Controls f t) (s : Split (part j f))
    (hd : x%2 ≠ y%2) (hx : part j f x < f (x+y+j)) (hy : f (x+y+j) < part j f y) :
    False := by
  let a := 2*x+(j:ℤ)
  let b := x+y+(j:ℤ)
  let c := 2*y+(j:ℤ)
  change f a < f b at hx
  change f b < f c at hy
  have hb : t b < t a := by
    by_contra! hle
    have hw := (h a b hle).2
    rw [show 2*b-a = c by unfold a b c; omega] at hw
    omega
  have hc : t c < t b := by
    by_contra! hle
    have hw := (h b c hle).1
    rw [show 2*b-c = a by unfold a b c; omega] at hw
    omega
  have hs := s.align (x := x) (y := y) (hx.trans hy) hd
    (u := 2*y-x) (v := 2*x-y) (by omega) (by omega)
  have he : f (2*c-a) ≤ f (2*a-c) := by
    unfold a c
    unfold part at hs
    rwa [show 2*(2*y+(j:ℤ))-(2*x+j) = 2*(2*y-x)+j by omega,
      show 2*(2*x+(j:ℤ))-(2*y+j) = 2*(2*x-y)+j by omega]
  have hw := h c a (hc.trans hb).le
  omega

end Erdos195.Palette
