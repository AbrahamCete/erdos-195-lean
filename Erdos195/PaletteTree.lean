import Erdos195.PaletteFork
import Erdos195.PaletteOdd

/-!
# The reflection test forces a dyadic priority tree

The labels in a cyclic palette need not all be different. In particular,
a two-colour criterion by itself must not be used to exclude a third
colour tied across a split.
-/

namespace Erdos195.Palette

variable {f t : ℤ → ℕ} {x y w : ℤ} {j i k : ℕ}

private theorem opposite (h : Split f) (hx : f x < k) (hy : k < f y) :
    ∃ a b, a%2 ≠ b%2 ∧ f a < k ∧ k < f b := by
  by_cases hd : x%2 = y%2
  · let z := x+1
    have hz : z%2 ≠ x%2 := by unfold z; omega
    rcases lt_trichotomy (f z) k with hw|hw|hw
    · exact ⟨z,y,by omega,hw,hy⟩
    · have he := h.align (x := x) (y := z) (by omega) hz.symm
        (u := y) (v := z) hd.symm rfl
      omega
    · exact ⟨x,z,hz.symm,hx,hw⟩
  exact ⟨x,y,hd,hx,hy⟩

private theorem bracket (h : Controls f t) (s : Split (part j f))
    (hji : j+i = 1) (hm : ∀ l, Mixed (part j f) l → Mixed (part i f) l → False)
    (hx : part j f x < part i f w) (hy : part i f w < part j f y) : False := by
  let k := part i f w
  have hc (z : ℤ) : part i f z = k := by
    rcases lt_trichotomy (part i f z) k with hz|hz|hz
    · exact (hm k ⟨x,y,hx,hy.le⟩ ⟨z,w,hz,le_rfl⟩).elim
    · exact hz
    · exact (hm (k+1) ⟨x,y,hx.trans (lt_add_one _),hy⟩ ⟨w,z,lt_add_one k,hz⟩).elim
  obtain ⟨a,b,hd,ha,hb⟩ := opposite s hx hy
  have hg := hc ((a+b+j)/2)
  unfold part at hg
  rw [show 2*((a+b+j)/2)+(i:ℤ) = a+b+j by omega] at hg
  exact h.no_middle s hd (ha.trans_eq hg.symm) (hg.trans_lt hb)

theorem Controls.split (h : Controls f t) (h₀ : Split (part 0 f))
    (h₁ : Split (part 1 f)) : Split f := by
  by_contra he
  unfold Split Before at he
  push Not at he
  obtain ⟨⟨b,w,hb⟩,⟨c,a,ha⟩⟩ := he
  have hm := fun l => h.no_both (k := l) h₀ h₁
  rcases lt_trichotomy (part 0 f a) (part 1 f w) with hg|hg|hg
  · exact bracket h h₀ (i := 1) rfl hm hg hb
  · exact hm (part 0 f a+1) ⟨a,b,by omega,by omega⟩ ⟨w,c,by omega,by omega⟩
  · exact bracket h h₁ (i := 0) rfl (fun l h₁ h₀ => hm l h₀ h₁) hg ha

/-- Only the 2-part of the period survives. -/
theorem Controls.binary (h : Controls f t) (k n : ℕ)
    (hp : Period ((2:ℤ)^k*(2*n+1)) f) : Binary k f := by
  induction k generalizing f t with
  | zero =>
    rw [pow_zero,one_mul] at hp
    exact h.odd n hp
  | succ k ih =>
    rw [pow_succ',mul_assoc] at hp
    have h₀ := ih (h.child 0) (hp.child 0)
    have h₁ := ih (h.child 1) (hp.child 1)
    exact ⟨h.split h₀.split h₁.split,h₀,h₁⟩

/-- Even though the test does not require the auxiliary ranks to refine
the colours, every strict priority is recovered. -/
theorem Binary.refines (g : Binary k f) (h : Controls f t) (hw : f x < f y) :
    t x < t y := by
  induction k generalizing x y f t with
  | zero => exact (hw.ne (g x y)).elim
  | succ k ih =>
    by_cases hd : x%2 = y%2
    · let j := (x%2).toNat
      have hj : j = 0 ∨ j = 1 := by unfold j; omega
      have hs : Binary k (part j f) := by
        rcases hj with hj|hj
        · rw [hj]; exact g.2.1
        · rw [hj]; exact g.2.2
      have hx : 2*(x/2)+(j:ℤ) = x := by unfold j; omega
      have hy : 2*(y/2)+(j:ℤ) = y := by unfold j; omega
      have ha := ih hs (h.child j) (x := x/2) (y := y/2)
      simpa only [part,hx,hy] using ha (by simpa only [part,hx,hy])
    by_contra! hh
    have hs := g.split.align hw hd (u := 2*y-x) (v := 2*x-y) (by omega) (by omega)
    have ht := h y x hh
    omega

end Erdos195.Palette
