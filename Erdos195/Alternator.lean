import Erdos195.RayOrder

/-!
# Rigidity from two step lengths

Two periodic comparison signs cannot form a directed square. When one
step is an odd multiple of g, testing it and its successor by g is
enough to force the first comparison to toggle already at distance g.
-/

namespace Erdos195.Parallel

def Tog (F : ℤ → Prop) (d : ℤ) := ∀ x : ℤ, F (x+d) ↔ ¬ F x

namespace Tog

variable {F : ℤ → Prop} {d : ℤ}

theorem even (h : Tog F d) (x : ℤ) (k : ℕ) :
    F (x+2*(k:ℤ)*d) ↔ F x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x+2*((k+1:ℕ):ℤ)*d = x+2*(k:ℤ)*d+d+d by push_cast; ring,
      h, h, not_not, ih]

theorem period (h : Tog F d) (x z : ℤ) :
    F (x+2*z*d) ↔ F x := by
  by_cases hz : 0 ≤ z
  · simpa only [Int.toNat_of_nonneg hz] using h.even x z.toNat
  have hh := h.even (x+2*z*d) (-z).toNat
  rw [Int.toNat_of_nonneg (by omega),show x+2*z*d+2*(-z)*d = x by ring] at hh
  exact hh.symm

theorem odd (h : Tog F d) (x z : ℤ) :
    F (x+(2*z+1)*d) ↔ ¬ F x := by
  rw [show x+(2*z+1)*d = x+2*z*d+d by ring,h,h.period]

theorem move (h : Tog F d) (x z : ℤ) :
    F (x+z*d) ↔ (if z%2 = 0 then F x else ¬ F x) := by
  split
  · next hz => exact (show 2*(z/2) = z by omega) ▸ h.period x (z/2)
  · next hz => exact (show 2*(z/2)+1 = z by omega) ▸ h.odd x (z/2)

end Tog

/-- The order on the four corners x,x+d,x+e,x+d+e forbids
opposite changes of the two comparison signs. -/
def Square (F G : ℤ → Prop) (d e : ℤ) :=
  ∀ x : ℤ, F x → ¬ F (x+e) → G (x+d) → G x

variable {F G : ℤ → Prop} {d e g : ℤ}

theorem Square.rev (h : Square G F e d) :
    Square (fun x => ¬ F x) (fun x => ¬ G x) d e := by
  intro x hx hn h₁ h₂
  exact hx (h x h₂ h₁ (not_not.mp hn))

private theorem carry {A : ℤ → Prop} (x d : ℤ) (n : ℕ)
    (h : ∀ i : ℕ, A (x+(i:ℤ)*d) → A (x+(i:ℤ)*d+d)) (hx : A x) :
    A (x+(n:ℤ)*d) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [show x+((n+1:ℕ):ℤ)*d = x+(n:ℤ)*d+d by push_cast; ring]
    exact h n ih

private theorem locked (hf : Tog F d) (hg : Tog G e) (h : Square F G d e)
    (q : ℕ) (hd : d = (2*(q:ℤ)+1)*g) (he : e = d+g)
    (x : ℤ) (hx : ¬ G x) (hxd : G (x+d)) :
    F (x+e) ↔ F x := by
  let m := 2*q+1
  have pin (z : ℤ) : F (z+(m:ℤ)*e) ↔ F z := by
    rw [show z+(m:ℤ)*e = z+2*((q:ℤ)+1)*d by unfold m; rw [he,hd]; push_cast; ring]
    exact hf.period _ _
  have force (z : ℤ) (hz : ¬ G z) (hz' : G (z+d)) : F z → F (z+e) :=
    fun h₁ => Classical.byContradiction (fun h₂ => hz (h z h₁ h₂ hz'))
  refine ⟨?_,force x hx hxd⟩
  intro hu
  have aux (i : ℕ) : F (x+e+(i:ℤ)*e) → F (x+e+(i:ℤ)*e+e) := by
    let z := x+e+(i:ℤ)*e
    by_cases hi : ((i:ℤ)+1)%2 = 0
    · have eq : z = x+2*(((i:ℤ)+1)/2)*e := by
        rw [show 2*(((i:ℤ)+1)/2) = i+1 by omega]
        unfold z
        ring
      have eq' : z+d = x+d+2*(((i:ℤ)+1)/2)*e := by rw [eq]; ring
      apply force z
      · rw [eq,hg.period]; exact hx
      · rw [eq',hg.period]; exact hxd
    · let j := ((i:ℤ)+1+m)/2
      have eq : z+(m:ℤ)*e = x+2*j*e := by
        rw [show 2*j = i+1+m by unfold j m; omega]
        unfold z
        ring
      have eq' : z+(m:ℤ)*e+d = x+d+2*j*e := by rw [eq]; ring
      have h₀ : ¬ G (z+(m:ℤ)*e) := by rw [eq,hg.period]; exact hx
      have h₁ : G (z+(m:ℤ)*e+d) := by rw [eq',hg.period]; exact hxd
      intro ht
      apply (pin (z+e)).mp
      rw [show z+e+(m:ℤ)*e = z+(m:ℤ)*e+e by ring]
      exact force _ h₀ h₁ ((pin z).mpr ht)
  have hc := carry (x+e) e (2*q) aux hu
  rw [show x+e+((2*q:ℕ):ℤ)*e = x+(m:ℤ)*e by unfold m; push_cast; ring,pin] at hc
  exact hc

/-- An arithmetic square principle: no appeal to any shorter-step chord. -/
theorem square_tog (hf : Tog F d) (hg : Tog G e) (h : Square F G d e)
    (hr : Square G F e d) (q : ℕ) (hd : d = (2*(q:ℤ)+1)*g) (he : e = d+g) :
    Tog F g := by
  intro x
  have hchange : ∃ i : ℕ, ¬ (G (x+(i:ℤ)*d+d) ↔ G (x+(i:ℤ)*d)) := by
    by_contra! hsame
    have hc (i : ℕ) : G (x+(i:ℤ)*d) ↔ G x := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [show x+((i+1:ℕ):ℤ)*d = x+(i:ℤ)*d+d by push_cast; ring,hsame,ih]
    have hu := hc (2*q+2)
    rw [show x+((2*q+2:ℕ):ℤ)*d = x+(2*(q:ℤ)+1)*e by rw [he,hd]; push_cast; ring,
      hg.odd] at hu
    tauto
  obtain ⟨i,hi⟩ := hchange
  let y := x+(i:ℤ)*d
  have hu : F (y+e) ↔ F y := by
    by_cases hy : G y
    · have hy' : ¬ G (y+d) := fun h₀ => hi (iff_of_true h₀ hy)
      have hh := locked (F := fun u => ¬ F u) (G := fun u => ¬ G u)
        (fun u => not_congr (hf u)) (fun u => not_congr (hg u)) hr.rev q hd he y
        (not_not.mpr hy) hy'
      exact not_iff_not.mp hh
    · have hy' : G (y+d) := Classical.byContradiction (fun h₀ => hi (iff_of_false h₀ hy))
      exact locked hf hg h q hd he y hy hy'
  unfold y at hu
  rw [show x+(i:ℤ)*d+e = x+e+(i:ℤ)*d by ring,hf.move,hf.move,
    show x+e = x+g+d by rw [he]; ring,hf] at hu
  split at hu <;> tauto

end Erdos195.Parallel
