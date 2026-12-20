import Erdos195.RotorRun
import Erdos195.Radial

/-!
# Three applications of the successor rule

Fix an odd visit `b` and write `c = (b+a)/2` for a multiple of four,
with `a` a small old negative anchor.  In the coordinates
`X u = o+4u`, `o = 2b-c`, the resulting return is
`r = 3(t-u)`, up to a bounded error paid for by changing the anchor.
-/

namespace Erdos195.Rotor

def Angle (W : ℕ) (m t u : ℤ) : Prop :=
  180*m ≤ u ∧ u ≤ 360*m+W ∧ 60*m ≤ t-u ∧ 2*(t-u) ≤ u

def Hit (W : ℕ) (t u r : ℤ) : Prop :=
  -10*(W:ℤ) ≤ r-3*(t-u) ∧ r-3*(t-u) ≤ 10*(W:ℤ)

def History (p : Ranking) (n J : ℤ) : Prop :=
  ∀ a z : ℤ, -5*J ≤ a → a ≤ 5*J → n ≤ (z.natAbs:ℤ) → p a < p z

structure Scene (p : Ranking) (k W : ℕ) (n J : ℤ) where
  inj : Function.Injective p
  free : FourFree p
  pool : Pool k W
  pos : 0 < k
  avoid : ¬ Run p k W n J
  prev : History p n J
  floor : 0 < n
  fund : 10000*((W:ℤ)+1) ≤ J
  b : ℤ
  N : ℤ
  c : ℤ
  o : ℤ
  m : ℤ
  odd : b%2 = 1
  even : N%4 = 2
  large : n ≤ N
  first : p (-N) < p b
  next (x : ℤ) : o+720*m ≤ x → x%4 = 2 → p b < p x
  key : c%4 = 0
  join : o+c = 2*b
  anchor : -4*J ≤ 2*c-b ∧ 2*c-b ≤ -4*J+7
  size : 100*((W:ℤ)+1) ≤ m
  left : 5*N+J ≤ 6*(720*m-c)
  right : 1440*m+4*W-c+J ≤ 2*N
  span : 2*n+10*J ≤ b+480*m
  reach : 2*n+10*J ≤ 2*o+1440*m-b

namespace Scene

variable {p : Ranking} {k W : ℕ} {n J : ℤ} (f : Scene p k W n J)

def X (u : ℤ) := f.o+4*u
def Y (u : ℤ) := 2*f.X u-f.b
def Z (t u : ℤ) := f.b+8*(t-u)
def A (u : ℤ) := f.c-4*u
def B (t u : ℤ) := 2*f.Y u-f.X t
def C (t u r : ℤ) := f.c+16*(t-u)-4*r
def q (u : ℤ) := p (f.X u)

theorem qi : Function.Injective f.q := affine_inj f.inj f.o (by decide : (4:ℤ) ≠ 0)
theorem qf : FourFree f.q := affine_fourFree f.free f.o 4

variable {t u r : ℤ}

theorem winA (h : Angle W f.m t u) : Window n J (f.A u) (-f.N) := by
  obtain ⟨hl,hu,_⟩ := h
  have := f.floor
  have := f.fund
  have := f.left
  have := f.right
  have := f.large
  have := f.key
  have := f.even
  unfold A Window
  have : n ≤ 4*u-f.c := by
    have := f.span
    have := f.anchor
    have := f.join
    have := f.reach
    have := f.size
    omega
  exact ⟨by omega,by omega,Or.inr (by omega),by omega,Or.inl (by omega)⟩

theorem winB (h : Angle W f.m t u) : Window n J (f.B t u) (f.Y u) := by
  obtain ⟨hl,_,hd,ht⟩ := h
  have := f.floor
  have := f.fund
  have := f.odd
  have := f.key
  have := f.join
  have := f.anchor
  have := f.span
  have := f.reach
  unfold B Y X Window
  refine ⟨by omega,by omega,Or.inl (by omega),by omega,Or.inr ⟨by omega,Or.inr ?_⟩⟩
  omega

theorem winC (h : Angle W f.m t u) (g : Hit W t u r) :
    Window n J (f.C t u r) (f.Z t u) := by
  obtain ⟨_,_,hd,_⟩ := h
  have := f.floor
  have := f.fund
  have := f.odd
  have := f.key
  have := f.anchor
  have := f.span
  unfold Hit at g
  unfold C Z Window
  refine ⟨by omega,by omega,Or.inl (by omega),by omega,Or.inr ⟨by omega,Or.inl ?_⟩⟩
  omega

theorem turn (h : Angle W f.m t u) (g : Hit W t u r)
    (ha : p (f.A u) < p (-f.N)) (hb : p (f.B t u) < p (f.Y u))
    (hc : p (f.C t u r) < p (f.Z t u)) :
    f.q u < f.q t → f.q r < f.q t := by
  intro step
  have h₁ := f.next (f.X u) (by unfold X; unfold Angle at h; omega) (by
    have := f.odd
    have := f.join
    have := f.key
    unfold X
    omega)
  have he : p (f.Y u) < p (f.X u) := by
    apply jump f.inj f.free (ha.trans f.first) h₁
    · have := f.join; unfold A X; omega
    · unfold Y; omega
  have hz : p (f.Z t u) < p (f.X t) := by
    apply jump f.inj f.free hb (he.trans step)
    · unfold B; omega
    · unfold Z Y X; omega
  let a := 2*f.C t u r-f.Z t u
  have hold : p a < p (f.C t u r) := by
    have he := (f.winC h g).1
    have := f.fund
    have := f.anchor
    unfold Hit at g
    apply f.prev _ _ _ _ he
    all_goals unfold a C Z; omega
  apply lt_trans _ hz
  change p (f.X r) < _
  apply jump f.inj f.free hold hc
  · unfold a; omega
  have := f.join
  unfold C Z X
  omega

end Scene
end Erdos195.Rotor
