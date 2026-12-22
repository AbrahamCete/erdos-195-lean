import Erdos195.GaleCost

/-! # The whole row test is charged within one enlarged physical interval -/

namespace Erdos195.Gale
open Erdos195.Squall Erdos195.Span Finset

/-- The order on the three sites is strict and straddles the specified cut. -/
def Crosses (p : Ranking) (T : ℕ) (x y z : ℤ) :=
  p x < p y ∧ p y < p z ∧ p x < T ∧ T ≤ p z

def Swing (p : Ranking) (T x t : ℕ) :=
  Crosses p T x (↑(x+t:ℕ)) (↑(x+2*t:ℕ)) ∨
    Crosses p T (↑(x+2*t:ℕ)) (↑(x+t:ℕ)) x

def Shot (p : Ranking) (X T D H : ℕ) (b : Tile) :=
  X ≤ b.1 ∧ b.1+2*b.2 ≤ 10*X ∧ 0 < b.2 ∧ b.2 ≤ H ∧ D ∣ b.2 ∧ Swing p T b.1 b.2

def Net (p : Ranking) (X T D H : ℕ) (E : Finset ℕ) :=
  ∀ x t : ℕ, Shot p X T D H (x,t) → Paid E x t

def near (E : Finset ℕ) (a R k : ℕ) :=
  E.filter fun e => a ≤ e+guard k*R ∧ e < a+(guard k+2)*R

structure Located (X a R k d c : ℕ) (x : ℤ) : Prop where
  low : (X:ℤ) ≤ x
  high : x ≤ ↑(10*X:ℕ)
  start : (a:ℤ) ≤ x+↑(guard k*R:ℕ)
  stop : x < ↑(a+(guard k+2)*R:ℕ)
  lane : x.toNat % d = c % d

variable {p : Ranking} {X T k j a R D d r c : ℕ} {x y z : ℤ} {E : Finset ℕ}

theorem located (lo : 3*X ≤ 2*a) (hi : a ≤ 8*X) (room : 2*((guard k+2)*R) ≤ X)
    (hd : 0 < d) (he : R=d*2^j) (hr : r < d)
    (i : ℤ) (h : Inside (-↑(guard k*2^j:ℕ)) (↑((guard k+2)*2^j:ℕ)-1) i) :
    Located X a R k d (a+r) (↑(a+r:ℕ)+i*d) := by
  have ha := mul_le_mul_of_nonneg_right h.1 (show (0:ℤ) ≤ d by omega)
  have hb := mul_le_mul_of_nonneg_right h.2 (show (0:ℤ) ≤ d by omega)
  rw [neg_mul,←Nat.cast_mul,show guard k*2^j*d=guard k*R by rw [he];ring] at ha
  rw [sub_mul,one_mul,←Nat.cast_mul,show (guard k+2)*2^j*d=(guard k+2)*R by rw [he];ring] at hb
  rw [add_mul] at hb room
  have h₀ : (X:ℤ) ≤ ↑(a+r:ℕ)+i*d := by omega
  refine ⟨h₀,by omega,by omega,by rw [add_mul];omega,?_⟩
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,Int.toNat_of_nonneg (by omega),Int.add_mul_emod_self_right]

theorem Located.hit (h : Located X a R k d c x) (hx : x.toNat ∈ E) :
    (seen (near E a R k) d c).Nonempty := by
  have := h.start
  have := h.stop
  have := h.low
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by omega,by omega⟩,h.lane⟩⟩

theorem Net.hit (v : Net p X T D ((guard k+1)*R) E) (hd : D ∣ d)
    (hx : Located X a R k d c x) (hy : Located X a R k d c y) (hz : Located X a R k d c z)
    (he : x+z=2*y) (hlt : x < y) (h : Crosses p T x y z ∨ Crosses p T z y x) :
    (seen (near E a R k) d c).Nonempty := by
  have := hx.low
  have := hz.high
  have := hx.start
  have hh := hz.stop
  rw [add_mul] at hh
  have hu : x.toNat + (y.toNat-x.toNat) = y.toNat := by omega
  have hw : x.toNat + 2*(y.toNat-x.toNat) = z.toNat := by omega
  have hs : Swing p T x.toNat (y.toNat-x.toNat) := by
    unfold Swing
    rwa [hu,hw,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega)]
  have heq : x.toNat ≡ y.toNat [MOD d] := hx.lane.trans hy.lane.symm
  have dv := (Nat.modEq_iff_dvd' (show x.toNat ≤ y.toNat by omega)).mp heq
  have hp := v x.toNat (y.toNat-x.toNat)
    ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega,by dsimp;rw [add_mul];omega,
      hd.trans dv,hs⟩
  unfold Paid at hp
  rw [hu,hw] at hp
  rcases hp with u|u|u
  · exact hx.hit u
  · exact hy.hit u
  · exact hz.hit u


theorem Net.waiver (v : Net p X T D ((guard k+1)*R) E)
    (hp : Function.Injective p) (h4 : Protected p X)
    (lo : 3*X ≤ 2*a) (hi : a ≤ 8*X) (room : 2*((guard k+2)*R) ≤ X) :
    Waiver p T k a R D (near E a R k) := by
  intro d j r dv hd he hr hn
  by_contra no
  apply hn
  let f (i : ℤ) := ↑(a+r:ℕ)+i*d
  have g := located lo hi room hd he hr
  have hh (i j l : ℤ) (e : i+l=2*j) : f i+f l=2*f j := by
    unfold f;rw [show l=2*j-i by omega];ring
  refine ⟨?_,?_,?_⟩
  · intro i j e
    exact mul_right_cancel₀ (by omega : (d:ℤ) ≠ 0) (add_left_cancel (hp e))
  · intro i j l n h₁ h₂ h₃ h₄ e₁ e₂
    have e : 2*f j - f i = f l := by have := hh _ _ _ e₁;omega
    have b : 3*f j -2*f i = f n := by have := hh _ _ _ e₂;omega
    have hh' := h4 (f i) (f j) (g i h₁).low (g j h₂).low
    rw [e,b] at hh'
    exact hh' (g l h₃).low (g n h₄).low
  · intro i j l h₁ h₂ h₃ e₁ hi' hj'
    change p (f i) < p (f j) at hi'
    change p (f j) < p (f l) at hj'
    change paint p T (f i) = paint p T (f l)
    unfold paint
    by_cases h : p (f i) < T ∧ T ≤ p (f l)
    · have h' : Crosses p T (f i) (f j) (f l) := ⟨hi',hj',h⟩
      have ne : f i ≠ f j := fun eq => (ne_of_lt hi') (congrArg p eq)
      have e := hh _ _ _ e₁
      apply False.elim
      apply no
      rcases lt_or_gt_of_ne ne with u|u
      · exact v.hit dv (g i h₁) (g j h₂) (g l h₃) e u (.inl h')
      · exact v.hit dv (g l h₃) (g j h₂) (g i h₁) ((add_comm _ _).trans e)
          (show f l < f j by omega) (.inr h')
    split_ifs <;> omega

end Erdos195.Gale
