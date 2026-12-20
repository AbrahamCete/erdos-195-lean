import Erdos195.FiniteColours
import Erdos195.Rotor

/-!
# Inversion profiles and simultaneous selection

All distances and ratio margins in `Window` are in the coordinates
of the lattice.  The width `W` of the selection interval depends
only on the requested progression length, never on a ranking.
-/

namespace Erdos195.Rotor

def Window (n J x y : ℤ) : Prop :=
  n ≤ (x.natAbs:ℤ) ∧ n ≤ (y.natAbs:ℤ) ∧ ((0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) ∧
  x%4 = 0 ∧
  ((y%4 = 2 ∧ 5*(y.natAbs:ℤ)+J ≤ 6*(x.natAbs:ℤ) ∧ (x.natAbs:ℤ)+J ≤ 2*(y.natAbs:ℤ)) ∨
   (y%2 = 1 ∧
     ((2*(x.natAbs:ℤ)+3*J ≤ (y.natAbs:ℤ) ∧ (y.natAbs:ℤ) ≤ 2*(x.natAbs:ℤ)+5*J) ∨
      (5*(y.natAbs:ℤ)+J ≤ 4*(x.natAbs:ℤ) ∧ 2*(x.natAbs:ℤ)+J ≤ 3*(y.natAbs:ℤ)))))

def Tilt (u v : ℤ) : Prop :=
  (u = 4 ∧ v = 0) ∨ (u = -4 ∧ v = 0) ∨
  (u = 12 ∧ v = 8) ∨ (u = -12 ∧ v = -8) ∨
  (u = 16 ∧ v = 8) ∨ (u = -16 ∧ v = -8)

def Run (p : Ranking) (k W : ℕ) (n J : ℤ) : Prop :=
  ∃ (x y u v : ℤ) (d : ℕ), 0 < d ∧ d ≤ W ∧ Tilt u v ∧
    ∀ i : ℕ, i < k →
      Window n J (x+u*d*i) (y+v*d*i) ∧ p (y+v*d*i) < p (x+u*d*i)

abbrev Box := Fin 541 × Fin 541
abbrev Ink := Box × Fin 4

def Pool (k W : ℕ) : Prop :=
  ∀ C : ℕ → Ink, ∃ a d : ℕ, ∃ c : Ink, 0 < d ∧ d ≤ W ∧
    ∀ i : ℕ, i < k → a+d*i < W ∧ C (a+d*i) = c

def Try (k W : ℕ) (Q : ℤ → Prop) : Prop :=
  ∀ a d : ℕ, 0 < d → d ≤ W → (∀ i : ℕ, i < k → a+d*i < W) →
    ∃ i : ℕ, i < k ∧ Q (↑(a+d*i : ℕ))

variable {p : Ranking} {k W : ℕ} {n J : ℤ} {Q : ℤ → Prop}

theorem pool (k : ℕ) : ∃ W, Pool k W := Barrage.colour_interval k Ink

theorem Pool.pos (hw : Pool k W) : 0 < W := by
  obtain ⟨_,_,_,ha,hb,_⟩ := hw (fun _ => ((0,0),0))
  exact ha.trans_le hb

theorem Window.neg {x y : ℤ} (h : Window n J x y) : Window n J (-x) (-y) := by
  unfold Window at *
  simp only [Int.natAbs_neg]
  omega

theorem Run.neg (h : Run (fun x => p (-x)) k W n J) : Run p k W n J := by
  obtain ⟨x,y,u,v,d,hd,hw,ht,h⟩ := h
  refine ⟨-x,-y,-u,-v,d,hd,hw,by unfold Tilt at *; omega,?_⟩
  intro i hi
  rw [show -x+-u*(d:ℤ)*i = -(x+u*d*i) by ring, show -y+-v*(d:ℤ)*i = -(y+v*d*i) by ring]
  exact ⟨(h i hi).1.neg,(h i hi).2⟩

theorem Try.trivial (hk : 0 < k) (h : ∀ i : ℤ, 0 ≤ i → i < W → Q i) : Try k W Q := by
  intro a d _ _ hb
  exact ⟨0,hk,h _ (by omega) (by exact_mod_cast hb 0 hk)⟩

/-- A failed arithmetic family would itself supply the requested output. -/
theorem trial (hi : Function.Injective p) (hr : ¬ Run p k W n J)
    (X Y : ℤ → ℤ) (u v : ℤ) (ht : Tilt u v)
    (hs : ∀ i : ℤ, X i = X 0+u*i ∧ Y i = Y 0+v*i)
    (hf : ∀ i : ℤ, 0 ≤ i → i < W → Window n J (X i) (Y i)) :
    Try k W (fun i => p (X i) < p (Y i)) := by
  intro a d hd hd' hb
  by_contra! h
  apply hr
  refine ⟨X a,Y a,u,v,d,hd,hd',ht,?_⟩
  intro i hki
  let j := (↑(a+d*i : ℕ) : ℤ)
  have ex : X a+u*(d:ℤ)*i = X j := by
    rw [(hs a).1,(hs j).1]
    unfold j
    push_cast
    ring
  have ey : Y a+v*(d:ℤ)*i = Y j := by
    rw [(hs a).2,(hs j).2]
    unfold j
    push_cast
    ring
  rw [ex,ey]
  have hw := hf j (by unfold j; omega) (by unfold j; exact_mod_cast hb i hki)
  refine ⟨hw,lt_of_le_of_ne (h i hki) (fun he => ?_)⟩
  have : Y j = X j := hi he
  unfold Window at hw
  omega

theorem Pool.choose (hw : Pool k W) (F : Ink → ℤ → Prop) (h : ∀ r, Try k W (F r)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < W ∧ ∀ r, F r i := by
  classical
  by_contra! he
  have fail (i : ℕ) : ∃ r : Ink, i < W → ¬ F r i := by
    by_cases hlt : i < W
    · obtain ⟨r,hr⟩ := he i (by omega) (by omega)
      exact ⟨r,fun _ => hr⟩
    exact ⟨((0,0),0),fun hp => (hlt hp).elim⟩
  choose C hC using fail
  obtain ⟨a,d,r,hd,hle,hf⟩ := hw C
  obtain ⟨i,hi,hg⟩ := h r a d hd hle fun j hj => (hf j hj).1
  obtain ⟨hh,hj⟩ := hf i hi
  exact hC _ hh (by rwa [hj])

theorem Pool.four (hw : Pool k W) {A B C D : Box → ℤ → Prop}
    (h : ∀ r, Try k W (A r) ∧ Try k W (B r) ∧ Try k W (C r) ∧ Try k W (D r)) :
    ∃ i : ℤ, 0 ≤ i ∧ i < W ∧ ∀ r, A r i ∧ B r i ∧ C r i ∧ D r i := by
  let F : Ink → ℤ → Prop := fun ⟨r,j⟩ =>
    if j = 0 then A r else if j = 1 then B r else if j = 2 then C r else D r
  have hf : ∀ r, Try k W (F r) := by
    rintro ⟨r,j⟩
    obtain ⟨a,b,c,d⟩ := h r
    simp only [F]
    split_ifs <;> assumption
  obtain ⟨i,hi,hj,he⟩ := hw.choose F hf
  exact ⟨i,hi,hj,fun r => ⟨he (r,0),he (r,1),he (r,2),he (r,3)⟩⟩

theorem Pool.pick (hw : Pool k W) {A B C D : ℤ → Prop}
    (ha : Try k W A) (hb : Try k W B) (hc : Try k W C) (hd : Try k W D) :
    ∃ i : ℤ, 0 ≤ i ∧ i < W ∧ A i ∧ B i ∧ C i ∧ D i := by
  obtain ⟨i,hi,hj,h⟩ := hw.four (A := fun _ => A) (B := fun _ => B) (C := fun _ => C)
    (D := fun _ => D) fun _ => ⟨ha,hb,hc,hd⟩
  exact ⟨i,hi,hj,h (0,0)⟩

theorem Pool.one (hw : Pool k W) (h : Try k W Q) :
    ∃ i : ℤ, 0 ≤ i ∧ i < W ∧ Q i := by
  obtain ⟨i,hi,hj,hq,_⟩ := hw.pick h h h h
  exact ⟨i,hi,hj,hq⟩

theorem Try.imp {G : ℤ → Prop} (h : Try k W Q)
    (e : ∀ i, Q i → G i) : Try k W G := by
  intro a d hd hd' hb
  obtain ⟨i,hi,hq⟩ := h a d hd hd' hb
  exact ⟨i,hi,e _ hq⟩

theorem Run.mono {l : ℤ} (h : Run p k W n J) (hl : l ≤ n) : Run p k W l J := by
  obtain ⟨x,y,u,v,d,hd,hw,ht,h⟩ := h
  refine ⟨x,y,u,v,d,hd,hw,ht,fun i hi => ?_⟩
  obtain ⟨⟨a,b,c⟩,e⟩ := h i hi
  exact ⟨⟨hl.trans a,hl.trans b,c⟩,e⟩

end Erdos195.Rotor
