import Erdos195.Switch

/-!
# Separated two-ray tiles

The fast bit is positive in raw coordinates and also negative in the
coordinates x ↦ -1-x. Thus the raw negative priority is the opposite
one. Only mixed nodes need any saturation, even if a pure leaf is huge.
-/

namespace Erdos195.Switch

def Both (S : Set ℤ) : Prop :=
  (∃ x ∈ S, x < 0) ∧ ∃ x ∈ S, 0 ≤ x

/-- The order-independent data sufficient for negative-first assembly. -/
structure Root (S : Set ℤ) (f : ℤ) : Prop where
  positive : ∀ x y : ℤ, x%2 = f → y%2 ≠ f → 0 ≤ x → x < y → y ∈ S →
    x ∈ S ∧ 2*y-x ∈ S
  negative : ∀ x y : ℤ, x%2 = f → y%2 ≠ f → y < 0 → x < y → x ∈ S →
    y ∈ S ∧ 2*x-y ∈ S
  cross : ∀ x y : ℤ, x%2 = f → y%2 ≠ f → x < 0 → 0 ≤ y →
    x ∈ S → y ∈ S → 2*y-x ∈ S

def fibre (S : Set ℤ) (k : ℕ) (r : ℤ) : Set ℤ := {x | 2^k*x+r ∈ S}

structure Tile where
  S : Set ℤ
  e : Preference
  finite : S.Finite
  ready : ∀ k r, 0 ≤ r → r < (2:ℤ)^k → Both (fibre S k r) →
    Root (fibre S k r) (e k r % 2)

namespace Tile

variable {F S : Tile} {f n m t u a b X Y : ℤ}

def Covers (T : Tile) (n m : ℤ) : Prop := ∀ x, -n ≤ x → x < m → x ∈ T.S
def Neg (T : Tile) (X : ℤ) : Prop := ∀ x ∈ T.S, -X ≤ x
def Pos (T : Tile) (Y : ℤ) : Prop := ∀ x ∈ T.S, x < Y

theorem upper (T : Tile) : ∃ Y, T.Pos Y := by
  obtain ⟨M,hM⟩ := Ray.finite_bound T.finite
  exact ⟨(M:ℤ)+1,fun x hx => by have := hM x hx; omega⟩

theorem lower (T : Tile) : ∃ X, 0 ≤ X ∧ T.Neg X := by
  obtain ⟨M,hM⟩ := Ray.finite_bound T.finite
  exact ⟨M, by omega, fun x hx => by have := hM x hx; omega⟩

/-- Unmixed leaves can be whole intervals, with either sign. -/
def leaf (n m : ℤ) (h : n = 0 ∨ m = 0) : Tile where
  S := Set.Ico (-n) m
  e := fun _ _ => 0
  finite := Set.finite_Ico _ _
  ready := by
    rintro k r hr hu ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩
    change -n ≤ 2^k*x+r ∧ 2^k*x+r < m at hx
    change -n ≤ 2^k*y+r ∧ 2^k*y+r < m at hy
    have H := mul_le_mul_of_nonneg_left (show x ≤ -1 by omega)
      (by positivity : 0 ≤ (2:ℤ)^k)
    rw [mul_neg_one] at H
    have := mul_nonneg (by positivity : 0 ≤ (2:ℤ)^k) hy'
    omega

theorem leaf_all (n m : ℤ) (h : n = 0 ∨ m = 0) :
    (leaf n m h).Covers n m ∧ (leaf n m h).Neg n ∧ (leaf n m h).Pos m :=
  ⟨fun _ hl hr => ⟨hl,hr⟩, fun _ hx => hx.1, fun _ hx => hx.2⟩

def paint (f : ℤ) (F S : Tile) : Preference
  | 0, _ => f
  | k+1, r => if r%2 = f then F.e k (r/2) else S.e k (r/2)

def union (f : ℤ) (F S : Tile) : Set ℤ :=
  (fun x => 2*x+f) '' F.S ∪ (fun x => 2*x+(1-f)) '' S.S

theorem left (_hf : f = 0 ∨ f = 1) (F S : Tile) (x : ℤ) :
    2*x+f ∈ union f F S ↔ x ∈ F.S := by
  constructor
  · rintro (⟨y,hy,he⟩ | ⟨y,hy,he⟩) <;> dsimp only at he
    · rwa [show x = y by omega]
    · omega
  · exact fun hx => .inl ⟨x,hx,rfl⟩

theorem right (_hf : f = 0 ∨ f = 1) (F S : Tile) (x : ℤ) :
    2*x+(1-f) ∈ union f F S ↔ x ∈ S.S := by
  constructor
  · rintro (⟨y,hy,he⟩ | ⟨y,hy,he⟩) <;> dsimp only at he
    · omega
    · rwa [show x = y by omega]
  · exact fun hx => .inr ⟨x,hx,rfl⟩

/-- The two inequalities pay for all three clauses. The cross allowance
is needed only if some slow nonnegative point can occur. -/
theorem joinRoot (hf : f = 0 ∨ f = 1) (hX : 0 ≤ X)
    (hp : F.Covers t b) (hn : F.Neg X) (hs : S.Covers a u) (hy : S.Pos Y)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (ha : 2*X-2*f ≤ a)
    (hb : 0 < Y → 2*Y-2*f+X ≤ b) :
    Root (union f F S) f := by
  have lf (x : ℤ) (hx : x%2 = f) : x ∈ union f F S ↔ x/2 ∈ F.S := by
    have H := left hf F S (x/2)
    rwa [show 2*(x/2)+f = x by omega] at H
  have rg (x : ℤ) (hx : x%2 ≠ f) : x ∈ union f F S ↔ x/2 ∈ S.S := by
    have H := right hf F S (x/2)
    rwa [show 2*(x/2)+(1-f) = x by omega] at H
  constructor
  · intro x y hx hy' h₀ hlt h
    have H := hy _ ((rg y hy').mp h)
    have := hb (by omega)
    exact ⟨(lf x hx).mpr (hp _ (by omega) (by omega)),
      (lf _ (by omega)).mpr (hp _ (by omega) (by omega))⟩
  · intro x y hx hy' h₀ hlt h
    have H := hn _ ((lf x hx).mp h)
    exact ⟨(rg y hy').mpr (hs _ (by omega) (by omega)),
      (rg _ (by omega)).mpr (hs _ (by omega) (by omega))⟩
  · intro x y hx hy' hl hr he hg
    have H := hy _ ((rg y hy').mp hg)
    have D := hn _ ((lf x hx).mp he)
    have := hb (by omega)
    exact (lf _ (by omega)).mpr (hp _ (by omega) (by omega))

def join (hf : f = 0 ∨ f = 1) (F S : Tile) (h : Root (union f F S) f) : Tile where
  S := union f F S
  e := paint f F S
  finite := (F.finite.image _).union (S.finite.image _)
  ready := by
    intro k r hr hu
    cases k with
    | zero =>
      have hr' : r = 0 := by rw [pow_zero] at hu; omega
      subst r
      have he : fibre (union f F S) 0 0 = union f F S := by
        ext x
        simp [fibre]
      rw [he, paint, show f%2 = f by omega]
      exact fun _ => h
    | succ k =>
      rw [pow_succ] at hu
      rw [paint]
      split
      next he =>
        have hg : fibre (union f F S) (k+1) r = fibre F.S k (r/2) := by
          ext x
          change 2^(k+1)*x+r ∈ union f F S ↔ 2^k*x+r/2 ∈ F.S
          rw [← left hf F S, pow_succ]
          have : 2^k*2*x+r = 2*(2^k*x+r/2)+f := by
            rw [show (2:ℤ)^k*2*x = 2*(2^k*x) by ring]
            omega
          rw [this]
        rw [hg]
        exact F.ready k _ (by omega) (by omega)
      next he =>
        have hg : fibre (union f F S) (k+1) r = fibre S.S k (r/2) := by
          ext x
          change 2^(k+1)*x+r ∈ union f F S ↔ 2^k*x+r/2 ∈ S.S
          rw [← right hf F S, pow_succ]
          have : 2^k*2*x+r = 2*(2^k*x+r/2)+(1-f) := by
            rw [show (2:ℤ)^k*2*x = 2*(2^k*x) by ring]
            omega
          rw [this]
        rw [hg]
        exact S.ready k _ (by omega) (by omega)

theorem covered (hf : f = 0 ∨ f = 1) (root : Root (union f F S) f)
    (hp : F.Covers t b) (hs : S.Covers a u)
    (ht : (n+f)/2 ≤ t) (hu : (m+f)/2 ≤ u)
    (ha : (n+1-f)/2 ≤ a) (hb : (m+1-f)/2 ≤ b) :
    (join hf F S root).Covers n m := by
  intro x hl hr
  change x ∈ union f F S
  by_cases hx : x%2 = f
  · exact .inl ⟨x/2,hp _ (by omega) (by omega),by dsimp only; omega⟩
  · exact .inr ⟨x/2,hs _ (by omega) (by omega),by dsimp only; omega⟩

theorem bound (hf : f = 0 ∨ f = 1) (root : Root (union f F S) f)
    (hn : F.Neg X) (hs : S.Neg Y) {Z : ℤ}
    (h₁ : 2*X-f ≤ Z) (h₂ : 2*Y-1+f ≤ Z) :
    (join hf F S root).Neg Z := by
  rintro x (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩) <;> dsimp only
  · have := hn _ hy
    omega
  · have := hs _ hy
    omega

end Tile

end Erdos195.Switch
