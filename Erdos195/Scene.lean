import Erdos195.Box
import Mathlib.Data.Int.ModEq

/-! # A dyadic view whose two radial tests have a sparse direction -/

namespace Erdos195.Torrent

def Gap (m : ℤ → ℕ) (out : Bool) (x y : ℤ) :=
  if out then 2*m x < m y else 2*m y < m x

def Edge (p : Ranking) (n : ℕ) (m : ℤ → ℕ) (f : ℤ) (out : Bool) (x y : ℤ) :=
  y%2 ≠ f ∧ Gap m out x y ∧ Exposed p n x y

def Rule (p : Ranking) (n k : ℕ) (m : ℤ → ℕ) :=
  ∀ d r, ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ ∀ out,
    ¬ Box k (Edge (zoom p d r) n (zoom m d r) f out)

structure Scene where
  p : Ranking
  n : ℕ
  k : ℕ
  m : ℤ → ℕ
  inj : Function.Injective p
  shut : Closed p n
  sparse : Rule p n k m
  third : ∀ a b, 2*m b ≤ m (2*b-a)+m a ∧ m (2*b-a) ≤ 2*m b+m a ∧
    m a ≤ m (2*b-a)+2*m b
  fourth : ∀ a b, 3*m b ≤ m (3*b-2*a)+2*m a ∧ 2*m a ≤ m (3*b-2*a)+3*m b

variable {p : Ranking} {n k d : ℕ} {u : ℤ → ℕ} {R : ℤ → Prop} {r j q : ℤ}

private theorem child_zoom (p : Ranking) (j r : ℤ) (d : ℕ) :
    zoom (child p j) d r = zoom p (d+1) (2*r+j) := by
  funext x
  unfold zoom child
  congr 1
  ring

theorem Rule.down (h : Rule p n k u) (j : ℤ) :
    Rule (child p j) n k (child u j) := by
  intro d r
  rw [child_zoom,child_zoom]
  exact h _ _

theorem Many.pull (h : Many n (fun x => R x ∧ x%(2*q) = (2*r+j)%(2*q))) :
    Many n (fun y => R (2*y+j) ∧ y%q = r%q) := by
  have back (x : ℤ) (hx : x%(2*q) = (2*r+j)%(2*q)) :
      2*((x-j)/2)+j = x ∧ ((x-j)/2)%q = r%q := by
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hx
    rw [mul_assoc] at hz
    have hy : (x-j)/2 = r-q*z := by omega
    exact ⟨by omega,by rw [hy,Int.sub_mul_emod_self_left]⟩
  apply h.map (fun x => (x-j)/2)
  · intro x y hx hy he
    have := (back x hx.2).1
    have := (back y hy.2).1
    omega
  · intro x hx
    exact ⟨by rw [(back x hx.2).1]; exact hx.1,(back x hx.2).2⟩

namespace Scene

abbrev P (v : Scene) := quota v.k
theorem pos (v : Scene) : 0 < v.P := quota_pos _

def down (v : Scene) (j : ℤ) : Scene where
  p := child v.p j
  n := v.n
  k := v.k
  m := child v.m j
  inj := child_inj v.inj _
  shut := by
    rw [show child v.p j = zoom v.p 1 j by funext x; simp [zoom,child]]
    exact v.shut.zoom _ _
  sparse := v.sparse.down j
  third a b := by
    unfold child
    rw [show 2*(2*b-a)+j = 2*(2*b+j)-(2*a+j) by omega]
    exact v.third _ _
  fourth a b := by
    unfold child
    rw [show 2*(3*b-2*a)+j = 3*(2*b+j)-2*(2*a+j) by omega]
    exact v.fourth _ _

structure Fast (v : Scene) (f : ℤ) : Prop where
  lo : 0 ≤ f
  hi : f < 2
  clear : ∀ out, ¬ Box v.k (Edge v.p v.n v.m f out)

theorem fast (v : Scene) : ∃ f, v.Fast f := by
  have hs := v.sparse 0 0
  have hz (q : Ranking) : zoom q 0 0 = q := by funext x; simp [zoom]
  rw [hz,hz] at hs
  obtain ⟨f,hf,hf',h⟩ := hs
  exact ⟨f,hf,hf',h⟩

variable {v : Scene} {f a b : ℤ} {t T L H : ℕ}

theorem Fast.bit (hf : v.Fast f) : f = 0 ∨ f = 1 := by
  have := hf.lo
  have := hf.hi
  omega

theorem resolve {out : Bool} (gap : Gap v.m out a b) (ha : a%2 = f) (hb : b%2 ≠ f)
    (ht : v.p a < v.p b) (hn : v.p b < v.n) (he : ¬ Edge v.p v.n v.m f out a b) :
    v.p (2*b-a) < v.p b ∨ v.p (3*b-2*a) < v.n := by
  by_contra! h
  have hbc : v.p b < v.p (2*b-a) := lt_of_le_of_ne h.1 (v.inj.ne (by omega))
  exact he ⟨hb,gap,by omega,ht,hn,le_of_not_gt
    (fun hc => h.2.not_gt ((v.shut _ _ ht hbc hc).trans hc)),h.2⟩

def Low (v : Scene) (t T : ℕ) (x : ℤ) := v.p x < t ∧ v.m x ≤ T

def Net (v : Scene) (t T : ℕ) (q : ℤ) :=
  ∀ r : ℤ, Many (65536*v.P) (fun x => v.Low t T x ∧ x%q = r%q)

def High (v : Scene) (H : ℕ) (x : ℤ) := v.p x < v.n ∧ H ≤ v.m x

def Rich (v : Scene) (H : ℕ) (q : ℤ) :=
  ∀ r : ℤ, Many (1024*v.P) (fun x => v.High H x ∧ x%q = r%q)

def OldSlow (v : Scene) (f x : ℤ) := x%2 ≠ f ∧ v.p x < v.n

/-- At most P large points fall before the time threshold. -/
def Late (v : Scene) (t L : ℕ) := Few v.P (fun x => L ≤ v.m x ∧ v.p x < t)

theorem Net.down (h : v.Net t T (2*q)) (j : ℤ) : (v.down j).Net t T q :=
  fun r => (h (2*r+j)).pull

theorem Rich.down (h : v.Rich H (2*q)) (j : ℤ) : (v.down j).Rich H q :=
  fun r => (h (2*r+j)).pull

theorem Late.down (h : v.Late t L) (j : ℤ) : (v.down j).Late t L :=
  h.preimage (fun x => 2*x+j) (by intro x y he; dsimp at he; omega)

structure Peak (v : Scene) (f : ℤ) (L : ℕ) : Prop where
  crowd : Many (128*v.P) (fun x => v.OldSlow f x ∧ L ≤ v.m x)
  cap : Few (128*v.P) (fun x => v.OldSlow f x ∧ L < v.m x)

theorem peak_of_rich (hf : v.Fast f) (h : v.Rich H 2) :
    ∃ L ≥ H, v.Peak f L := by
  have := hf.bit
  have hh : Many (128*v.P) (fun x => v.OldSlow f x ∧ H ≤ v.m x) := by
    have hh := h (1-f)
    exact (hh.weaken (by omega)).mono (fun x hx =>
      ⟨⟨by omega,hx.1.1⟩,hx.1.2⟩)
  obtain ⟨L,hL,h₁,h₂⟩ := hh.peak ((finite_pre v.inj v.n).subset
    (fun _ hx => hx.2)) (by have := v.pos; omega)
  exact ⟨L,hL,h₁,h₂⟩

/-- A reserve of candidate centres in one fixed low word. -/
def Core (v : Scene) (f : ℤ) (t L : ℕ) (r : ℤ) (b : ℤ) :=
  v.OldSlow f b ∧ L ≤ v.m b ∧ t ≤ v.p b ∧ b%32 = r%32

theorem Peak.late (hh : v.Peak f L) (hl : v.Late t H) (hH : H ≤ L) :
    ∃ r, Many (2*v.P) (v.Core f t L r) := by
  have := v.pos
  have he : Many (64*v.P) (fun b => v.OldSlow f b ∧ L ≤ v.m b ∧ t ≤ v.p b) :=
    hh.crowd.drop hl (by omega) (by intro b hb h; exact ⟨hb.1,hb.2,by omega⟩)
  obtain ⟨r,hr⟩ := he.slice (m := 2*v.P) (by omega) (by omega)
  exact ⟨r,hr.mono (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩)⟩

end Scene
end Erdos195.Torrent
