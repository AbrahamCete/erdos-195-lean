import Erdos195.CornerFrame
import Erdos195.Binary

/-!
# A short arm and an unordered outer wing

The temporal constraints concern only three half-open blocks:
W = [0,t), X = [-b,0), Y = [t,3t) with W before X before Y.
No comparison at all is imposed on [-2t,-b). We test fours inside
[-2t,3t), in both directions. The threshold is for a single parity
preference on the *last* block, not a binary-order hypothesis.
-/

namespace Erdos195.Arm

structure Frame (R : RelationZ) (t b : ℤ) : Prop extends Line R where
  first : ∀ a c, 0 ≤ a → a < t → -b ≤ c → c < 0 → R a c
  next : ∀ a c, -b ≤ a → a < 0 → t ≤ c → c < 3*t → R a c
  free : Corner.Safe R (-2*t) (3*t)

/-- All points of parity j before the other parity, within Y. -/
def Priority (R : RelationZ) (t j : ℤ) := ∀ c d,
  t ≤ c → c < 3*t → t ≤ d → d < 3*t → c%2 = j → d%2 ≠ j → R c d

/-- An inversion with the preferred point spatially first. -/
def Flip (R : RelationZ) (t j k c d : ℤ) :=
  t ≤ c ∧ c < d ∧ d < 3*t ∧ c%2 = j ∧ d%2 ≠ j ∧
  t-22*(k+1) ≤ 2*(d-c) ∧ R d c

/-- The first point of the preferred parity at or beyond t+2(1+j). -/
def gate (t j : ℤ) := t+2*(1+j)+(t-j)%2

/-- The first point of the other parity strictly above (2·gate−t)/3. -/
def threshold (t j : ℤ) :=
  let n := (2*gate t j-t)/3
  n+1+(n-j)%2

theorem gate_spec {t j : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 1) :
    t+2*(1+j) ≤ gate t j ∧ gate t j ≤ t+2*(1+j)+1 ∧ (gate t j)%2 = j := by
  unfold gate; omega

theorem threshold_spec (t j : ℤ) :
    2*gate t j-t < 3*threshold t j ∧ 3*threshold t j ≤ 2*gate t j-t+6 ∧
    (threshold t j)%2 ≠ j := by
  unfold threshold; dsimp; omega

theorem reaches_iff {t j b : ℤ} (hj : 0 ≤ j) (hj' : j ≤ 1) :
    threshold t j ≤ b ↔ ∃ u ≤ b, u%2 ≠ j ∧ 2*gate t j-t < 3*u := by
  obtain ⟨hl,hh,hp⟩ := threshold_spec t j
  exact ⟨fun h => ⟨_,h,hp,hl⟩,by rintro ⟨u,hu,hu',hu''⟩; omega⟩

/-- Six candidate pairs: each is a continuation of its displayed head. -/
def head (e v u z w : ℤ) : Fin 6 → ℤ × ℤ
  | 0 => (-v,-e)
  | 1 => (z,u+2*z)
  | 2 => (-(2*v-z),-u)
  | 3 => (-(2*v-w),-u)
  | 4 => (z-2*e,4*z-2*w-3*e)
  | 5 => (w-2*e,2*z-3*e)

def tail (p : ℤ × ℤ) : ℤ × ℤ := (2*p.2-p.1,3*p.2-2*p.1)

structure Shape (t b k e v u z w : ℤ) : Prop where
  size : 180*(k+1) ≤ t
  slack : 0 ≤ k
  heel : 1 ≤ e
  heel' : e ≤ 2+2*k
  gate : t+2*e ≤ v
  gate' : v ≤ t+5+10*k
  right : 2*v-t < 3*u
  right' : 3*u ≤ 2*v-t+6+4*k
  fit : u ≤ b
  align : z = v-2*u
  near : 2*w ≤ z
  near' : z ≤ 2*w+3+2*k
  top : 4*z-2*w-3*e < t

structure Phase (j e v u w : ℤ) : Prop where
  heel : e%2 ≠ j
  gate : v%2 = j
  arm : u%2 ≠ j
  half : w%2 = j

variable {R : RelationZ} {t b k j e v u z w : ℤ}

private theorem back (h : Frame R t b) {a c : ℤ}
    (hb : 0 < b) (ha : -2*t ≤ a) (hac : a < c)
    (hc : -b ≤ c) (hc' : c < t) (hx : t ≤ 2*c-a) (hy : 3*c-2*a < 3*t)
    (r : R (2*c-a) (3*c-2*a)) : R c a := by
  apply (h.total hac.ne').resolve_right
  intro l
  have P : R c (2*c-a) := by
    by_cases q : c < 0
    · exact h.next _ _ hc q hx (by omega)
    · exact h.trans (h.first _ (-1) (by omega) hc' (by omega) (by omega))
        (h.next _ _ (by omega) (by omega) hx (by omega))
  exact h.free a c (2*c-a) (3*c-2*a) ha (by omega) (by omega) hy
    rfl (by omega) l P r

private theorem turn (h : Frame R t b) {y : ℤ}
    (he : 0 < e) (hu : u ≤ b)
    (hy : 2*e ≤ y) (hy' : y ≤ u) (hv : u < v)
    (hv' : 2*v-y ≤ 2*t) (hl : 0 ≤ v-2*y) (hh : v-2*y < t)
    (ht : 2*y-3*e < t)
    (h₁ : R (-e) (-v)) (h₂ : R (-v) (-u)) (h₃ : R (-u) (-(2*v-y))) :
    R (y-2*e) (2*y-3*e) := by
  have h₄ : R (-v) (-y) := by
    apply (h.total (by omega : -v ≠ -y)).resolve_right
    intro hn
    exact h.free (v-2*y) (-y) (-v) (-(2*v-y))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (h.first _ _ hl hh (by omega) (by omega)) hn (h.trans h₂ h₃)
  apply (h.total (by omega : y-2*e ≠ 2*y-3*e)).resolve_right
  intro hn
  exact h.free (2*y-3*e) (y-2*e) (-e) (-y)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hn (h.first _ _ (by omega) (by omega) (by omega) (by omega)) (h.trans h₁ h₄)

/-- Twelve four-term progressions and transitivity suffice. -/
theorem Frame.collision (h : Frame R t b) (d : Shape t b k e v u z w)
    (r : ∀ i, R (tail (head e v u z w i)).1 (tail (head e v u z w i)).2) : False := by
  obtain ⟨ht,hk,he,he',hv,hv',hu,hu',hb,hz,hw,hw',ha⟩ := d
  have H : 0 < b := by omega
  have h₀ : R (-e) (-v) :=
    back h H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (r 0)
  have h₁ : R (u+2*z) z :=
    back h H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (r 1)
  have send : R (-v) (-u) := by
    apply (h.total (by omega : -v ≠ -u)).resolve_right
    intro hn
    exact h.free (u+2*z) z (-u) (-v)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      h₁ (h.first _ _ (by omega) (by omega) (by omega) (by omega)) hn
  have h₂ : R (-u) (-(2*v-z)) :=
    back h H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (r 2)
  have h₃ : R (-u) (-(2*v-w)) :=
    back h H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (r 3)
  have turn₁ := turn h (by omega : 0 < e) hb (by omega : 2*e ≤ z)
    (by omega) (by omega : u < v) (by omega) (by omega) (by omega) (by omega) h₀ send h₂
  have turn₂ := turn h (by omega : 0 < e) hb (by omega : 2*e ≤ w)
    (by omega) (by omega : u < v) (by omega) (by omega) (by omega) (by omega) h₀ send h₃
  have h₄ : R (4*z-2*w-3*e) (z-2*e) :=
    back h H (by omega) (by omega) (by omega) ha (by omega) (by omega) (r 4)
  have h₅ : R (2*z-3*e) (w-2*e) :=
    back h H (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (r 5)
  exact h.free (4*z-2*w-3*e) (2*z-3*e) (2*w-3*e) (4*w-2*z-3*e)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (h.trans h₄ turn₁) (h.trans h₅ turn₂) (h.first _ _ (by omega) (by omega) (by omega) (by omega))

theorem Shape.positions (d : Shape t b k e v u z w) (a : Phase j e v u w) (i : Fin 6) :
    let p := tail (head e v u z w i)
    t ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < 3*t ∧ p.1%2 = j ∧ p.2%2 ≠ j ∧
      t-22*(k+1) ≤ 2*(p.2-p.1) := by
  obtain ⟨ht,hk,he,he',hv,hv',hu,hu',hb,hz,hw,hw',ha⟩ := d
  have par : (head e v u z w i).1%2 = j ∧ (head e v u z w i).2%2 ≠ j := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := a
    clear * - h₁ h₂ h₃ h₄ hz i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5)
      with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [head] <;> omega
  have pq (x y : ℤ) (hx : x%2 = j) (hy : y%2 ≠ j) :
      (2*y-x)%2 = j ∧ (3*y-2*x)%2 ≠ j := by clear * - hx hy; omega
  have heq := pq _ _ par.1 par.2
  refine ⟨?_,?_,?_,heq.1,heq.2,?_⟩
  all_goals clear par heq pq a
  all_goals
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5)
      with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [tail,head] <;> omega

theorem Frame.reverse (h : Frame R t b) (d : Shape t b k e v u z w)
    (a : Phase j e v u w) :
    ∃ i, Flip R t j k (tail (head e v u z w i)).1 (tail (head e v u z w i)).2 := by
  by_contra! hn
  apply h.collision d
  intro i
  obtain ⟨l,m,r,p,q,u'⟩ := d.positions a i
  exact (h.total m.ne).resolve_right (fun hr => hn i ⟨l,m,r,p,q,u',hr⟩)

end Erdos195.Arm
