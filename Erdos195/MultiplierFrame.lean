import Erdos195.FC

/-!
# Multiplicative self-similarities of an affine lattice

The integer s labels the multiplier 6s+1. Composition is the law
s ⋆ t = s + (6s+1)t. In particular we may work on *one* lattice:
neither a symmetry between two half-lines nor a choice of their merge
is required. Each positive integer prime to 6 is the absolute value
of precisely one such multiplier.
-/

namespace Erdos195.Multiplier

def act (s t : ℤ) := s + (6*s+1)*t

def size (s : ℤ) := (6*s+1).natAbs

def unit (a : ℕ) : Prop := a % 6 = 1 ∨ a % 6 = 5

def index (a : ℕ) : ℤ := if a % 6 = 1 then (a:ℤ)/6 else -(((a:ℤ)+1)/6)

@[simp] theorem act_zero (s : ℤ) : act s 0 = s := by simp [act]
@[simp] theorem zero_act (s : ℤ) : act 0 s = s := by simp [act]

theorem act_assoc (r s t : ℤ) : act (act r s) t = act r (act s t) := by
  unfold act; ring

theorem act_comm (s t : ℤ) : act s t = act t s := by
  unfold act; ring

theorem size_act (s t : ℤ) : size (act s t) = size s * size t := by
  unfold size act
  rw [show 6*(s+(6*s+1)*t)+1 = (6*s+1)*(6*t+1) by ring,Int.natAbs_mul]

theorem unit_size (s : ℤ) : unit (size s) := by
  unfold unit size; omega

theorem size_pos (s : ℤ) : 0 < size s := by unfold size; omega

@[simp] theorem index_size (s : ℤ) : index (size s) = s := by
  unfold index size; split <;> omega

theorem size_index {a : ℕ} (ha : unit a) : size (index a) = a := by
  unfold unit at ha
  unfold size index
  split <;> omega

theorem unit_factor {a b : ℕ} (h : unit (a*b)) : unit a ∧ unit b := by
  unfold unit at *
  rw [Nat.mul_mod] at h
  have ha := Nat.mod_lt a (by decide : 0 < 6)
  have hb := Nat.mod_lt b (by decide : 0 < 6)
  generalize a % 6 = r at *
  generalize b % 6 = s at *
  exact (show ∀ i < 6, ∀ j < 6, i * j % 6 = 1 ∨ i * j % 6 = 5 →
    (i = 1 ∨ i = 5) ∧ (j = 1 ∨ j = 5) by decide) r ha s hb h

theorem act_inj (s : ℤ) : Function.Injective (act s) := by
  intro t u he
  unfold act at he
  exact mul_left_cancel₀ (show 6*s+1 ≠ 0 by omega) (add_left_cancel he)

/-- A finite window including its origin, with 0 ranked first. -/
structure Window (B : ℕ) (p : ℤ → ℕ) : Prop where
  inj : ∀ i j, size i ≤ B → size j ≤ B → p i = p j → i = j
  first : ∀ i, size i ≤ B → p 0 ≤ p i
  clean : ∀ i j, size i ≤ B → size j ≤ B → size (2*j-i) ≤ B → size (3*j-2*i) ≤ B →
    p i < p j → p j < p (2*j-i) → p (2*j-i) < p (3*j-2*i) → False

/-- Only test a map when the two image points are in the window. -/
def Preserves (B K : ℕ) (p : ℤ → ℕ) : Prop :=
  ∀ s i j, size s ≤ K → size (act s i) ≤ B → size (act s j) ≤ B →
    p i ≤ p j → p (act s i) ≤ p (act s j)

/- The next few finite predicates are computational interfaces to the
certificate. All checks on input clauses reduce by definitional equality. -/

def inside (B a : ℕ) : Bool :=
  decide (a ≤ B) && (a % 6 == 1 || a % 6 == 5)

def place (B a : ℕ) := if a % 6 == 1 then B+a else B-a

def triangle (B K a b c : ℕ) : Bool :=
  inside B a && inside B b && inside B c && (a != b) &&
    decide (a.gcd b ≤ K) && decide (b.gcd c ≤ K) && decide (c.gcd a ≤ K)

def progression (B K a b c d : ℕ) : Bool :=
  inside B a && inside B b && inside B c && inside B d && (a != b) &&
    decide (a.gcd b ≤ K) && decide (b.gcd c ≤ K) && decide (c.gcd d ≤ K) &&
    (place B a + place B c == 2 * place B b) && (place B b + place B d == 2 * place B c)

/-- Cancel the common factor before comparing the two points. -/
def edge (R : ℕ → ℕ → Prop) (a b : ℕ) := R (a / a.gcd b) (b / a.gcd b)

structure Frame (B K : ℕ) where
  R : ℕ → ℕ → Prop
  rev : ∀ a b, (R a b → False) → R b a
  one : ∀ a, inside B a = true → R 1 a
  cycle : ∀ a b c, triangle B K a b c = true →
    edge R a b → edge R b c → edge R c a → False
  four : ∀ a b c d, progression B K a b c d = true →
    edge R a b → edge R b c → edge R c d → False

variable {B K a b : ℕ} {p : ℤ → ℕ}

theorem inside_iff : inside B a = true ↔ a ≤ B ∧ unit a := by
  simp [inside, unit]

theorem place_eq (ha : inside B a = true) :
    (place B a : ℤ) = (B:ℤ)+6*index a+1 := by
  obtain ⟨hl,hu⟩ := inside_iff.mp ha
  unfold unit at hu
  simp only [place, beq_iff_eq, index]
  split <;> omega

theorem index_ne (ha : inside B a = true) (hb : inside B b = true) (hne : a ≠ b) :
    index a ≠ index b := by
  intro he
  apply hne
  rw [← size_index (inside_iff.mp ha).2, he, size_index (inside_iff.mp hb).2]

theorem fits (ha : inside B a = true) : size (index a) ≤ B := by
  rw [size_index (inside_iff.mp ha).2]
  exact (inside_iff.mp ha).1

theorem index_mul {x y : ℕ} (h : unit (x*y)) : index (x*y) = act (index x) (index y) := by
  obtain ⟨hx,hy⟩ := unit_factor h
  have he := size_act (index x) (index y)
  rw [size_index hx,size_index hy] at he
  rw [← he,index_size]

theorem lift_edge (hm : Preserves B K p) (ha : inside B a = true) (hb : inside B b = true)
    (hg : a.gcd b ≤ K) (h : edge (fun i j => p (index i) ≤ p (index j)) a b) :
    p (index a) ≤ p (index b) := by
  have ea := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have eb := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ua : unit (a.gcd b * (a / a.gcd b)) := by rw [ea]; exact (inside_iff.mp ha).2
  have ub : unit (a.gcd b * (b / a.gcd b)) := by rw [eb]; exact (inside_iff.mp hb).2
  have hma := (index_mul ua).symm.trans (congrArg index ea)
  have hmb := (index_mul ub).symm.trans (congrArg index eb)
  have he := hm (index (a.gcd b)) (index (a / a.gcd b)) (index (b / a.gcd b))
    (by rwa [size_index (unit_factor ua).1]) (by rw [hma]; exact fits ha)
    (by rw [hmb]; exact fits hb) h
  rwa [hma,hmb] at he

theorem Window.lt (w : Window B p) {i j : ℤ} (hi : size i ≤ B) (hj : size j ≤ B)
    (hn : i ≠ j) (hle : p i ≤ p j) : p i < p j :=
  lt_of_le_of_ne hle fun he => hn (w.inj i j hi hj he)

/-- From an actual order to the abstract rules used for the finite contradiction. -/
def Window.frame (w : Window B p) (hm : Preserves B K p) : Frame B K where
  R a b := p (index a) ≤ p (index b)
  rev _ _ h := le_of_not_ge h
  one a ha := by
    rw [show index 1 = 0 by decide]
    exact w.first _ (fits ha)
  cycle a b c ht ha hb hc := by
    simp only [triangle,Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨ia,ib⟩,ic⟩,hne⟩,ab⟩,bc⟩,ca⟩ := ht
    have h₁ := w.lt (fits ia) (fits ib) (index_ne ia ib hne) (lift_edge hm ia ib ab ha)
    exact not_lt_of_ge ((lift_edge hm ib ic bc hb).trans (lift_edge hm ic ia ca hc)) h₁
  four a b c d ht ha hb hc := by
    simp only [progression,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ia,ib⟩,ic⟩,id⟩,hne⟩,ab⟩,bc⟩,cd⟩,eq₁⟩,eq₂⟩ := ht
    have hn := index_ne ia ib hne
    have hpa := place_eq ia
    have hpb := place_eq ib
    have hpc := place_eq ic
    have hpd := place_eq id
    have ec : 2*index b-index a = index c := by omega
    have ed : 3*index b-2*index a = index d := by omega
    have h₁ := w.lt (fits ia) (fits ib) hn (lift_edge hm ia ib ab ha)
    have h₂ := w.lt (fits ib) (fits ic) (by omega) (lift_edge hm ib ic bc hb)
    have h₃ := w.lt (fits ic) (fits id) (by omega) (lift_edge hm ic id cd hc)
    exact w.clean _ _ (fits ia) (fits ib) (by rw [ec]; exact fits ic)
      (by rw [ed]; exact fits id) h₁ (by rwa [ec]) (by rwa [ec,ed])

end Erdos195.Multiplier
