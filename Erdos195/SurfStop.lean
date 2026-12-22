import Erdos195.SurfSplit

/-! # Stopping a whole cylinder, including all its descendants -/

namespace Erdos195.Surf
open Erdos195.Span Finset Filter

structure Stop where
  mark : ℕ → ℤ → Prop
  tile : ∀ i, Period (mark i) i
  grow : ∀ {i j x}, i ≤ j → mark i x → mark j x

namespace Stop

noncomputable def share (Z : Stop) (i : ℕ) := frac i (Z.mark i)
noncomputable def size (Z : Stop) : ℝ := ⨆ i, Z.share i
def part (Z : Stop) (k : ℕ) (r : ℤ) : Stop where
  mark i x := Z.mark (k+i) (2^k*x+r)
  tile i := by
    rintro x y ⟨t,ht⟩
    exact Z.tile _ ⟨t,by rw [pow_add,mul_assoc,←ht];ring⟩
  grow h := Z.grow (Nat.add_le_add_left h k)

def pull (Z : Stop) (s f : ℤ) : Stop where
  mark i x := Z.mark i (s+f*x)
  tile i := by
    rintro x y ⟨t,ht⟩
    exact Z.tile _ ⟨f*t,by rw [mul_left_comm,←ht];ring⟩
  grow h := Z.grow h

def flip (Z : Stop) := Z.pull 0 (-1)

variable {Z : Stop} {k i j : ℕ} {a b d m r s x : ℤ}

@[simp] theorem part_mark (Z : Stop) (k : ℕ) (r : ℤ) (i : ℕ) (x : ℤ) :
    (Z.part k r).mark i x ↔ Z.mark (k+i) (2^k*x+r) := Iff.rfl

@[simp] theorem pull_mark (Z : Stop) (s f : ℤ) (i : ℕ) (x : ℤ) :
    (Z.pull s f).mark i x ↔ Z.mark i (s+f*x) := Iff.rfl

@[simp] theorem flip_mark (Z : Stop) (i : ℕ) (x : ℤ) :
    Z.flip.mark i x ↔ Z.mark i (-x) := by simp [flip]

theorem share_pos (Z : Stop) (i : ℕ) : 0 ≤ Z.share i := frac_nonneg _ _
theorem share_le (Z : Stop) (i : ℕ) : Z.share i ≤ 1 := frac_le _ _

theorem mono (Z : Stop) : Monotone Z.share := by
  intro i j h
  unfold share
  rw [←Period.repeat (Z.tile i) h]
  exact frac_mono fun _ _ => Z.grow h

theorem tend (Z : Stop) : Tendsto Z.share atTop (nhds Z.size) :=
  tendsto_atTop_ciSup Z.mono ⟨1,by rintro _ ⟨j,rfl⟩; exact Z.share_le j⟩

theorem share_size (Z : Stop) (i : ℕ) : Z.share i ≤ Z.size :=
  le_ciSup (f := Z.share) ⟨1,by rintro _ ⟨j,rfl⟩; exact Z.share_le j⟩ i

theorem size_le (Z : Stop) : Z.size ≤ 1 :=
  ciSup_le Z.share_le

theorem size_nonneg (Z : Stop) : 0 ≤ Z.size := (Z.share_pos 0).trans (Z.share_size 0)

theorem split (Z : Stop) (k i : ℕ) :
    avg k (fun x => (Z.part k x).share i) = Z.share (k+i) := by
  unfold share
  rw [frac_split]
  congr 1
  funext x;congr 1
  funext y
  rw [propext (part_mark Z k x i y),add_comm x]

@[simp] theorem part_zero (Z : Stop) : Z.part 0 0 = Z := by
  cases Z
  simp [part]

theorem part_more (Z : Stop) (k : ℕ) (r : ℤ) (i : ℕ) (x : ℤ) :
    (Z.part k r).part i x = Z.part (k+i) (2^k*x+r) := by
  have hh (A B : Stop) (h : ∀ j y, A.mark j y = B.mark j y) : A = B := by
    cases A;cases B;congr;exact funext fun j => funext (h j)
  apply hh
  intro j y
  simp only [part_mark,Nat.add_assoc,pow_add]
  ring_nf

theorem shift (Z : Stop) (r : ℤ) (i : ℕ) :
    (Z.pull r 1).share i = Z.share i := by
  rw [share,share,← Period.shift (Z.tile i) r]
  congr 1;funext x;rw [propext (pull_mark _ _ _ _ _),one_mul]

theorem share_flip (Z : Stop) (i : ℕ) : Z.flip.share i = Z.share i := by
  rw [share,share,← Period.neg (Z.tile i)]
  congr 1;funext x;exact propext (flip_mark _ _ _)

end Stop

end Erdos195.Surf
