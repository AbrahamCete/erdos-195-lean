import Erdos195.RunWave

/-!
# A cell going against its prescribed orientation

Two spatial pairs cover all except one of the chronological thresholds
in the cell. On either side of the first vertex of each pair the allowed
number of alternations drops by one. No density theorem is needed.
-/

open Finset

namespace Erdos195.Runs

def Bound (p : Ranking) (k : ℕ) (D : ℤ) (B : ℕ) : Prop :=
  ∀ {a b : ℤ} {s : Bool} {M : Finset ℤ}, b-a ≤ D →
    Marked p a b s k M → #M ≤ B

def part (M : Finset ℤ) (l r : ℤ) : Finset ℤ :=
  M.filter fun w => l ≤ w ∧ w < r

theorem mem_part {w l r : ℤ} {M : Finset ℤ} :
    w ∈ part M l r ↔ w ∈ M ∧ l ≤ w ∧ w < r :=
  mem_filter

theorem cover {M A B : Finset ℤ} {x : ℤ}
    (h : ∀ w ∈ M, w ∈ A ∨ w ∈ B ∨ w = x) : #M ≤ #A + #B + 1 := by
  have sub : M ⊆ A ∪ B ∪ {x} := by
    intro w hw
    simp only [mem_union,mem_singleton]
    exact or_assoc.mpr (h w hw)
  have := card_union_le (A ∪ B) {x}
  rw [card_singleton] at this
  exact (card_le_card sub).trans (this.trans (Nat.add_le_add_right (card_union_le A B) 1))

variable {p : Ranking} {a b l r x y D : ℤ} {s : Bool} {k B : ℕ} {M : Finset ℤ}

private theorem two_sides (ih : Bound p k D B) (h : Marked p a b s (k+1) M)
    (hl : a ≤ l) (hr : r < b) (hw : r-l ≤ D)
    (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r)
    {A : Finset ℤ} (ha : ∀ w ∈ A, w ∈ part M l r ∧ Side p w s x ∧ Side p w (!s) y) :
    #A ≤ 2*B+1 := by
  have hL : Marked p l x s k (part A l x) := by
    intro w hw
    obtain ⟨hw,hw1,hw2⟩ := mem_part.mp hw
    obtain ⟨hz,hx',hy'⟩ := ha w hw
    have hc := (h w (mem_part.mp hz).1).2.2
    exact ⟨hw1,hw2,hc.before hx' hy' hxy (by omega) hl hx⟩
  have hR : Marked p (x+1) r (!s) k (part A (x+1) r) := by
    intro w hw
    obtain ⟨hw,hw1,hw2⟩ := mem_part.mp hw
    obtain ⟨hz,hx',_⟩ := ha w hw
    have hc := (h w (mem_part.mp hz).1).2.2
    exact ⟨hw1,hw2,hc.after hx' (by omega) (by omega) hr.le⟩
  have hh : #A ≤ #(part A l x) + #(part A (x+1) r) + 1 := by
    apply cover (x := x)
    intro w hw
    obtain ⟨_,hw1,hw2⟩ := mem_part.mp (ha w hw).1
    simp only [mem_part,hw,true_and]
    omega
  have := ih (by omega) hL
  have := ih (by omega) hR
  omega

/-- Among the three consecutive cells, either time orientation occurs
at the endpoints of at least one cell. This lemma pays for that cell. -/
theorem opposed (hp : Function.Injective p) (ih : Bound p k D B)
    (h : Marked p a b s (k+1) M)
    (hl : a ≤ l) (hr : r < b) (hw : r-l ≤ D) (hne : l < r)
    (ho : p l < p r ↔ s = true) : #(part M l r) ≤ 4*B+3 := by
  classical
  have hI : (Icc l r).Nonempty := ⟨l,mem_Icc.mpr ⟨le_rfl,hne.le⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image (Icc l r) p hI
  obtain ⟨v,hv,hmax⟩ := exists_max_image (Icc l r) p hI
  have hu' := mem_Icc.mp hu
  have hv' := mem_Icc.mp hv
  have ml := hmin l (mem_Icc.mpr (by omega))
  have mr := hmin r (mem_Icc.mpr (by omega))
  have xl := hmax l (mem_Icc.mpr (by omega))
  have xr := hmax r (mem_Icc.mpr (by omega))
  have tie : p l ≠ p r := hp.ne hne.ne
  let A (x y : ℤ) := (part M l r).filter (fun w => Side p w s x ∧ Side p w (!s) y)
  have aux (x y : ℤ) (hx : l ≤ x) (hxy : x < y) (hy : y ≤ r) :
      #(A x y) ≤ 2*B+1 :=
    two_sides ih h hl hr hw hx hxy hy (fun _ hw => mem_filter.mp hw)
  have between (w : ℤ) (hw : w ∈ part M l r) : p u ≤ p w ∧ (p w < p v ∨ w = v) := by
    have hz := mem_part.mp hw
    have hw' : w ∈ Icc l r := mem_Icc.mpr (by omega)
    exact ⟨hmin _ hw', (hmax _ hw').lt_or_eq.imp_right (fun e => hp e)⟩
  cases s
  · have hvr : v < r := by
      by_contra!
      have : v = r := by omega
      subst v
      simp only [Bool.false_eq_true,iff_false] at ho
      omega
    have hlu : l < u := by
      by_contra!
      have : u = l := by omega
      subst u
      simp only [Bool.false_eq_true,iff_false] at ho
      omega
    have h1 := aux v r hv'.1 hvr le_rfl
    have h2 := aux l u le_rfl hlu hu'.2
    have h3 : #(part M l r) ≤ #(A v r) + #(A l u) + 1 := by
      apply cover (x := v)
      intro w hw
      obtain ⟨hw1,hw2⟩ := between w hw
      simp only [A,mem_filter,hw,true_and,Side,Bool.false_eq_true,iff_false,
        Bool.not_false,iff_true] at *
      omega
    omega
  · have hur : u < r := by
      by_contra!
      have : u = r := by omega
      subst u
      simp only [iff_true] at ho
      omega
    have hlv : l < v := by
      by_contra!
      have : v = l := by omega
      subst v
      simp only [iff_true] at ho
      omega
    have h1 := aux u r hu'.1 hur le_rfl
    have h2 := aux l v le_rfl hlv hv'.2
    have h3 : #(part M l r) ≤ #(A u r) + #(A l v) + 1 := by
      apply cover (x := v)
      intro w hw
      obtain ⟨hw1,hw2⟩ := between w hw
      simp only [A,mem_filter,hw,true_and,Side,Bool.false_eq_true,iff_false,
        Bool.not_true,iff_true] at *
      omega
    omega

end Erdos195.Runs
