import Erdos195.TideProfile
import Erdos195.BeaconTriple

/-! # A common dyadic step, a common direction and disjoint vertices -/

namespace Erdos195.Tide

open Finset Beacon Chord

def RayFree (p : Ranking) := ∀ a b : ℤ, 0 ≤ a → 0 ≤ 3*b-2*a →
  p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

variable {p : Ranking} {x y d : ℤ} {k n : ℕ}

theorem RayFree.sealed (h : RayFree p) (k : ℕ) : (octave p (2^k)).Sealed := by
  rintro a b ⟨hl,_⟩ ⟨hu,_⟩
  simp only [octave] at hl hu
  exact h a b ((Int.natCast_nonneg _).trans hl) ((Int.natCast_nonneg _).trans hu)

def Asc (p : Ranking) (x d : ℤ) := p x < p (x+d) ∧ p (x+d) < p (x+2*d)

def Desc (p : Ranking) (x d : ℤ) := p (x+2*d) < p (x+d) ∧ p (x+d) < p x

def Mono (p : Ranking) (d : ℤ) (E : Finset ℤ) :=
  (∀ x ∈ E, Asc p x d) ∨ ∀ x ∈ E, Desc p x d

/-- For starts in spatial order these are the only two possible
overlaps of their three-point sets. -/
def DisjointAt (d : ℤ) (E : Finset ℤ) := ∀ x ∈ E, ∀ y ∈ E, x < y →
  y ≠ x+d ∧ y ≠ x+2*d

private theorem next (h : RayFree p) (hx : 0 ≤ x) (hd : 0 < d)
    (ht : Asc p x d ∧ p (x+2*d) < p (x+3*d) ∨ Desc p x d ∧ p (x+3*d) < p (x+2*d)) :
    False := by
  rcases ht with ⟨⟨ha,hb⟩,hc⟩|⟨⟨ha,hb⟩,hc⟩
  · have hh := h x (x+d) hx (by omega) ha
    rw [show 2*(x+d)-x=x+2*d by ring,show 3*(x+d)-2*x=x+3*d by ring] at hh
    exact hh hb hc
  · have hh := h (x+3*d) (x+2*d) (by omega) (by omega) hc
    rw [show 2*(x+2*d)-(x+3*d)=x+d by ring,
      show 3*(x+2*d)-2*(x+3*d)=x by ring] at hh
    exact hh ha hb

theorem Mono.disjoint {E : Finset ℤ} (hm : Mono p d E) (h : RayFree p)
    (hd : 0 < d) (he : ∀ x ∈ E, 0 ≤ x) : DisjointAt d E := by
  intro x hx y hy _
  have hh := next h (he x hx) hd
  rcases hm with ha|ha
  · have ht := ha y hy
    constructor <;> intro eq <;> apply hh <;> left <;> refine ⟨ha x hx,?_⟩
    · simpa only [eq,show x+d+d=x+2*d by ring,show x+d+2*d=x+3*d by ring] using ht.2
    · simpa only [eq,show x+2*d+d=x+3*d by ring] using ht.1
  · have ht := ha y hy
    constructor <;> intro eq <;> apply hh <;> right <;> refine ⟨ha x hx,?_⟩
    · simpa only [eq,show x+d+d=x+2*d by ring,show x+d+2*d=x+3*d by ring] using ht.1
    · simpa only [eq,show x+2*d+d=x+3*d by ring] using ht.2

theorem select_turns (hp : Function.Injective p) (A : Finset ℤ)
    (ht : ∀ x ∈ A, Turn p d x) (hd : 0 < d) :
    ∃ E ⊆ A, Mono p d E ∧ A.card ≤ 2*E.card := by
  classical
  let P := Fast p d
  have hh := card_filter_add_card_filter_not (s := A) P
  by_cases h : A.card ≤ 2*(A.filter P).card
  · refine ⟨A.filter P,filter_subset _ _,Or.inl ?_,h⟩
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    have hg := (ht x hx).mp hf
    unfold Fast at hg
    rw [show x+d+d=x+2*d by omega] at hg
    exact ⟨hf,hg⟩
  · refine ⟨A.filter (fun x => ¬P x),filter_subset _ _,Or.inr ?_,by omega⟩
    intro x hx
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    have hg := mt (ht x hx).mpr hf
    have := hp.ne (by omega : x ≠ x+d)
    have := hp.ne (by omega : x+d ≠ x+2*d)
    unfold P Fast at hf
    unfold Fast at hg
    rw [show x+d+d=x+2*d by omega] at hg
    unfold Desc
    omega

theorem pack (hp : Function.Injective p) (h : RayFree p) (k : ℕ) (hn : 0 < n) :
    ∃ j < n, ∃ E : Finset ℤ, (∀ x ∈ E, (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k) ∧
      Mono p (2^j) E ∧ DisjointAt (2^j) E ∧ count p k n ≤ 2*n*E.card := by
  let w := octave p (2^k)
  let f (i : ℕ) := (w.starts (2^i)).card
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range n) f (nonempty_range_iff.mpr hn.ne')
  obtain ⟨E,he,hm,hc⟩ := select_turns hp (w.starts (2^j))
    (fun x hx => ((Board.mem _ _ _).mp hx).2) (by positivity : 0 < (2:ℤ)^j)
  have he' (x : ℤ) (hx : x ∈ E) : (2:ℤ)^k ≤ x ∧ x ≤ 9*2^k := by
    simpa only [Band,w,octave,Nat.cast_pow,Nat.cast_ofNat] using ((Board.mem _ _ _).mp (he hx)).1
  refine ⟨j,mem_range.mp hj,E,he',hm,hm.disjoint h (by positivity)
    (fun x hx => le_trans (by positivity) (he' x hx).1),?_⟩
  have hs := sum_le_card_nsmul _ _ _ hmax
  rw [card_range,smul_eq_mul] at hs
  exact hs.trans ((Nat.mul_le_mul_left n hc).trans_eq (by ring))

end Erdos195.Tide
