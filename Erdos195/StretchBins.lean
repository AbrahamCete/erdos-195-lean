import Erdos195.StretchLower
import Erdos195.FiniteColours

/-!
# Van der Waerden upper bound for gaps between records

Pick the earliest point of each consecutive bin. Without a local
record these representatives are ordered from left to right. Their
offsets cannot contain a monochromatic arithmetic progression of
length four.
-/

namespace Erdos195.Stretch

def Earliest (R : RelationZ) (a b x : ℤ) :=
  a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → ¬ R y x

variable {R : RelationZ} {a b x y : ℤ}

theorem Earliest.precedes (h : Line R) (hx : Earliest R a b x)
    (hy : a ≤ y) (hy' : y ≤ b) (hn : x ≠ y) : R x y :=
  (h.total hn).resolve_right (hx.2.2 _ hy hy')

theorem earliest (h : Line R) (a b : ℤ) (hab : a ≤ b) :
    ∃ x, Earliest R a b x := by
  suffices ∀ n : ℕ, ∃ x, Earliest R a (a+n) x by
    simpa only [show a+(↑(b-a).toNat : ℤ) = b by omega] using this (b-a).toNat
  intro n
  induction n with
  | zero =>
    refine ⟨a,le_rfl,by simp,?_⟩
    intro y hy hu
    have he : y = a := by omega
    exact fun hr => h.asymm hr (by rwa [he] at hr ⊢)
  | succ n ih =>
    obtain ⟨x,hx,hx',hm⟩ := ih
    let z := a+((n+1:ℕ):ℤ)
    rcases h.total (show x ≠ z by unfold z; omega) with hz|hz
    · refine ⟨x,hx,by omega,?_⟩
      intro y hy hu
      by_cases he : y = z
      · rw [he]; exact h.asymm hz
      · exact hm y hy (by unfold z at he; omega)
    · refine ⟨z,by unfold z; omega,le_rfl,?_⟩
      intro y hy hu hyz
      by_cases he : y = z
      · rw [he] at hyz; exact h.asymm hyz hyz
      · exact hm y hy (by unfold z at he; omega) (h.trans hyz hz)

theorem bin (h : Line R) (a : ℤ) (r : ℕ) :
    ∃ u : Fin (r+1), Earliest R a (a+r) (a+u.val) := by
  obtain ⟨x,hx⟩ := earliest h a (a+r) (by omega)
  have := hx.1
  have := hx.2.1
  refine ⟨⟨(x-a).toNat,by omega⟩,?_⟩
  simpa only [show a+(↑(x-a).toNat : ℤ) = x by omega] using hx

theorem descent (h : Line R) {r x : ℤ} (hx : ¬ Initial R r x) :
    ∃ y, x-r ≤ y ∧ y < x ∧ R y x := by
  unfold Initial at hx
  push Not at hx
  obtain ⟨y,hy,hy',hn⟩ := hx
  exact ⟨y,hy,hy',(h.total hy'.ne).resolve_right hn⟩

theorem row {r : ℕ} {a w : ℤ} (hw : w = (r:ℤ)+1)
    (h : Line R) (f : ℕ → ℤ)
    (hf : ∀ i : ℕ, Earliest R (a+1+i*w) (a+1+i*w+r) (f i))
    {W : ℕ} (hm : ∀ x, a < x → x ≤ a+(W:ℤ)*w → ¬ Initial R r x)
    (i j : ℕ) (hij : i < j) (hj : j < W) : R (f i) (f j) := by
  have hp : 0 < w := by omega
  induction j with
  | zero => omega
  | succ j ih =>
    have hu : ((j:ℤ)+2)*w ≤ (W:ℤ)*w :=
      mul_le_mul_of_nonneg_right (by omega) hp.le
    rw [add_mul] at hu
    have hx := hf (j+1)
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hx
    obtain ⟨hl,hr,he⟩ := hx
    have hjw : 0 ≤ (j:ℤ)*w := by positivity
    obtain ⟨y,hy,hy',hyx⟩ := descent h (hm (f (j+1)) (by omega) (by omega))
    have hb : y < a+1+j*w+w := lt_of_not_ge (fun hn => he y (by omega) (by omega) hyx)
    have h₁ : R (f j) (f (j+1)) := by
      by_cases eq : f j = y
      · rwa [eq]
      · exact h.trans ((hf j).precedes h (by omega) (by omega) eq) hyx
    rcases (show i = j ∨ i < j by omega) with rfl|lt
    · exact h₁
    · exact h.trans (ih lt (by omega)) h₁

end Erdos195.Stretch
