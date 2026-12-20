import Erdos195.ChordHop
import Erdos195.Forks

/-!
# A uniform budget of monotone triples on dyadic lines

We count starts on each arithmetic line separately. No bound on *where*
a change of phase can occur is assumed, even in a line through zero.
-/

namespace Erdos195.Beacon
open Chord

/-- At step `d` the two successive signs agree. -/
def Turn (p : Ranking) (d x : ℤ) := Fast p d x ↔ Fast p d (x+d)

def Few (K : ℕ) (p : Ranking) :=
  ∃ E : Finset ℤ, E.card ≤ K ∧ ∀ x, Turn p 1 x → x ∈ E

structure Budget (p : Ranking) (K : ℕ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  few : AtNodes (Few K) p

variable {p : Ranking} {K : ℕ} {L U d : ℤ}

theorem Budget.down (h : Budget p K) (j : ℤ) : Budget (child p j) K :=
  ⟨child_inj h.inj j,child_fourFree h.free j,h.few.descend j⟩

theorem Turn.pull {r x : ℤ} (h : Turn p (2*d) (2*x+r)) :
    Turn (child p r) d x := by
  unfold Turn Fast child
  rw [show 2*(x+d)+r = 2*x+r+2*d by ring, show 2*(x+d+d)+r = 2*x+r+2*d+2*d by ring]
  exact h

theorem collect {k : ℕ}
    (h : ∀ j, ∃ E : Finset ℤ, E.card ≤ k ∧ ∀ x, Turn (child p j) d x → x ∈ E) :
    ∃ E : Finset ℤ, E.card ≤ 2*k ∧ ∀ x, Turn p (2*d) x → x ∈ E := by
  obtain ⟨F,hF,f⟩ := h 0
  obtain ⟨G,hG,g⟩ := h 1
  refine ⟨F.image (2*·+0) ∪ G.image (2*·+1),?_,fun x hx => ?_⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans (show F.card + G.card ≤ 2*k by omega))
  · rcases (show x = 2*(x/2)+0 ∨ x = 2*(x/2)+1 by omega) with he|he
    · rw [he] at hx
      exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨x/2,f _ hx.pull,he.symm⟩))
    · rw [he] at hx
      exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨x/2,g _ hx.pull,he.symm⟩))

theorem Budget.double (h : Budget p K) :
    ∃ E : Finset ℤ, E.card ≤ 2*K ∧ ∀ x, Turn p 2 x → x ∈ E :=
  collect (d := 1) (fun j => (h.down j).few.root)

theorem Budget.four (h : Budget p K) :
    ∃ E : Finset ℤ, E.card ≤ 4*K ∧ ∀ x, Turn p 4 x → x ∈ E := by
  rw [show 4*K = 2*(2*K) by omega]
  exact collect (d := 2) (fun j => (h.down j).double)

theorem flat_of (h : ∀ x, Band L U x → ¬Turn p 1 x)
    (h' : ∀ x, Band L U x → ¬Turn p 2 x) : Flat p L U 2 := by
  intro x e hx he _ ht
  rcases (show e = 1 ∨ e = 2 by omega) with rfl|rfl
  · have := h x hx
    unfold Turn at this
    tauto
  · have := h' x hx
    unfold Turn at this
    tauto

theorem tail (E : Finset ℤ) : ∃ T : ℤ, ∀ x, T ≤ x → x ∉ E := by
  refine ⟨((E.sup Int.natAbs : ℕ) : ℤ)+1,fun x hx he => ?_⟩
  have := Finset.le_sup (f := Int.natAbs) he
  omega

theorem Budget.flat (h : Budget p K) :
    ∃ T : ℤ, ∀ L U, T ≤ L → Flat p L U 2 := by
  obtain ⟨E,_,he⟩ := h.few.root
  obtain ⟨F,_,hf⟩ := h.double
  obtain ⟨T,ht⟩ := tail (E ∪ F)
  refine ⟨T,fun L U hl => flat_of (fun x hx ht' => ?_) (fun x hx ht' => ?_)⟩
  · exact ht x (hl.trans hx.1) (Finset.mem_union.mpr (.inl (he x ht')))
  · exact ht x (hl.trans hx.1) (Finset.mem_union.mpr (.inr (hf x ht')))

/-- A run of disjoint equal blocks contains one without fourth-mesh turns. -/
theorem Budget.clear (h : Budget p K) (a D : ℤ) (hd : 0 < D) :
    ∃ l : ℤ, a ≤ l ∧ l ≤ a+4*K*D ∧ ∀ x, l ≤ x → x < l+D → ¬Turn p 4 x := by
  classical
  by_contra! hbad
  obtain ⟨E,hE,he⟩ := h.four
  let f : ℤ → ℤ := fun t => a+t*D
  have hall (i : Fin (4*K+1)) :
      ∃ x : ℤ, f i ≤ x ∧ x < f i+D ∧ Turn p 4 x := by
    have hi : (i:ℤ) ≤ 4*(K:ℤ) := by omega
    exact hbad (f i) (le_add_of_nonneg_right (by positivity))
      (add_le_add_right (mul_le_mul_of_nonneg_right hi hd.le) _)
  choose xs hs ht hu using hall
  let u (i : Fin (4*K+1)) : E := ⟨xs i,he _ (hu i)⟩
  have disjoint {i j : Fin (4*K+1)} (lt : i < j) : xs i < xs j := by
    have h₀ : (i:ℤ)+1 ≤ j := by omega
    have h₁ : f i+D ≤ f j := by
      unfold f
      have := mul_le_mul_of_nonneg_right h₀ hd.le
      linarith
    exact (ht i).trans_le (h₁.trans (hs j))
  have hi : Function.Injective u := by
    intro i j eq
    have e : xs i = xs j := congrArg Subtype.val eq
    rcases lt_trichotomy i j with hu|hu|hu
    · exact False.elim ((disjoint hu).ne e)
    · exact hu
    · exact False.elim ((disjoint hu).ne e.symm)
  have := Fintype.card_le_of_injective u hi
  rw [Fintype.card_fin,Fintype.card_coe] at this
  omega

end Erdos195.Beacon
