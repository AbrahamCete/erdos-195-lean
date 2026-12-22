import Erdos195.SwellShort

/-! # Nearly full common-step counts strictly below the square root

No ordering law between residue classes is assumed, either for the
integer permutation or on the two original rays in the rectangle test.
-/

namespace Erdos195.Swell
open Shoal RayMerge Surge

def Lattices (K : ℕ) (C : ℤ) := ∀ p : Ranking, Function.Injective p → FourFree p →
    ∀ r d : ℤ, 0 < d →
    (∃ z : ℤ, |z| ≤ C ∧ z%2 = 1 ∧ Deep p K r d z) ∧
    ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧ Ocean p K a (d*2^i) z

/-- The same finite alphabet works on every lattice of every ranking, and
in the crossing test on every pair of clean rays. -/
theorem swell (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ Lattices K C ∧ Test (fun A => Deep (clock A) K) C := by
  obtain ⟨C,hC,R,J,hr,hs,w⟩ := supply hk
  refine ⟨C,hC,?_,?_⟩
  · intro p hp h4 r d hd
    obtain ⟨z,hz,ho,ht⟩ := w p hp h4 r d hd
    obtain ⟨y,a,i,hy,hy',ha,hp'⟩ := w.cylinder gentle hs.mono hp h4 r d hd
    exact ⟨⟨z,hz,ho,deep ht hr hk hd ho⟩,y,a,i,hy,hy',ha,fun c k hc =>
      deep (hp' c k hc) hr hk (by positivity) hy'⟩
  intro A B ha hb ca cb nc r d hd
  exact (w.pair gentle hs.mono ha hb ca cb nc r d hd).imp
    (fun t => t.imp hd fun _ _ _ he ho f => deep f hr hk he ho)
    (fun t => t.imp hd fun _ _ _ he ho f => deep f hr hk he ho)

theorem lattice (K : ℕ) (hk : 0 < K) : ∃ C : ℤ, 0 < C ∧ Lattices K C := by
  obtain ⟨C,hC,h,_⟩ := swell K hk
  exact ⟨C,hC,h⟩

theorem permutation (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ ∀ f : ℕ ≃ ℤ, HasMonotoneAP f 4 ∨ ∀ r d : ℤ, 0 < d →
      ∃ (z a : ℤ) (i : ℕ), |z| ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧ Ocean f.symm K a (d*2^i) z := by
  obtain ⟨C,hC,h⟩ := lattice K hk
  exact ⟨C,hC,fun f => or_iff_not_imp_left.mpr fun h4 r d hd =>
    (h f.symm f.symm.injective ((fourFree_iff f).mpr h4) r d hd).2⟩

theorem pair (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ Test (fun A => Deep (clock A) K) C := by
  obtain ⟨C,hC,_,h⟩ := swell K hk
  exact ⟨C,hC,h⟩

theorem rectangle (K : ℕ) (hk : 0 < K) :
    ∃ C : ℤ, 0 < C ∧ ∀ {A B : Ray}, Function.Injective A → Function.Injective B →
    RayMerge.Clean A → RayMerge.Clean B → ∀ {r d : ℤ}, 0 < d →
    ¬Zone (Deep (clock A) K) C r d → ¬Zone (Deep (clock B) K) C (-1-r) d →
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  obtain ⟨C,hC,t⟩ := pair K hk
  exact ⟨C,hC,fun ha hb ca cb _ _ hd ea eb => t.rectangle ha hb ca cb hd ea eb⟩

end Erdos195.Swell
