import Erdos195.TrawlRise

/-!
# Return moves from the high end

Try up to three contractions. A blocked first contraction can be
replaced by one expansion followed by a contraction (factor 3/4).
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Finset

variable {q : Ray} {N j l y : ℕ}

private theorem rebound (a : Function.Injective q) (b : j < N) (c : l < N)
    (p : Port N j y) (z : 160*N ≤ y)
    (w : Clear q N j l y) (r : (y+2*(l+1)-(j+1))%16 = 0) :
    Return q N j l y := by
  have hy := p.2.1
  have pey := p.2.2
  let t := hi j y
  let u := lo l t
  have et : 2*t = 3*y+(j+1) := by unfold t hi; omega
  have gt : Gate N l t := by unfold Gate; omega
  have eu : 2*u+(l+1) = t := by
    have := gt.2.2
    unfold u lo
    omega
  have ety : q t < q y := (moves a b p.gate w.first).2
  have euy : q u < q y := (moves a c gt (w.light (.inl et))).1.trans ety
  refine ⟨u,by unfold Port; omega,euy,?_⟩
  simp only [leads,mem_insert,mem_singleton]
  exact (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by omega))))))))

theorem contract (a : Function.Injective q) (b : j < N) (c : l < N)
    (d : j%2 ≠ l%2) (p : Port N j y) (z : 160*N ≤ y)
    (w : Clear q N j l y) : Return q N j l y := by
  have py := p.2.2
  have hy := p.2.1
  let t := lo j y
  have et : 2*t+(j+1) = y := by unfold t lo; omega
  have ety : q t < q y := (moves a b p.gate w.first).1
  by_cases rt : (t+j+1)%2 = 0
  · refine ⟨t,by unfold Port; omega,ety,?_⟩
    simp only [leads,mem_insert,mem_singleton]
    exact (.inr (.inr (.inr (.inr (.inl (by omega))))))
  have gt : Gate N l t := by unfold Gate; omega
  let u := lo l t
  have eu : 2*u+(l+1) = t := by
    have := gt.2.2
    unfold u lo
    omega
  have euy : q u < q y :=
    (moves a c gt (w.light (.inr (.inl et)))).1.trans ety
  by_cases ru : (u+j+1)%2 = 0
  · refine ⟨u,by unfold Port; omega,euy,?_⟩
    simp only [leads,mem_insert,mem_singleton]
    exact (.inr (.inr (.inr (.inr (.inr (.inl (by omega)))))))
  have gu : Gate N l u := by unfold Gate; omega
  let v := lo l u
  have ev : 2*v+(l+1) = u := by
    have := gu.2.2
    unfold v lo
    omega
  by_cases rv : (v+j+1)%2 = 0
  · have evy : q v < q y :=
      (moves a c gu (w.light (.inr (.inr (.inr (by omega)))))).1.trans euy
    refine ⟨v,by unfold Port; omega,evy,?_⟩
    simp only [leads,mem_insert,mem_singleton]
    exact (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))))
  exact rebound a b c p z w (by omega)

theorem jump (a : Function.Injective q) (b : j < N) (c : l < N)
    (d : j%2 ≠ l%2) (p : Port N j y)
    (w : Clear q N j l y) : Return q N j l y :=
  (lt_or_ge y (160*N)).elim (fun z => expand a b c d p z w)
    (fun z => contract a b c d p z w)

end Erdos195.Trawl
