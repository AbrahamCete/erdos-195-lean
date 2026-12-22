import Erdos195.TrawlNet

/-!
# Return moves from the low end

Normally expand once, twice or three times. If that still leaves the
wrong parity, contract once instead, then expand twice. The factor
is 9/8 before the affine errors. The last anchor is again the main
one; that is the reason for the second member of roots.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Finset

variable {q : Ray} {N j l y t u v : ℕ}

private theorem bounce (a : Function.Injective q) (b : j < N) (c : l < N)
    (p : Port N j y) (z : y < 160*N)
    (w : Clear q N j l y) (r : (3*y+(j+1)+2*(l+1))%16 = 0) :
    Return q N j l y := by
  have hy := p.1
  have pey := p.2.2
  let t := lo j y
  let u := hi l t
  let v := hi j u
  have et : 2*t+(j+1) = y := by unfold t lo; omega
  have gt : Gate N l t := by unfold Gate; omega
  have eu : 2*u = 3*t+(l+1) := by
    have := gt.2.2
    unfold u hi
    omega
  have gu : Gate N j u := by unfold Gate; omega
  have ev : 2*v = 3*u+(j+1) := by
    have := gu.2.2
    unfold v hi
    omega
  have ety : q t < q y := (moves a b p.gate w.first).1
  have eut : q u < q t := (moves a c gt (w.light (.inr (.inl et)))).2
  have evu : q v < q u := (moves a b gu (w.other (by omega))).2
  refine ⟨v,by unfold Port; omega,evu.trans (eut.trans ety),?_⟩
  simp only [leads,mem_insert,mem_singleton]
  exact (.inr (.inr (.inr (.inl (by omega)))))

theorem expand (a : Function.Injective q) (b : j < N) (c : l < N)
    (d : j%2 ≠ l%2) (p : Port N j y) (z : y < 160*N)
    (w : Clear q N j l y) : Return q N j l y := by
  have py := p.2.2
  have ly := p.1
  let t := hi j y
  have et : 2*t = 3*y+(j+1) := by unfold t hi; omega
  have ety : q t < q y := (moves a b p.gate w.first).2
  by_cases rt : (t+j+1)%2 = 0
  · refine ⟨t,by unfold Port; omega,ety,?_⟩
    simp only [leads,mem_insert,mem_singleton]
    exact (.inl (by omega))
  have gt : Gate N l t := by unfold Gate; omega
  let u := hi l t
  have eu : 2*u = 3*t+(l+1) := by
    have := gt.2.2
    unfold u hi
    omega
  have euy : q u < q y :=
    (moves a c gt (w.light (.inl et))).2.trans ety
  by_cases ru : (u+j+1)%2 = 0
  · refine ⟨u,by unfold Port; omega,euy,?_⟩
    simp only [leads,mem_insert,mem_singleton]
    exact (.inr (.inl (by omega)))
  have gu : Gate N l u := by unfold Gate; omega
  let v := hi l u
  have ev : 2*v = 3*u+(l+1) := by
    have := gu.2.2
    unfold v hi
    omega
  by_cases rv : (v+j+1)%2 = 0
  · have evy : q v < q y :=
      (moves a c gu (w.light (.inr (.inr (.inl (by omega)))))).2.trans euy
    refine ⟨v,by unfold Port; omega,evy,?_⟩
    simp only [leads,mem_insert,mem_singleton]
    exact (.inr (.inr (.inl (by omega))))
  exact bounce a b c p z w (by omega)

end Erdos195.Trawl
