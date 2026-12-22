import Erdos195.RivetIsland

/-!
# No rescheduling the two clean island rays

The old computation of the ordered fours concerns the alternating
schedule. Here *any* new schedule, with no restriction on its switches,
has fours supported wholly outside every given central interval if
it eventually respects each ray's internal order.
-/

namespace Erdos195.Rivet

open Island RayMerge

variable {T : ℕ} {g : ℕ → ℕ} (C : Chain T g)

theorem clean_islands : Clean (right C.rank) ∧ Clean (left C.rank) := by
  constructor
  · intro a b c d h k i j l
    unfold right at i j l
    have e : 2*(b:ℤ)-a = c := by omega
    have w : 3*(b:ℤ)-2*a = d := by omega
    have := C.mixed i (by rwa [e]) (by rwa [e,w])
    omega
  · intro a b c d h k i j l
    unfold left at i j l
    have e : 2*(-1-(b:ℤ))-(-1-a) = -1-c := by omega
    have w : 3*(-1-(b:ℤ))-2*(-1-a) = -1-d := by omega
    have := C.mixed i (by rwa [e]) (by rwa [e,w])
    omega

/-- Two opposed mixed arrows are already present at *every* sufficiently
late pair of batches beginning in positive coordinates. -/
theorem late {i : ℕ} (e : i%2 = 0) (m : 9 ≤ i) :
    ∃ b c x w, i ≤ b ∧ i ≤ c ∧ i ≤ x ∧ i ≤ w ∧
      Knot (right C.rank) (left C.rank) b c x w := by
  have v := C.radius i
  obtain ⟨b,c,x,w,k,l,r,t,h⟩ := lock (C.step i) (C.step (i+1)) (m.trans v)
  have carry (u z : ℤ) (p : (C.s (i+2)).t.p u < (C.s (i+2)).t.p z) :
      C.rank u < C.rank z := by
    apply C.to_rank (i := i+2)
    simpa only [Chain.actual,ite_eq_left (show (i+2)%2 = 0 by omega)] using p
  have f : Hook C.rank b c x w := ⟨h.bpos,h.cneg,h.xpos,h.wneg,
    carry _ _ h.first,carry _ _ h.right,carry _ _ h.remote,
    carry _ _ h.return_,carry _ _ h.left,carry _ _ h.last⟩
  exact ⟨_,_,_,_,by omega,by omega,by omega,by omega,f.knot⟩

theorem islands : Offshore (right C.rank) (left C.rank) := by
  intro N
  obtain ⟨b,c,x,w,k,l,r,t,f⟩ := late C (i := 2*N+10) (by omega) (by omega)
  exact ⟨b,c,x,w,by omega,by omega,by omega,by omega,f⟩

/-- Actual fours, not just failure of the original path. -/
def Outlying (q : Ranking) : Prop :=
  ∀ m : ℕ, ∃ a b : ℤ, m ≤ a.natAbs ∧ m ≤ b.natAbs ∧
    m ≤ (2*b-a).natAbs ∧ m ≤ (3*b-2*a).natAbs ∧
    q a < q b ∧ q b < q (2*b-a) ∧ q (2*b-a) < q (3*b-2*a)

theorem Offshore.many {A B : RayMerge.Ray} (h : Offshore A B) {N : ℕ} {q : Ranking}
    (i : Function.Injective q) (a : Keeps A (right q) N) (d : Keeps B (left q) N) :
    Outlying q := by
  intro m
  obtain ⟨b,c,x,w,k,l,t,u,j,z,⟨g,f⟩,s,v⟩ := h (m+N)
  have r := a _ _ (by omega) (by omega) j
  have o := d _ _ (by omega) (by omega) z
  have p := a _ _ (by omega) (by omega) g
  have y := d _ _ (by omega) (by omega) f
  have n := d _ _ (by omega) (by omega) s
  have e := a _ _ (by omega) (by omega) v
  unfold right at r p e
  unfold left at o y n
  rcases lt_or_gt_of_ne (i.ne (show (b:ℤ) ≠ -1-c by omega)) with g'|g'
  · let Q := ((2*b+c+1 : ℕ):ℤ)
    have h₁ : 2*(b:ℤ)-Q = -1-c := by unfold Q; omega
    have h₂ : 3*(b:ℤ)-2*Q = -1-(2*c+b+1:ℕ) := by unfold Q; omega
    refine ⟨Q,b,?_,by omega,by omega,by omega,e,by rwa [h₁],by rwa [h₁,h₂]⟩
    unfold Q
    omega
  · let Q := (-1:ℤ)-(2*w+x+1:ℕ)
    have h₁ : 2*(-1-(w:ℤ))-Q = x := by unfold Q; omega
    have h₂ : 3*(-1-(w:ℤ))-2*Q = (2*x+w+1:ℕ) := by unfold Q; omega
    refine ⟨Q,-1-w,?_,by omega,by omega,by omega,y,?_,by rwa [h₁,h₂]⟩
    · unfold Q
      omega
    rw [h₁]
    exact o.trans (g'.trans r)

theorem reschedule {N : ℕ} {q : Ranking} (i : Function.Injective q)
    (a : Keeps (right C.rank) (right q) N) (d : Keeps (left C.rank) (left q) N) :
    Outlying q := (islands C).many i a d

end Erdos195.Rivet
