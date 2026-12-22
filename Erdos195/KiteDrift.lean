import Erdos195.KiteDart

/-! # One of the fronts must advance by the full extra digit -/

namespace Erdos195.Kite

/-- Two missed marks cannot make both shots when their necessary
cross-comparisons already hold. -/
def Coupled (σ T : ℤ) (q r : Ranking) :=
  ∀ t u e f : ℤ, 0 ≤ e → 0 ≤ f → e < t → f < u → T ≤ t-σ*e → T ≤ u-σ*f →
    Dart σ q t e f → Dart σ r u f e → False

def Extra (σ s D k E : ℤ) (q : Ranking) :=
  ∀ i : ℤ, 0 ≤ i → i < E → Mark q (s*(3*D)+σ*(3*k+i))

variable {σ S T s z D k l G E P : ℤ} {q r : Ranking}

theorem Coupled.fork (c : Coupled σ T q r)
    (a : Track σ T s q) (b : Track σ T z r)
    (p : Price S T D G E P) (u : s ≤ S) (v : z ≤ S)
    (f : Window σ T S D G q) (g : Window σ T S D G r)
    (i : Band σ s D k q) (j : Band σ z D l r) :
    Extra σ s D k E q ∨ Extra σ z D l E r := by
  unfold Extra
  by_contra! h
  obtain ⟨⟨x,hx,ax,wx⟩,y,hy,ay,wy⟩ := h
  obtain ⟨e,m,l,n⟩ := p.knot a.side (a.target i p u hx ax) (b.target j p v hy ay)
  obtain ⟨t,d,z,h⟩ := a.dart i p u f hx ax l n.low wx
  obtain ⟨w,o,x,r⟩ := b.dart j p v g hy ay n l.low wy
  exact c t w e m (le_trans p.funds.2.le l.low) (le_trans p.funds.2.le n.low) z x h r d o

theorem Extra.merge (h : Extra σ s D k E q) (e : 0 ≤ E)
    (u : Band σ s (3*D) (3*k) q) : Band σ s (3*D) (3*k+E) q := by
  have v := u.size
  refine ⟨by omega,fun i a b => ?_⟩
  by_cases x : i < 3*k
  · exact u.run i a x
  have m := h (i-3*k) (by omega) (by omega)
  rwa [show 3*k+(i-3*k)=i by omega] at m

theorem Coupled.drift (c : Coupled σ T q r)
    (a : Track σ T s q) (b : Track σ T z r)
    (p : Price S T D G E P) (u : s ≤ S) (v : z ≤ S)
    (f : Window σ T S D G q) (g : Window σ T S D G r)
    (i : Band σ s D k q) (j : Band σ z D l r) :
    ∃ k' l', Band σ s (3*D) k' q ∧ Band σ z (3*D) l' r ∧ k'+l' = 3*(k+l)+E := by
  have h := a.extend p.funds.1 i
  have d := b.extend p.funds.1 j
  rcases c.fork a b p u v f g i j with y|y
  · exact ⟨_,_,y.merge p.funds.2.le h,d,by omega⟩
  exact ⟨_,_,h,y.merge p.funds.2.le d,by omega⟩

end Erdos195.Kite
