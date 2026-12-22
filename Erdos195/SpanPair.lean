import Erdos195.SpanPull

/-! # A congruence obstruction for the two original orders

Failures on the two rays need not have the same modulus. It suffices
for the two physical progressions to intersect in the integers.
-/

namespace Erdos195.Span
open RayMerge

variable {A B : Ray} {K : ℕ} {r b s d e : ℤ}

theorem Returns.move (h : Returns A K b d) (he : d ∣ b-r) : Returns A K r d := by
  intro a ha J N L hL
  obtain ⟨j,x,t,hj,hx,h⟩ := h _ ha J N L hL
  exact ⟨j,x,t,hj,by rw [show (x:ℤ)-r=x-b+(b-r) by omega];exact dvd_add hx he,h⟩

/-- At each integer anchor one side works for all moduli simultaneously. -/
theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (hk : threshold ≤ K) (c : ℤ) : Channel A K c ∨ Channel B K (-1-c) := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  obtain ⟨s,hs,h⟩ := ray hp h4 hk c
  rcases hs with rfl|rfl
  · exact .inl (east ha hk ht.1 h)
  · exact .inr (west hb hk ht.2 h)

def Cluster (A : Ray) (K : ℕ) (c e : ℤ) :=
  ∃ b q : ℤ, e ∣ b-c ∧ e ∣ q ∧ 0 < q ∧ ∀ a : ℤ, q ∣ a-b → Channel A K a

/-- Inside any matched pair of congruence classes a whole subprogression
on one side works for every anchor and every finer resolution. -/
theorem cluster (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (hk : threshold ≤ K) (c e : ℤ) (he : 0 < e) :
    Cluster A K c e ∨ Cluster B K (-1-c) e := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  obtain ⟨b,q,s,h₁,h₂,h₃,hs,h⟩ := grove hp h4 hk c e he
  rcases hs with rfl|rfl
  · exact .inl ⟨b,q,h₁,h₂,h₃,fun a hh => east ha hk ht.1 (h a hh)⟩
  · refine .inr ⟨-1-b,q,by rw [show -1-b-(-1-c)= -(b-c) by omega];exact dvd_neg.mpr h₁,
      h₂,h₃,fun a hh => ?_⟩
    have hg := west hb hk ht.2 (h (-1-a)
      (by rw [show -1-a-b= -(a-(-1-b)) by omega];exact dvd_neg.mpr hh))
    rwa [show -1-(-1-a)=a by omega] at hg

theorem matched (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (hk : threshold ≤ K) (hd : 0 < d) (he : 0 < e)
    (hc : (d.gcd e:ℤ) ∣ r+s+1) : Returns A K r d ∨ Returns B K s e := by
  obtain ⟨t,ht⟩ := hc
  rw [Int.gcd_eq_gcd_ab] at ht
  let c := r-d*(d.gcdA e*t)
  rcases pair ha hb ca cb nc hk c with h|h
  · exact .inl ((h d hd).move ⟨-(d.gcdA e*t),by unfold c;ring⟩)
  · exact .inr ((h e he).move ⟨-(d.gcdB e*t),by unfold c;linarith⟩)

/-- The four indices and all inequalities are for the unmodified rays. -/
theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (hd : 0 < d) (he : 0 < e)
    (hc : (d.gcd e:ℤ) ∣ r+s+1)
    (ea : ¬Returns A threshold r d) (eb : ¬Returns B threshold s e) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! h
  have nc : NoCross A B := h
  exact eb ((matched ha hb ca cb nc le_rfl hd he hc).resolve_left ea)

end Erdos195.Span
