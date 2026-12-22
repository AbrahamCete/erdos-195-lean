import Erdos195.KeelBanks

/-! # A full bank of genuine demands, or a full bank of radial inversions -/

namespace Erdos195.Keel

open Erdos195.RayMerge Finset

def Bank (K N D m : ℕ) (E F W : Finset ℕ) (P : ℕ → ℕ → Prop) :=
  ∃ a h : ℕ, Frame K N a h ∧
    ∃ L ⊆ band N D, m ≤ L.card ∧ Set.InjOn (h*·) (L : Set ℕ) ∧
      ∀ d ∈ L, ∃ Z ⊆ range D, m ≤ Z.card ∧ ∀ z ∈ Z,
        let x := first a d z
        let y := other a h d z
        Lane K N d z x y ∧ x+y+1=h*d ∧ P x y ∧ Clear E F W x y

/-- All direct arrows here arise from the first disjunct of Ahead:
the three positive-side sites are visited outwards. -/
def Out (A : Ray) (x y : ℕ) :=
  let t := x+y+1
  A x < A (x+t) ∧ A (x+t) < A (x+2*t)

def Turn (A : Ray) (x y : ℕ) :=
  let t := x+y+1
  A (x+t) < A x ∧ A (x+t) < A (x+2*t)

variable {A B : Ray} {K N D m x y : ℕ} {E F W : Finset ℕ}

theorem Out.ahead (h : Out A x y) (B : Ray) : Ahead A B x y := Or.inl h

theorem Out.opened (h : Out A x y) (v : NoCross A B) : ¬RayMerge.Demand B A y x :=
  noCross_iff.mp v _ _ (h.ahead B).demand

theorem Bank.mono {P Q : ℕ → ℕ → Prop} (b : Bank K N D m E F W P)
    (h : ∀ x y, P x y → Q x y) : Bank K N D m E F W Q := by
  obtain ⟨a,r,f,L,u,q,t,g⟩ := b
  refine ⟨a,r,f,L,u,q,t,fun d hd => ?_⟩
  obtain ⟨Z,z,sz,w⟩ := g d hd
  refine ⟨Z,z,sz,fun i hi => ?_⟩
  obtain ⟨l,e,v,c⟩ := w i hi
  exact ⟨l,e,h _ _ v,c⟩

theorem covers.wave (f : covers K N) (hn : 0 < N)
    (ha : Function.Injective A) (ca : RayMerge.Clean A) (hm : 0 < m)
    (e : 2*(N+1)^2*m+(E.card+F.card) ≤ D) (w : 2*(N+1)^2*m+W.card ≤ D) :
    Bank K N D m E F W (Out A) ∨ Bank K N D m E F W (Turn A) := by
  have cap : Fintype.card (Token N Unit) = 2*(N+1)^2 := by
    simp only [Token,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]
    ring
  obtain ⟨a,h,t,c,v,L,u,q,r,g⟩ := f.banks hn ha ca true (fun _ _ => ()) hm
    (by rwa [cap] : Fintype.card (Token N Unit)*m + (E.card+F.card) ≤ D)
    (by rwa [cap] : Fintype.card (Token N Unit)*m + W.card ≤ D)
  have b : Bank K N D m E F W (fun x y =>
      Sign t (A x) (A (x+(x+y+1))) ∧ Gate A true x y) := by
    refine ⟨a,h,v,L,u,q,r,fun d hd => ?_⟩
    obtain ⟨Z,z,sz,b'⟩ := g d hd
    refine ⟨Z,z,sz,fun i hi => ?_⟩
    obtain ⟨l,t,p,o⟩ := b' i hi
    exact ⟨l,t,⟨p.first,p.last⟩,o⟩
  cases t
  · exact Or.inr b
  exact Or.inl b

end Erdos195.Keel
