import Erdos195.TrawlMass

/-!
# Cross two degree deficits at independent rank cuts

An under-supplied direction forces an arrow the other way, pointing
from a remote site to a specific under-supplied anchor. Two such
arrows produce a literal rank rectangle. The scales may differ.
-/

namespace Erdos195.Trawl
open Erdos195.RayMerge Erdos195.Ferry Finset

variable {A B : Ray} {S T : Finset ℕ} {M N K L U : ℕ}

theorem Inside.enlarge (s : Inside A S M) (h : M ≤ N) : Inside A S N :=
  ⟨fun _ e => (s.bound _ e).trans_le h,fun _ e _ v => s.earlier _ e _ (h.trans v)⟩

theorem rectangle (a : Function.Injective A) (b : Function.Injective B)
    (s : Inside A S U) (t : Inside B T U) (m : U ≤ N) (n : U ≤ M)
    (d : max 1 (144*K) < (S.filter fun i => (arrows A B M i).card ≤ K).card)
    (e : max 1 (144*L) < (T.filter fun j => (arrows B A N j).card ≤ L).card) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ x' y',
      (arrows A B M x).card ≤ K ∧ (arrows B A N y).card ≤ L ∧
      N ≤ x' ∧ x'+y+1 ≤ 1280*N ∧ M ≤ y' ∧ y'+x+1 ≤ 1280*M ∧
      A x < A x' ∧ B y < B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  obtain ⟨x,hx,c,y',r,v,u⟩ := deficient b (s.enlarge n) d
  obtain ⟨y,hy,f,x',w,z,k⟩ := deficient a (t.enlarge m) e
  exact ⟨_,hx,_,hy,_,_,c,f,w,z,r,v,s.earlier _ hx _ (m.trans w),
    t.earlier _ hy _ (n.trans r),k.ahead B,u.ahead A⟩

/-- Independent initial segments, not necessarily a cut in any merge.
Either *all* large-scale tests on one arm have the indicated profile,
or *all* large-scale tests on the other arm do. -/
theorem board (a : Function.Injective A) (b : Function.Injective B) (h : NoCross A B)
    (s : Inside A S M) (t : Inside B T M) :
    (∀ N ≥ M, Profile A B S N) ∨ (∀ N ≥ M, Profile B A T N) := by
  by_contra! no
  obtain ⟨u,i,o⟩ := no.1
  obtain ⟨v,j,p⟩ := no.2
  have su : ¬ Safe B S u := fun f => o (profile b (s.enlarge i) f)
  have tv : ¬ Safe A T v := fun f => p (profile a (t.enlarge j) f)
  unfold Safe at su tv
  push Not at su tv
  obtain ⟨x,g,y',k,_,r⟩ := su
  obtain ⟨y,f,x',l,_,q⟩ := tv
  exact h _ _ _ _ (s.earlier _ g _ (j.trans l)).le (t.earlier _ f _ (i.trans k)).le
    (q.ahead B) (r.ahead A)

/-- A cut in a chosen merge brackets all the indicated exterior sites
against the opposite tail. No comparison across the two clocks is used. -/
def Braced (R : ℕ → ℕ → Prop) (S T : Finset ℕ) (M : ℕ) : Prop :=
  (∀ i ∈ S, ∀ y, M ≤ y → R i y) ∧ (∀ j ∈ T, ∀ x, M ≤ x → ¬ R x j)

theorem both {R : ℕ → ℕ → Prop} (a : Function.Injective A) (b : Function.Injective B)
    (h : RayMerge.Path A B R) (s : Inside A S M) (t : Inside B T M)
    (v : Braced R S T M) (m : M ≤ N) :
    Profile A B S N ∧ Profile B A T N := by
  constructor
  · apply profile b (s.enlarge m)
    exact fun i e y u _ q => h.no (q.ahead A) (v.1 _ e _ (m.trans u))
  apply profile a (t.enlarge m)
  exact fun j e x u _ q => v.2 _ e _ (m.trans u) (h.yes (q.ahead B))

end Erdos195.Trawl
