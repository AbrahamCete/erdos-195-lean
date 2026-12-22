import Erdos195.SprocketEdges
import Erdos195.RayMerge

/-!
# Four simultaneous families on the same board

Each ticket now has two marked edges in addition to the pair of
opposite angular arrows. All four lists are injective. For a common
clock these conclusions hold at the very same time, not just at
some later time. The arrows may also use independent rank cuts.
-/

namespace Erdos195.Sprocket
open RayMerge Winch

variable {p : Ranking} {N T U S : ℕ} {A B : Ray}

def Edges (p : Ranking) (T N : ℕ) : Prop :=
  ∃ E F : ↥(tickets N) → Edge, Function.Injective E ∧ Function.Injective F ∧
    ∀ s, let g := gauge N s.val.1
         let r := s.val.2
         Tag g r (E s) ∧ Tag g r (F s) ∧ Up p T (E s) ∧ Down p T (F s) ∧
           Joint p T g r (E s) (F s)

private theorem separate {E : ↥(tickets N) → Edge}
    (h : ∀ s, Tag (gauge N s.val.1) s.val.2 (E s)) : Function.Injective E := by
  intro s t e
  have m := h s
  rw [e] at m
  obtain ⟨_,_,u,v⟩ := ticket s
  obtain ⟨_,_,w,x⟩ := ticket t
  obtain ⟨g,r⟩ := m.unique (h t) u w v x
  exact distinct_tickets _ _ g r

theorem edges (a : Function.Injective p) (f : FourFree p)
    (b : ∀ z : ℤ, z.natAbs ≤ 96*N → p z ≤ T) : Edges p T N := by
  have rows (s : ↥(tickets N)) :
      ∃ u v, Tag (gauge N s.val.1) s.val.2 u ∧ Tag (gauge N s.val.1) s.val.2 v ∧
        Up p T u ∧ Down p T v ∧ Joint p T (gauge N s.val.1) s.val.2 u v := by
    obtain ⟨l,m,_,n⟩ := ticket s
    exact fresh a f (by omega) (seed (b _ (by omega)) (b _ (by omega)) (b _ (by omega)))
  choose E F h using rows
  exact ⟨E,F,separate (fun s => (h s).1),separate (fun s => (h s).2.1),h⟩

def Arrows (A B : Ray) (T U N : ℕ) : Prop :=
  ∃ V W : ↥(tickets N) → ℕ × ℕ, Function.Injective V ∧ Function.Injective W ∧
    ∀ s, Pair A B T U (gauge N s.val.1) s.val.2 (V s) (W s) ∧
      (U < A (V s).2 ∨ T < B (W s).2)

/-- The fresh pairs and the straddles are synchronized on both the
label and the time. This applies at every cut covering the interval. -/
theorem signed (a : Function.Injective p) (f : FourFree p) (h : 21 ≤ N)
    (b : ∀ z : ℤ, z.natAbs ≤ 100*N → p z ≤ T) :
    24*N*N ≤ (tickets N).card ∧ Arrows (right p) (left p) T T N ∧ Edges p T N := by
  obtain ⟨i,j⟩ := mass (right_inj a) (left_inj a) (clean f) (clean (reflect_free f)) h
    (T := T) (U := T) (fun u w => b (-1-u) (by omega)) (fun u w => b u (by omega))
  exact ⟨i,j,edges a f (fun u w => b u (by omega))⟩

/-- Absence of the literal rectangle would supply every one of these
boards on a single proper merge. Unlike the independent arm cuts, the
joint edge cut can be raised past any subsequently chosen finite set. -/
theorem board (a : Function.Injective A) (b : Function.Injective B) (c : Clean A) (d : Clean B)
    (h : 21 ≤ N) (o : ∀ j < 100*N, B j ≤ T) (w : ∀ i < 100*N, A i ≤ U)
    (j : NoCross A B) :
    24*N*N ≤ (tickets N).card ∧ Arrows A B T U N ∧
      ∃ p, Function.Injective p ∧ Tracks A B p ∧ cross p = Demand A B ∧
        ∀ S, (∀ z : ℤ, z.natAbs ≤ 96*N → p z ≤ S) → Edges p S N := by
  obtain ⟨i,l⟩ := mass a b c d h o w
  obtain ⟨p,q,f,t,k⟩ := j.minimal.realize a b c d
  exact ⟨i,l,p,q,t,k,fun _ => edges q f⟩

end Erdos195.Sprocket
