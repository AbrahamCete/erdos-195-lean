import Erdos195.TorqueCluster

/-!
# Quadratic simultaneous switches with prescribed dyadic agreement

Each of the three lists is injective even as a list of (source,
signed step) pairs, not just as a list of annotated witnesses.
-/

namespace Erdos195.Torque
open RayMerge Sprocket Winch

variable {p : Ranking} {T N : ℕ}

private theorem separate {E : ↥(tickets N) → Edge} {Y : ↥(tickets N) → ℤ}
    {D : ↥(tickets N) → ℕ}
    (h : ∀ s, Bolt p T (gauge N s.val.1) s.val.2 (Y s) (D s) (E s)) :
    Function.Injective E := by
  intro s t e
  have m := h s
  rw [e] at m
  obtain ⟨_,_,u,v⟩ := ticket s
  obtain ⟨_,_,w,x⟩ := ticket t
  obtain ⟨g,r⟩ := m.unique (h t) u w v x
  exact distinct_tickets _ _ g r

theorem mass (a : Function.Injective p) (f : FourFree p) (h : 21 ≤ N)
    (b : ∀ z : ℤ, z.natAbs ≤ 100*N → p z ≤ T) :
    24*N*N ≤ (tickets N).card ∧ Arrows (right p) (left p) T T N ∧ Edges p T N ∧
    ∃ U V W : ↥(tickets N) → Edge, Function.Injective U ∧ Function.Injective V ∧
      Function.Injective W ∧ ∀ s, ∃ y d,
        Cluster p T (gauge N s.val.1) s.val.2 y d (U s) (V s) (W s) := by
  obtain ⟨i,j,k⟩ := Sprocket.signed a f h b
  have rows (s : ↥(tickets N)) :
      ∃ y d u v w, Cluster p T (gauge N s.val.1) s.val.2 y d u v w := by
    obtain ⟨l,m,_,n⟩ := ticket s
    exact cluster a f (by omega) (seed (b _ (by omega)) (b _ (by omega)) (b _ (by omega)))
  choose Y D U V W z using rows
  exact ⟨i,j,k,U,V,W,separate (fun s => (z s).pos),separate (fun s => (z s).neg),
    separate (fun s => (z s).seam),fun s => ⟨Y s,D s,z s⟩⟩

end Erdos195.Torque
