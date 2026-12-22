import Erdos195.SquallCapacity

/-! # Pairwise distinct strides after both kinds of deletion -/

namespace Erdos195.Squall
open Finset

variable {p : Ranking} {P D B k s m Q n : ℕ} {a : Tile} {E F W : Finset ℕ}
  {R S : Finset Tile}

/-- After an arbitrary vertex and stride blacklist, choose n+1
vertex-disjoint triples with n+1 distinct steps. -/
theorem Serves.rainbow (v : Serves R D s) (h : Bounded R k) (hd : 0 < D)
    (hf : F.card+3*n ≤ s) (hw : k*(W.card+n) < D) :
    ∃ S : Finset Tile, S.card=n+1 ∧ Pack S F (fun a => a ∈ R ∧ a.2 ∉ W) ∧
      Set.InjOn Prod.snd (S : Set Tile) := by
  obtain ⟨S,hs,hv,hc⟩ := v.capped h hd (b := 1) (by decide)
    (u := n+1) (by simpa using hf) hw (by simp)
  refine ⟨S,hs,hv,?_⟩
  intro a ha b hb eq
  exact card_le_one.mp (hc a.2) a (mem_filter.mpr ⟨ha,rfl⟩) b (mem_filter.mpr ⟨hb,eq.symm⟩)

theorem Pulse.rainbow (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (hb : 0 < B) (hz : 0 < P) (hd : 0 < D)
    (hf : Room (2^k) P (2*D) B) (hq : Allows (2^k) P D B Q)
    (e : k*(E.card+3*(s+Q*m)) ≤ P*D)
    (f : F.card+3*n ≤ s) (g : (k+4)*(W.card+n) < D) :
    ∃ S : Finset Tile, S.card=n+1 ∧
      Pack S F (fun a => a ∈ reserve p (2^k) P D B m E ∧ a.2 ∉ W) ∧
      Set.InjOn Prod.snd (S : Set Tile) :=
  (h.serves hp h4 hb hz hd hf hq e).rainbow (reserve.bounded p k P D B m E) hd f g

end Erdos195.Squall
