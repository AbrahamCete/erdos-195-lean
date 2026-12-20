import Erdos195.BeaconOut

/-! # Alternation except for switches of phase along a fixed-step line -/

namespace Erdos195.Beacon
open Chord

def line (p : Ranking) (r d : ℤ) : Ranking := fun i => p (d*i+r)

def Trio (q : Ranking) := ∃ i j k, i < j ∧ j < k ∧ Turn q 1 i ∧ Turn q 1 j ∧ Turn q 1 k

def Match (p : Ranking) (j d x : ℤ) := Fast p d x ↔ x%2 = j

def Cross (Q : ℤ → Prop) (i : ℤ) := ¬ (Q i ↔ Q (i+1))

def Runs (Q : ℤ → Prop) := (∀ a, ∃ l, l ≤ a ∧ ¬Q l) ∧ (∀ b, ∃ u, b ≤ u ∧ Q u)

def Climbs (Q : ℤ → Prop) := ∀ i, Q i → Q (i+1)

variable {p q : Ranking} {x y j b d r : ℤ} {K : ℕ} {Q : ℤ → Prop}

theorem Few.two (h : ¬Trio q) : Few 2 q := by
  by_cases e : ∃ a b, a < b ∧ Turn q 1 a ∧ Turn q 1 b
  · obtain ⟨a,b,hab,ha,hb⟩ := e
    refine ⟨{a,b},(Finset.card_pair hab.ne).le,fun x hx => ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra! hne
    rcases lt_or_gt_of_ne hne.1 with h₁|h₁
    · exact h ⟨x,a,b,h₁,hab,hx,ha,hb⟩
    rcases lt_or_gt_of_ne hne.2 with h₂|h₂
    · exact h ⟨a,x,b,h₁,h₂,ha,hx,hb⟩
    · exact h ⟨a,b,x,hab,h₂,ha,hb,hx⟩
  by_cases he : ∃ x, Turn q 1 x
  · obtain ⟨a,ha⟩ := he
    refine ⟨{a},by simp,fun x hx => Finset.mem_singleton.mpr ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h₁|h₁
    · exact e ⟨x,a,h₁,hx,ha⟩
    · exact e ⟨a,x,h₁,ha,hx⟩
  · exact ⟨∅,by simp,fun x hx => False.elim (he ⟨x,hx⟩)⟩

theorem crossing (hl : ¬Q x) (hu : Q y) (hle : x ≤ y) :
    ∃ i, x ≤ i ∧ i < y ∧ Cross Q i := by
  by_contra! h
  have hn : ¬Q y := by
    induction y, hle using Int.leInduction with
    | base => exact hl
    | succ i hi ih =>
      have t := not_not.mp (h i hi (by omega))
      exact mt t.mpr (ih (t.mpr hu) (fun u h₁ h₂ => h _ h₁ (by omega)))
  exact hn hu

theorem Runs.climb (h : Runs Q) (hc : ∀ i, Cross Q i ↔ Turn q 1 i)
    (ht : ¬Trio q) : Climbs Q := by
  intro i hi
  by_contra hn
  obtain ⟨l,hl,e⟩ := h.1 i
  obtain ⟨u,hu,f⟩ := h.2 (i+1)
  obtain ⟨a,_,ha,h₁⟩ := crossing e hi hl
  obtain ⟨b,hb,_,h₂⟩ := crossing hn f hu
  exact ht ⟨a,i,b,ha,by omega,(hc a).mp h₁,(hc i).mp (fun g => hn (g.mp hi)),(hc b).mp h₂⟩

theorem Climbs.forward (h : Climbs Q) (he : x ≤ y) (hx : Q x) : Q y := by
  induction y, he using Int.leInduction with
  | base => exact hx
  | succ i _ ih => exact h i ih

theorem Runs.single (h : Runs Q) (hc : ∀ i, Cross Q i ↔ Turn q 1 i) (ht : Climbs Q) :
    ∃! i, Turn q 1 i := by
  obtain ⟨l,hl,e⟩ := h.1 0
  obtain ⟨u,hu,f⟩ := h.2 0
  obtain ⟨a,_,_,ha⟩ := crossing e f (hl.trans hu)
  have both (i : ℤ) (hi : Cross Q i) : ¬Q i ∧ Q (i+1) := by
    have := ht i
    unfold Cross at hi
    tauto
  refine ⟨a,(hc _).mp ha,fun i hi => ?_⟩
  obtain ⟨hn,hp⟩ := both a ha
  obtain ⟨hn',hp'⟩ := both i ((hc _).mpr hi)
  rcases lt_trichotomy i a with ho|ho|ho
  · exact False.elim (hn (ht.forward (by omega) hp'))
  · exact ho
  · exact False.elim (hn' (ht.forward (by omega) hp))

theorem cross_iff (hj : 0 ≤ j ∧ j < 2) (hd : d%2 = 1) (p : Ranking) (r i : ℤ) :
    Cross (fun t => Match p j d (d*t+r)) i ↔ Turn (line p r d) 1 i := by
  have he : (d*(i+1)+r)%2=j ↔ ¬ (d*i+r)%2=j := by rw [mul_add,mul_one]; omega
  simp only [Cross,Match,Turn,Fast,line]
  rw [he,show d*(i+1)+r=d*i+r+d by ring,show d*(i+1+1)+r=d*i+r+d+d by ring]
  tauto

end Erdos195.Beacon
