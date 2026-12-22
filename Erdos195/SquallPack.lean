import Erdos195.SquallZoom

/-! # Vertex-disjoint packings with a strict square-root saving -/

namespace Erdos195.Squall
open Erdos195.Span Finset

abbrev Tile := ℕ × ℕ
def sites (a : Tile) : Finset ℕ := {a.1,a.1+a.2,a.1+2*a.2}

structure Pack (S : Finset Tile) (E : Finset ℕ) (g : Tile → Prop) : Prop where
  valid : ∀ a ∈ S, g a
  clear : ∀ a ∈ S, Disjoint (sites a) E
  separate : (S : Set Tile).PairwiseDisjoint sites

def Rise (p : Ranking) (X : ℕ) (a : Tile) :=
  X ≤ a.1 ∧ a.1+2*a.2 ≤ 10*X ∧ 0 < a.2 ∧ Up p a.1 a.2

def Quick (p : Ranking) (X P B : ℕ) (a : Tile) :=
  Rise p X a ∧ Short X P B a.2

variable {p : Ranking} {X P B x t k j s : ℕ} {S : Finset Tile} {E : Finset ℕ} {g : Tile → Prop}

theorem clear_iff : Disjoint (sites (x,t)) E ↔ ¬Paid E x t := by
  simp [sites,Paid,disjoint_insert_left]

theorem Pack.join {a : Tile} (h : Pack S (E ∪ sites a) g) (ha : g a)
    (hd : Disjoint (sites a) E) :
    a ∉ S ∧ Pack (insert a S) E g := by
  have v (b) (hb : b ∈ S) := disjoint_union_right.mp (h.clear b hb)
  refine ⟨?_,?_,?_,?_⟩
  · intro hm
    have hh : a.1 ∈ sites a := by simp [sites]
    exact disjoint_left.mp (v a hm).2 hh hh
  · simpa only [forall_mem_insert] using And.intro ha h.valid
  · simp only [forall_mem_insert]
    exact ⟨hd,fun b hb => (v b hb).1⟩
  · intro b hb c hc ne
    rcases mem_insert.mp hb with rfl|hb' <;> rcases mem_insert.mp hc with rfl|hc'
    · exact (ne rfl).elim
    · exact (v c hc').2.symm
    · exact (v b hb').2
    · exact h.separate hb' hc' ne

theorem pack (h : ∀ F : Finset ℕ, k*F.card ≤ P →
    ∃ a : Tile, g a ∧ Disjoint (sites a) F) (e : k*(E.card+3*s) ≤ P) :
    ∃ S : Finset Tile, S.card=s+1 ∧ Pack S E g := by
  induction s generalizing E with
  | zero =>
    obtain ⟨a,ha,hd⟩ := h E (by simpa using e)
    exact ⟨{a},card_singleton _,by simpa using ha,by simpa using hd,
      fun b hb c hc ne => False.elim (ne ((mem_singleton.mp hb).trans (mem_singleton.mp hc).symm))⟩
  | succ s ih =>
    obtain ⟨a,ha,hd⟩ := h E ((Nat.mul_le_mul_left k (Nat.le_add_right ..)).trans e)
    have hs : (sites a).card ≤ 3 := by
      unfold sites
      exact (card_insert_le ..).trans (Nat.succ_le_succ (card_le_two))
    have hu := card_union_le E (sites a)
    obtain ⟨S,hs',hp⟩ := ih (E := E ∪ sites a) ((Nat.mul_le_mul_left k (by omega)).trans e)
    obtain ⟨hn,r⟩ := hp.join ha hd
    exact ⟨insert a S,by rw [card_insert_of_notMem hn,hs'],r⟩

theorem Pulse.avoid (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Protected p (↑(2^k:ℕ))) (hb : 0 < B) (hf : Window (2^k) (2^j) B)
    (e : k*E.card ≤ 2^j) :
    ∃ a : Tile, Quick p (2^k) (2^j) B a ∧ Disjoint (sites a) E := by
  obtain ⟨L,R,n,r,s,q,hr,hR,ht⟩ := zoom hb hf
  by_contra help
  have bad : Cover p (2^k) (1048576*R) 1 E := by
    intro x t hx hu pos hi _ h₃
    by_contra he
    exact help ⟨(x,t),⟨⟨by change 2^k ≤ x;omega,hu,pos,h₃⟩,(ht.mono hi).short q.scale⟩,clear_iff.mpr he⟩
  have hi := q.force hp h4 h hb (by rwa [mul_one]) bad
  rw [mul_one] at hi
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ hr).trans e)) hi

theorem Pulse.packing (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Protected p (↑(2^k:ℕ))) (hb : 0 < B) (hf : Window (2^k) (2^j) B)
    (e : k*(E.card+3*s) ≤ 2^j) :
    ∃ S : Finset Tile, S.card=s+1 ∧ Pack S E (Quick p (2^k) (2^j) B) :=
  pack (fun _ => h.avoid hp h4 hb hf) e

end Erdos195.Squall
