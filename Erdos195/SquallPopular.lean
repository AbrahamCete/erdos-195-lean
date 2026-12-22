import Erdos195.SquallFactors

/-! # A large disjoint service supported only on popular steps -/

namespace Erdos195.Squall
open Finset

/-- All members have steps in the same interval. -/
def Live (p : Ranking) (X P D B : ℕ) (a : Tile) :=
  Rise p X a ∧ D < a.2 ∧ Short X P (4*D*B) a.2

/-- More than m mutually disjoint triples, all with the specified step. -/
def Popular (p : Ranking) (X P D B m : ℕ) (E : Finset ℕ) (t : ℕ) :=
  ∃ V : Finset Tile, m < V.card ∧ Pack V E (Live p X P D B) ∧ ∀ a ∈ V, a.2 = t

/-- Allow Q potential multipliers per mesh. -/
def Allows (X P D B Q : ℕ) :=
  ∀ q : ℕ, Short X P (4*D*B) (D*q) → q ≤ Q

variable {p : Ranking} {X P D d B k s m Q t : ℕ} {a : Tile}
  {S V : Finset Tile} {E : Finset ℕ} {g : Tile → Prop}

theorem Allows.of_bound (hd : 0 < D)
    (h : (2^45)^deg * (4*D*B)^(deg-num) * X^num * P^18 ≤ (D*Q)^deg) :
    Allows X P D B Q := by
  intro q hq
  exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_left
    (by decide : deg ≠ 0)).mp (le_trans hq h)) hd

theorem Pack.sub (h : Pack S E g) (hs : V ⊆ S) : Pack V E g :=
  ⟨fun _ hi => h.valid _ (hs hi),fun _ hi => h.clear _ (hs hi),
    fun _ hi _ hj => h.separate (hs hi) (hs hj)⟩

theorem Mesh.live (h : Mesh p X P d B a) (lo : D < d) (hi : d ≤ 2*D) :
    Live p X P D B a := by
  have ee : 2*d*B ≤ 4*D*B := Nat.mul_le_mul_right _ (by omega)
  exact ⟨h.1,lo.trans_le (Nat.le_of_dvd h.1.2.2.1 h.2.1),h.2.2.mono le_rfl ee le_rfl⟩

theorem sift (h : Pack S E (Mesh p X P d B)) (lo : D < d) (hi : d ≤ 2*D)
    (hq : Allows X P D B Q) (hc : s+Q*m < S.card) :
    ∃ V : Finset Tile, s < V.card ∧ Pack V E (Live p X P D B) ∧
      ∀ a ∈ V, d ∣ a.2 ∧ Popular p X P D B m E a.2 := by
  classical
  have valid : Pack S E (Live p X P D B) :=
    ⟨fun i hi' => (h.valid i hi').live lo hi,h.clear,h.separate⟩
  let f := fun a : Tile => Popular p X P D B m E a.2
  let W := S.filter fun a => ¬f a
  let R := (Icc 1 Q).image fun t => d*t
  have bound : R.card ≤ Q := by
    refine card_image_le.trans ?_
    rw [Nat.card_Icc];omega
  have map (a) (ha : a ∈ W) : a.2 ∈ R := by
    have hh := h.valid a (mem_filter.mp ha).1
    obtain ⟨i,he⟩ := hh.2.1
    have hp := hh.1.2.2.1
    have ht : D*i ≤ a.2 := by rw [he];gcongr
    have hg := hq i ((valid.valid a (mem_filter.mp ha).1).2.2.mono le_rfl le_rfl ht)
    refine mem_image.mpr ⟨i,mem_Icc.mpr ⟨?_,hg⟩,he.symm⟩
    exact Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at he;omega)
  have size : W.card ≤ m*R.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd) map
    intro t _
    by_contra! hv
    let V := W.filter fun a => a.2=t
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_le_of_lt (by omega : 0 ≤ m) hv)
    obtain ⟨ha',he⟩ := mem_filter.mp ha
    apply (mem_filter.mp ha').2
    unfold f
    rw [he]
    exact ⟨V,hv,valid.sub (fun _ i => (mem_filter.mp (mem_filter.mp i).1).1),
      fun _ i => (mem_filter.mp i).2⟩
  refine ⟨S.filter f,?_,valid.sub (filter_subset ..),fun i hi' =>
    ⟨(h.valid i (mem_filter.mp hi').1).2.1,(mem_filter.mp hi').2⟩⟩
  have hh : W.card ≤ Q*m := size.trans (by rw [mul_comm];gcongr)
  have hv : (S.filter f).card+W.card = S.card := card_filter_add_card_filter_not ..
  omega

theorem Pulse.popular (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (hb : 0 < B) (hz : 0 < P) (hd : 0 < D)
    (hf : Room (2^k) P (2*D) B) (hq : Allows (2^k) P D B Q)
    (e : k*(E.card+3*(s+Q*m)) ≤ P*D) (lo : D < d) (hi : d ≤ 2*D) :
    ∃ V : Finset Tile, s < V.card ∧ Pack V E (Live p (2^k) P D B) ∧
      ∀ a ∈ V, d ∣ a.2 ∧ Popular p (2^k) P D B m E a.2 := by
  have hf' : Room (2^k) P d B := by
    unfold Room at *
    exact le_trans (by gcongr) hf
  obtain ⟨S,hs,hv⟩ := h.mesh_pack hp h4 hb hz (hd.trans lo) hf'
    (e.trans (Nat.mul_le_mul_left _ lo.le))
  exact sift hv lo hi hq (by omega)

end Erdos195.Squall
