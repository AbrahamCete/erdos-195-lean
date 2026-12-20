import Erdos195.BitDescent

/-!
# Sharp one-ray packet witnesses

The two witnesses here are different. A binary-sorted packet can reach
width nine. Without that sorting requirement width nine has optimal
maximum value 22; the lower bound is an elementary parity argument.
-/

namespace Erdos195
namespace Packets

open Ray

/-- A slow point b more than twice as large as a fast point a forces
one of its two forward extensions. No ordering assumption is needed. -/
theorem fork {p : Data} (h : Packet p) {a b : ℤ} (ha : a ∈ p.S) (hb : b ∈ p.S)
    (hl : 2*a < b) (he : code p.e a < code p.e b) :
    2*b-a ∈ p.S ∨ 3*b-2*a ∈ p.S := by
  have ha₀ := (p.bounded _ ha).1
  obtain ⟨k,s⟩ := split_exists (show a ≠ b by omega)
  rcases lt_or_gt_of_ne (show p.r a ≠ p.r b from fun hu => s.ne (p.inj ha hb hu)) with u | u
  · rcases h a ha b hb u with ⟨hc,_⟩ | ⟨hd,_⟩ | ⟨_,_,⟨_,_,_⟩ | ⟨_,_⟩ | ⟨_,_,hv⟩⟩
    · exact .inl hc
    · exact .inr hd
    · omega
    · omega
    · exact False.elim (lt_asymm hv ((s.order_last _).mpr he))
  · rcases h b hb a ha u with ⟨hc,_⟩ | ⟨hd,_⟩ | ⟨_,_,⟨_,_,hv⟩ | ⟨_,_⟩ | ⟨_,_⟩⟩
    · have := (p.bounded _ hc).1; omega
    · have := (p.bounded _ hd).1; omega
    · exact False.elim (lt_asymm he ((s.symm.order_last _).mp hv))
    · omega
    · omega

/-- Only the points 0,1,2,3,7,8 and three tail bits are needed. -/
theorem reaches_22 {p : Data} (h : Packet p) (h0 : 0 ∈ p.S) (h1 : 1 ∈ p.S)
    (h2 : 2 ∈ p.S) (h3 : 3 ∈ p.S) (h7 : 7 ∈ p.S) (h8 : 8 ∈ p.S) :
    ∃ x ∈ p.S, 22 ≤ x := by
  by_contra! hsmall
  have force (a b : ℤ) (ha : a ∈ p.S) (hb : b ∈ p.S) (hl : 2*a < b)
      (k : ℕ) (r i j : ℤ) (hd : a = 2^k*i+r ∧ b = 2^k*j+r ∧ i%2 ≠ j%2)
      (he : bit p.e k r = i%2) : 2*b-a ∈ p.S ∨ 3*b-2*a ∈ p.S := by
    apply fork h ha hb hl
    rw [hd.1,hd.2.1,code_split p.e k r hd.2.2,he]
  have no (a b : ℤ) (ha : a ∈ p.S) (hl : 2*a < b ∧ 22 ≤ 2*b-a)
      (k : ℕ) (r i j : ℤ) (hd : a = 2^k*i+r ∧ b = 2^k*j+r ∧ i%2 ≠ j%2)
      (he : bit p.e k r = i%2) : b ∉ p.S := by
    intro hb
    rcases force a b ha hb hl.1 k r i j hd he with hc | hc <;>
      have := hsmall _ hc <;> omega
  rcases bit_cases p.e 0 0 with hf | hf
  · have h13 : (13:ℤ) ∉ p.S := no 0 13 h0 (by decide) 0 0 0 13 (by decide) hf
    have hg : bit p.e 1 1 = 1 := by
      apply (bit_cases p.e 1 1).resolve_left
      intro hg
      exact (force 1 7 h1 h7 (by decide) 1 1 0 3 (by decide) hg).elim h13
        (no 1 19 h1 (by decide) 1 1 0 9 (by decide) hg)
    have h14 : (14:ℤ) ∈ p.S :=
      (force 0 7 h0 h7 (by decide) 0 0 0 7 (by decide) hf).resolve_right
        (no 3 21 h3 (by decide) 1 1 1 10 (by decide) hg)
    have h12 : (12:ℤ) ∈ p.S :=
      (force 2 7 h2 h7 (by decide) 0 0 2 7 (by decide) hf).resolve_right
        (no 3 17 h3 (by decide) 1 1 1 8 (by decide) hg)
    rcases bit_cases p.e 1 0 with hh | hh
    · exact no 0 14 h0 (by decide) 1 0 0 7 (by decide) hh h14
    · exact no 2 12 h2 (by decide) 1 0 1 6 (by decide) hh h12
  · have h15 : (15:ℤ) ∈ p.S :=
      (force 1 8 h1 h8 (by decide) 0 0 1 8 (by decide) hf).resolve_right
        (fun hx => not_lt_of_ge (by decide) (hsmall _ hx))
    have h13 : (13:ℤ) ∈ p.S :=
      (force 3 8 h3 h8 (by decide) 0 0 3 8 (by decide) hf).resolve_right
        (no 1 18 h1 (by decide) 0 0 1 18 (by decide) hf)
    rcases bit_cases p.e 1 1 with hh | hh
    · exact no 1 15 h1 (by decide) 1 1 0 7 (by decide) hh h15
    · exact no 3 13 h3 (by decide) 1 1 1 6 (by decide) hh h13

namespace Witness

def hit (e : Preference) (x y : ℤ) := (List.range 7).any fun k =>
  decide (x % 2^k = y % 2^k ∧ x / 2^k % 2 ≠ y / 2^k % 2 ∧
    x / 2^k % 2 = e k (x % 2^k) % 2)

theorem precedes {e : Preference} {x y : ℤ} (h : hit e x y = true) : code e x < code e y := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  obtain ⟨hr, hd, he⟩ := of_decide_eq_true hk
  let r := x % 2^k
  have hm : (0:ℤ) < 2^k := by positivity
  have hh := (code_split e k r hd).mpr ((bit_canonical e k
    (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)) ▸ he)
  rw [show (2:ℤ)^k*(x/2^k)+r = x by
        exact (add_comm _ _).trans (Int.emod_add_mul_ediv _ _),
      show (2:ℤ)^k*(y/2^k)+r = y by
        unfold r
        rw [hr]
        exact (add_comm _ _).trans (Int.emod_add_mul_ediv _ _)] at hh
  exact hh

def Check (w : List ℤ) (e : Preference) (a b : ℤ) : Prop :=
  let c := 2*b-a
  let d := 3*b-2*a
  w.idxOf a < w.idxOf b →
    (c ∈ w ∧ w.idxOf c < w.idxOf b) ∨
    (d ∈ w ∧ w.idxOf d < w.idxOf c) ∨
    (c ∉ w ∧ d ∉ w ∧ ((c < 0 ∧ d < 0 ∧ hit e c d = true) ∨
      (0 ≤ c ∧ d < 0) ∨ (0 ≤ c ∧ 0 ≤ d ∧ hit e d c = true)))

instance (w : List ℤ) (e : Preference) (a b : ℤ) : Decidable (Check w e a b) := by
  unfold Check; infer_instance

def make (w : List ℤ) (e : Preference) (h : ∀ x ∈ w, 0 ≤ x ∧ x ≤ 58) : Data where
  S := {x | x ∈ w}
  r := fun x => w.idxOf x
  e := e
  cap := 58+w.length
  bounded := by
    intro x hx
    have := h _ hx
    have : w.idxOf x < w.length := List.idxOf_lt_length_iff.mpr hx
    omega
  inj := by
    intro x hx y hy he
    exact (List.idxOf_inj hx).mp he

variable {w : List ℤ} {e : Preference} {h : ∀ x ∈ w, 0 ≤ x ∧ x ≤ 58}

theorem checked (hc : ∀ a ∈ w, ∀ b ∈ w, Check w e a b) : Packet (make w e h) := by
  intro a ha b hb hab
  rcases hc a ha b hb hab with u | ⟨hd,hu⟩ | ⟨hn,hm,ht⟩
  · exact .inl u
  · exact .inr (.inl ⟨hd,fun _ => hu⟩)
  · refine .inr (.inr ⟨hn,hm,?_⟩)
    rcases ht with ⟨x,y,hz⟩ | h | ⟨x,y,hz⟩
    · exact .inl ⟨x,y,precedes hz⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨x,y,precedes hz⟩)

theorem cover (hc : ∀ i ∈ List.range 9, (i:ℤ) ∈ w) : Covers (make w e h) 9 := by
  intro x hx hx'
  change x ∈ w
  simpa [show (x.toNat:ℤ) = x by omega] using hc x.toNat (List.mem_range.mpr (by omega))

def long : List ℤ := [10,42,58,26,34,2,18,22,6,14,8,0,4,12,1,5,3,7]
def firstPref : Preference := fun k r =>
  if (k,r) ∈ ([(1,0),(3,0),(3,2),(4,6),(5,2),(5,26)] : List (ℕ × ℤ)) then 1 else 0
def tailPref : Preference := fun k r => if k = 0 ∨ (k,r) = (2,2) then 0 else 1
def longData := make long tailPref (by decide)

set_option maxHeartbeats 3200000 in
theorem long_ok : Covers longData 9 ∧ Packet longData ∧ SortedBy longData firstPref := by
  refine ⟨cover (by decide),checked (by decide +kernel),?_⟩
  have hn : ∀ a ∈ long, ∀ b ∈ long, long.idxOf b < long.idxOf a →
      hit firstPref b a = true := by decide +kernel
  intro a ha b hb hl
  have hne : a ≠ b := fun he => ne_of_lt hl (congrArg (code firstPref) he)
  have := longData.inj.ne ha hb hne
  exact (lt_or_gt_of_ne this).resolve_right (fun hs => lt_asymm hl (precedes (hn a ha b hb hs)))

def short : List ℤ := [0,4,2,1,22,12,10,6,3,14,8,7,5]
def shortData := make short (fun k _ => if k = 0 then 0 else 1) (by decide)

set_option maxHeartbeats 3200000 in
theorem short_ok : Covers shortData 9 ∧ Packet shortData ∧ ∀ x ∈ shortData.S, x ≤ 22 := by
  exact ⟨cover (by decide),checked (by decide +kernel),(by decide : ∀ x ∈ short, x ≤ 22)⟩

end Witness
end Packets

/-- Independent binary preferences, one for the packet and one for the
tail, still permit at most nine consecutive points starting at zero. -/
theorem sharp_binary_packet :
    IsGreatest {n : ℕ | ∃ (p : Packets.Data) (q : Preference), Packets.Covers p n ∧
      Packets.Packet p ∧ Packets.SortedBy p q} 9 := by
  refine ⟨⟨_,_,Packets.Witness.long_ok⟩,?_⟩
  rintro n ⟨_,_,hn,hp,hq⟩
  exact Packets.BitPacket.at_most_nine hn hp hq

/-- With arbitrary order, the least possible maximum entry for width
nine is 22. This theorem places no upper bound on the width. -/
theorem sharp_packet_radius :
    IsLeast {B : ℤ | ∃ p : Packets.Data, Packets.Covers p 9 ∧ Packets.Packet p ∧
      ∀ x ∈ p.S, x ≤ B} 22 := by
  refine ⟨⟨_,Packets.Witness.short_ok⟩,?_⟩
  rintro B ⟨_,hn,hp,hs⟩
  obtain ⟨x,hx,hx'⟩ := Packets.reaches_22 hp
    (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide))
    (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide))
    (hn _ (by decide) (by decide)) (hn _ (by decide) (by decide))
  exact hx'.trans (hs _ hx)

end Erdos195
