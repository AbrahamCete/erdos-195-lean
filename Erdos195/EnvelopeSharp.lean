import Erdos195.Reproduce

/-! # The constant 21 in signed-envelope descent is sharp

The lower example is only a support with a preference. It does not claim
that any ordering of this support meets stronger four-free invariants.
-/

namespace Erdos195
namespace Envelope

def Realizable (n : ℕ) : Prop :=
  ∃ (S : ℤ → Prop) (e : Preference) (B : ℕ), Full n S ∧
    (∀ x, S x → x.natAbs ≤ B) ∧ (∀ a b, code e a < code e b → Rule n S a b)

theorem bound {n : ℕ} (h : Realizable n) : n ≤ 20 := by
  obtain ⟨S, e, B, hf, hb, hr⟩ := h
  by_contra hn
  have hc : Full 21 S := fun x hx hx' => hf x hx (by omega)
  have hl : Laws 21 S (bit e) := by
    intro k r i j hd he
    rw [show bit e k r % 2 = bit e k r by have := bit_cases e k r; omega] at he
    have hh := hr _ _ ((code_split e k r hd).mpr he)
    generalize 2^k*i+r = a, 2^k*j+r = b at *
    refine ⟨?_,hh.2.1,?_⟩
    · intro ha hab hs
      rcases lt_or_ge a (n:ℤ) with hw | hw
      · exact hf a (by omega) hw
      · exact hh.1 hw hab hs
    · intro h₁ h₂ ha hb
      rcases lt_or_ge (2*b-a) (n:ℤ) with hw | hw
      · exact Or.inl (hf _ (by omega) hw)
      · exact hh.2.2 hw h₂ ha hb
  obtain ⟨x, y, hx, hy, hxy⟩ := spreads hc hl (2*B)
  have := hb x hx
  have := hb y hy
  omega

namespace Witness

def support : List ℤ :=
  [-364,-236,-204,-172,-140,-124,-108,-76,-68,-60,-44,-36,-32,-28,-20,-16,-12,-10,-8,
    -4,-2,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23,27,29,31,35,
    39,47,51,55,63,79,87,95,127,143,159,191,223,255,383]

def pref : Preference := fun k r =>
  if (k,r) ∈ ([(2,0),(2,2),(3,3),(4,4),(4,6),(4,8),(4,12),(4,14),
    (5,0),(5,12),(5,15),(5,16),(7,4)] : List (ℕ × ℤ)) then 0 else 1

/-- A positive answer explicitly exhibits a splitting bit. -/
def win (x y : ℤ) := (List.range 10).any fun k =>
  decide (x % 2^k = y % 2^k ∧ x / 2^k % 2 ≠ y / 2^k % 2 ∧
    x / 2^k % 2 = pref k (x % 2^k) % 2)

theorem precedes {x y : ℤ} (h : win x y = true) : code pref x < code pref y := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  obtain ⟨hr, hd, he⟩ := of_decide_eq_true hk
  let r := x % 2^k
  have hm : (0:ℤ) < 2^k := by positivity
  have hh := (code_split pref k r hd).mpr ((bit_canonical pref k
    (Int.emod_nonneg _ hm.ne') (Int.emod_lt_of_pos _ hm)) ▸ he)
  rw [show (2:ℤ)^k*(x/2^k)+r = x by
        exact (add_comm _ _).trans (Int.emod_add_mul_ediv _ _),
      show (2:ℤ)^k*(y/2^k)+r = y by
        unfold r
        rw [hr]
        exact (add_comm _ _).trans (Int.emod_add_mul_ediv _ _)] at hh
  exact hh

set_option maxHeartbeats 3200000 in
theorem right : ∀ b ∈ support, ∀ i ∈ List.range (b.toNat - 20),
    (i:ℤ)+20 ∈ support ∨ win b (i+20) = true := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem left : ∀ a ∈ support, ∀ i ∈ List.range ((-a).toNat - 1),
    -(i:ℤ)-1 ∈ support ∨ win (-(i:ℤ)-1) a = true := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem fork : ∀ a ∈ support, ∀ b ∈ support, 20 ≤ 2*b-a → 2*a-b < 0 →
    2*b-a ∈ support ∨ 2*a-b ∈ support ∨ win b a = true := by decide +kernel

theorem ok : Realizable 20 := by
  refine ⟨(· ∈ support), pref, 383, ?_, ?_, ?_⟩
  · have hh : ∀ i ∈ List.range 20, (i:ℤ) ∈ support := by decide +kernel
    intro x hx hx'
    simpa [show (x.toNat:ℤ) = x by omega] using hh x.toNat (List.mem_range.mpr (by omega))
  · exact (by decide +kernel : ∀ x ∈ support, x.natAbs ≤ 383)
  · intro a b hab
    refine ⟨?_, ?_, ?_⟩
    · intro ha hb h
      have hh := right b h (a-20).toNat (List.mem_range.mpr (by omega))
      rw [show ((a-20).toNat:ℤ)+20 = a by omega] at hh
      exact hh.resolve_right (fun hw => lt_asymm hab (precedes hw))
    · intro ha hb h
      have hh := left a h (-b-1).toNat (List.mem_range.mpr (by omega))
      rw [show -((-b-1).toNat:ℤ)-1 = b by omega] at hh
      exact hh.resolve_right (fun hw => lt_asymm hab (precedes hw))
    · intro hc hd ha hb
      exact (fork a ha b hb hc hd).imp_right
        (fun hh => hh.resolve_right (fun hw => lt_asymm hab (precedes hw)))

end Witness
end Envelope

/-- Exact maximum length of the initial interval in the order-free
two-ray support problem. -/
theorem sharp_envelope : IsGreatest {n : ℕ | Envelope.Realizable n} 20 :=
  ⟨Envelope.Witness.ok, fun _ h => Envelope.bound h⟩

end Erdos195
