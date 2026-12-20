import Erdos195.StackNet

/-! # One high centre simultaneously usable in every low residue -/

namespace Erdos195.Stack

structure Kit (K s m L : ℕ) (V R : ℤ) : Prop extends Size K s m where
  cover : 2^L*s ≤ m
  start : 1 ≤ V
  big : 64 ≤ R

namespace Tower

variable {K s m k L t n : ℕ} {V R T j H U b : ℤ}
  {F : ℤ → ℤ → Prop} {P : ℤ → Prop} {v : Tower K V R}

def Rich (v : Tower K V R) (n : ℕ) (T : ℤ) (k m : ℕ) (F : ℤ → ℤ → Prop) (b : ℤ) :=
  ∀ r : ℤ, Supply (14*m) (fun a => v.Part n (Shell V T) k r a ∧ ¬F a b)

theorem Low.rich (h : v.Low n T k m) (c : Kit K s m L V R) (hk : k ≤ L)
    (thin : Thin K F) :
    ∃ E : Finset ℤ, E.card ≤ m ∧ ∀ b, b ∉ E → v.Rich n T k m F b := by
  classical
  choose A ha f using h
  choose W hw he using fun r => few thin c.toSize (A := A r) (ha r).le
  let q : ℤ := 2^k
  have hq : 0 < q := by unfold q; positivity
  let Z := Finset.Ico 0 q
  have hz : Z.card = 2^k := by
    simp only [Z,Int.card_Ico,sub_zero,q]
    exact_mod_cast Int.toNat_natCast ((2:ℕ)^k)
  have z := (union_bound Z W (fun r _ => hw r)).trans
    (Nat.mul_le_mul_right _ (hz.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)))
  refine ⟨_,z.trans c.cover,?_⟩
  intro b hb r
  have hn : b ∉ W (r%q) := fun h₀ => hb (Finset.mem_biUnion.mpr
    ⟨r%q,Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩,h₀⟩)
  have hc := remaining (he (r%q) b hn)
  have hh := ha (r%q)
  apply supply (A := (A (r%q)).filter (fun a => ¬F a b)) (by omega)
  intro x hx
  obtain ⟨hx,hr⟩ := Finset.mem_filter.mp hx
  obtain ⟨hp,hu,i,hi⟩ := f _ x hx
  refine ⟨⟨hp,hu,i-r/q,?_⟩,hr⟩
  change _ = r+q*(i-r/q)
  change x = r%q+q*i at hi
  rw [hi,mul_sub]
  have := Int.emod_add_mul_ediv r q
  omega

theorem Rich.images (h : v.Rich t T (k+1) m F b) (hj : 0 ≤ j ∧ j < 2)
    (hb : H ≤ v.u b) (hu : v.u b ≤ U) (hv : 1 ≤ V)
    (hit : ∀ a, v.p a < t → Shell V T (v.u a) → a%2=j → ¬F a b → v.p (2*b-a) < n) :
    (v.down j).High n (2*H-T) (2*U) k m := by
  intro r
  apply (h (2*b-(2*r+j))).map (fun a => (2*b-a-j)/2)
  · rintro a ⟨⟨hp,he,hz⟩,hn⟩
    have hm : a%2=j := by have := hz.even; omega
    specialize hit a hp he hm hn
    obtain ⟨i,hi⟩ := hz
    have eq : 2*b-a=2*r+j+2^(k+1)*(-i) := by rw [hi]; ring
    obtain ⟨ht,hd⟩ := Slot.down (k := k) (t := r) (j := j) (a := 2*b-a) ⟨-i,eq⟩
    refine ⟨show v.p (2*((2*b-a-j)/2)+j) < n by rw [ht]; exact hit,?_,hd⟩
    change Shell _ _ (v.u (2*((2*b-a-j)/2)+j))
    rw [ht,v.third]
    unfold Shell at *
    omega
  · intro a a' ha ha' eq
    have := ha.1.2.2.even
    have := ha'.1.2.2.even
    omega

theorem returns (c : Kit K s m L V R) (hf : v.Floor n T)
    (hb : v.p b < n) (hp : P (v.u b)) (he : b%2≠j) (large : R*T ≤ v.u b)
    (a : ℤ) (ha : v.p a < n) (hu : Shell V T (v.u a)) (hi : a%2=j)
    (hn : ¬Hit v.p v.u V R j P a b) : v.p (2*b-a) < n := by
  have hv := c.start
  have hr := c.big
  have hs : Beacon.Safe v.p a b :=
    Classical.byContradiction (fun h => hn ⟨hi,he,hu.1,
      (mul_le_mul_of_nonneg_left hu.2 (by omega : 0 ≤ R)).trans large,hp,h⟩)
  rcases lt_or_gt_of_ne (v.inj.ne (show a ≠ b by omega)) with e|e
  · exact (hs.1 e).trans hb
  · have := hf _ ((hs.2 e).trans ha)
    rw [v.third] at this
    have hm := mul_le_mul_of_nonneg_right hr (by have := hu.1; have := hu.2; omega : 0 ≤ T)
    have := hu.1
    have := hu.2
    omega

end Tower
end Erdos195.Stack
