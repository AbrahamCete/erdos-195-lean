import Erdos195.Collision
import Erdos195.Five

/-!
# Consequences of the island construction

One and the same enumeration has finite interaction components, a
prescribed initial exclusion of valuations, arbitrarily large common
gaps in magnitudes and depths, and no length-five progression. Its exact
spectrum of odd parts is all odd integers greater than one.
-/

namespace Erdos195

namespace Island

def Four (f : ℕ ≃ ℤ) (a b : ℤ) : Prop :=
  f.symm a < f.symm b ∧ f.symm b < f.symm (2*b-a) ∧ f.symm (2*b-a) < f.symm (3*b-2*a)

def Points (a b : ℤ) : Set ℤ := {a,b,2*b-a,3*b-2*a}

structure Profile (T : ℕ) (g : ℕ → ℕ) (f : ℕ ≃ ℤ) (L U : ℕ → ℕ) : Prop where
  start : T < L 0
  gap : ∀ i, L i ≤ U i ∧ U i + g (U i) < L (i+1)
  locate : ∀ a b, Four f a b → ∃ i, Bounds (L i) (U i) a b ∧
    ((i%2 = 0 ∧ 0 ≤ b ∧ 2*b-a < 0) ∨ (i%2 = 1 ∧ b < 0 ∧ 0 ≤ 2*b-a))
  occurs : ∀ q : ℕ, 3 ≤ q → q%2 = 1 → ∀ i, 2*q+9 ≤ i → ∃ a b,
    (b-a).natAbs = 2^(L i+1)*q ∧
      ((i%2 = 0 ∧ b < a) ∨ (i%2 = 1 ∧ a < b)) ∧ Four f a b

variable {T : ℕ} {g : ℕ → ℕ} {f : ℕ ≃ ℤ} {L U : ℕ → ℕ} {a b : ℤ}

theorem Bounds.all {l u : ℕ} (h : Bounds l u a b) {x : ℤ} (hx : x ∈ Points a b) :
    Inside l u x := by
  simp only [Points, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact h.first
  · exact h.second
  · exact h.third
  · exact h.last

theorem odd_unique {i j q r : ℕ} (hq : q%2 = 1) (hr : r%2 = 1)
    (he : 2^i*q = 2^j*r) : i = j ∧ q = r := by
  have le (u v x y : ℕ) (hy : y%2 = 1) (hh : 2^u*x = 2^v*y) : u ≤ v := by
    by_contra! h
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [hn,pow_add,pow_succ,mul_assoc,mul_assoc] at hh
    have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^v) hh
    omega
  have h := le_antisymm (le i j q r hr he) (le j i r q hq he.symm)
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) he⟩

namespace Profile

variable (p : Profile T g f L U)

include p

theorem left_mono : StrictMono L := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := p.gap i
  omega

theorem right_mono : StrictMono U := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := p.gap i
  have := (p.gap (i+1)).1
  omega

/-- No ordered four straddles the cut at U i; no point of any four
is in the following gap. This works at every i. -/
theorem fence (i : ℕ) (h : Four f a b) :
    (∀ x ∈ Points a b, x.natAbs ≤ U i) ∨
    (∀ x ∈ Points a b, U i + g (U i) < x.natAbs) := by
  obtain ⟨j,hb,_⟩ := p.locate _ _ h
  rcases le_or_gt j i with hj | hj
  · exact .inl (fun _ hx => (hb.all hx).2.trans (p.right_mono.monotone hj))
  · exact .inr (fun _ hx => (p.gap i).2.trans_le
      ((p.left_mono.monotone (Nat.succ_le_of_lt hj)).trans (hb.all hx).1))

/-- The gap bands are genuine finite barriers: each point has a finite
neighbourhood closed under following any number of incident fours. -/
theorem component (z : ℤ) : ∃ S : Set ℤ, S.Finite ∧ z ∈ S ∧
    ∀ a b, Four f a b → ∀ x ∈ Points a b, x ∈ S → Points a b ⊆ S := by
  let i := z.natAbs
  have h : i ≤ U i := p.right_mono.id_le i
  refine ⟨Set.Icc (-(U i : ℤ)) (U i), Set.finite_Icc _ _, Set.mem_Icc.mpr ?_,?_⟩
  · unfold i at *
    omega
  · intro a b hab x hx he y hy
    rcases p.fence i hab with ha | ha
    · exact Set.mem_Icc.mpr (by have := ha y hy; omega)
    · have := ha x hx
      have := Set.mem_Icc.mp he
      omega

theorem step (h : Four f a b) {j q : ℕ} (ho : q%2 = 1)
    (he : (b-a).natAbs = 2^j*q) : T < j ∧ 3 ≤ q ∧ ∃ i,
      L i ≤ j ∧ j ≤ U i ∧ Bounds (L i) (U i) a b := by
  obtain ⟨i,hb,_⟩ := p.locate _ _ h
  obtain ⟨k,r,hk,hu,hr,hro,he'⟩ := hb.depth
  obtain ⟨rfl,rfl⟩ := odd_unique ho hro (he.symm.trans he')
  exact ⟨p.start.trans_le ((p.left_mono.monotone (Nat.zero_le i)).trans hk),hr,
    i,hk,hu,hb⟩

theorem no_power_two (h : Four f a b) (j : ℕ) : (b-a).natAbs ≠ 2^j := by
  intro he
  have hh := (p.step h (q := 1) (j := j) (by decide) (by simpa using he)).2.1
  omega

theorem finite_at_depth (j : ℕ) :
    {w : ℤ × ℤ | Four f w.1 w.2 ∧ ∃ q : ℕ, q%2 = 1 ∧ (w.2-w.1).natAbs = 2^j*q}.Finite := by
  have h := Set.finite_Icc (-(U j:ℤ)) (U j:ℤ)
  apply (h.prod h).subset
  rintro ⟨x,y⟩ ⟨hw,q,hq,he⟩
  obtain ⟨_,_,i,hi,_,hb⟩ := p.step hw hq he
  have hle : U i ≤ U j := p.right_mono.monotone ((p.left_mono.id_le i).trans hi)
  have hx := hb.first.2
  have hy := hb.second.2
  exact ⟨Set.mem_Icc.mpr (by omega),Set.mem_Icc.mpr (by omega)⟩

theorem mixed (h : Four f a b) : (0 ≤ b ∧ 2*b-a < 0) ∨ (b < 0 ∧ 0 ≤ 2*b-a) := by
  obtain ⟨_,_,h | h⟩ := p.locate _ _ h
  · exact .inl h.2
  · exact .inr h.2

theorem no_five (k : ℕ) (hk : 5 ≤ k) : ¬ HasMonotoneAP f k := by
  rintro ⟨l,hap,hp⟩
  obtain ⟨hl, a, d, he⟩ := signed_ap hap
  rw [List.length_map] at hl
  have h (i j : ℕ) (hij : i < j) (hj : j ≤ 4) :
      f.symm (a+i*d) < f.symm (a+j*d) := by
    rw [← he i (by simp; omega), ← he j (by simp; omega), List.getElem_map, List.getElem_map,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact List.pairwise_iff_getElem.mp hp i j (by omega) (by omega) hij
  have h₁ := h 0 1 (by decide) (by decide)
  have h₂ := h 1 2 (by decide) (by decide)
  have h₃ := h 2 3 (by decide) (by decide)
  have h₄ := h 3 4 (by decide) (by decide)
  norm_num at h₁ h₂ h₃ h₄
  have hu := p.mixed (a := a) (b := a+d) (by
    unfold Four
    rw [show 2*(a+d)-a = a+2*d by omega,show 3*(a+d)-2*a = a+3*d by omega]
    exact ⟨h₁,h₂,h₃⟩)
  have hv := p.mixed (a := a+d) (b := a+2*d) (by
    unfold Four
    rw [show 2*(a+2*d)-(a+d) = a+3*d by omega,show 3*(a+2*d)-2*(a+d) = a+4*d by omega]
    exact ⟨h₂,h₃,h₄⟩)
  omega

end Profile
end Island

open Island in
/-- A single enumeration with all the stated restrictions, including
the exact lower witnesses in sufficiently late islands. -/
theorem island_spectrum (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ), Profile T g f L U := by
  obtain ⟨c⟩ := chain_exists T g
  obtain ⟨f,hf⟩ := enumerate_ranking _ c.inj
  have h (x y : ℤ) : f.symm x < f.symm y ↔ c.rank x < c.rank y := by
    refine ⟨fun h => by simpa using hf h, fun h => ?_⟩
    by_contra! hg
    have hs : StrictMono (fun n => c.rank (f n)) := fun _ _ ht => hf ht
    exact h.not_ge (by simpa using hs.monotone hg)
  refine ⟨f,c.left,c.right,c.start,c.gaps,?_,?_⟩
  · rintro a b ⟨h₁,h₂,h₃⟩
    exact c.classify ((h _ _).mp h₁) ((h _ _).mp h₂) ((h _ _).mp h₃)
  · intro q hq ho i hi
    obtain ⟨a,b,he,hs,h₁,h₂,h₃⟩ := c.occurs q hq ho i hi
    have hk : c.left i+1 = cut T g (c.s i) := by unfold Chain.left cut; omega
    exact ⟨a,b,by rwa [hk],hs,(h _ _).mpr h₁,(h _ _).mpr h₂,(h _ _).mpr h₃⟩

end Erdos195
