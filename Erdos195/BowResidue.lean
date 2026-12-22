import Erdos195.BowBlock

/-! # Passing from arbitrarily long half-lines to a single global residue bound -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

def Frugal (M C : ℕ) (P : ℤ → Prop) :=
  ∃ S : Finset ℤ, S.card ≤ C ∧ ∀ x : ℤ, ¬P x → x % (M:ℤ) ∈ S

variable {M C D : ℕ} {P R : ℤ → Prop}

theorem Frugal.global (mp : 0 < M) (h : ∀ Z : ℤ,
    ∃ S : Finset ℕ, S.card ≤ C ∧ ∀ n : ℕ, ¬P (Z-n) → n % M ∈ S) :
    Frugal M C P := by
  classical
  have pick (i : ℤ) : ∃ t : ℤ,
      (∃ x : ℤ, ¬P x ∧ x % (M:ℤ) = i) → ¬P t ∧ t % (M:ℤ) = i := by
    by_cases v : ∃ x : ℤ, ¬P x ∧ x % (M:ℤ) = i
    · obtain ⟨x,q⟩ := v;exact ⟨x,fun _ => q⟩
    exact ⟨0,fun r => False.elim (v r)⟩
  choose t g using pick
  let Z := (Ico (0:ℤ) (M:ℤ)).sup fun i => (t i).toNat
  obtain ⟨s,c,v⟩ := h Z
  refine ⟨s.image (fun i : ℕ => ((Z:ℤ)-i)%M),card_image_le.trans c,fun x b => ?_⟩
  let i := x%(M:ℤ)
  obtain ⟨a,u⟩ := g i ⟨x,b,rfl⟩
  have k : i ∈ Ico (0:ℤ) (M:ℤ) :=
    mem_Ico.mpr ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have z : (t i).toNat ≤ Z := le_sup (f := fun i => (t i).toNat) k
  let n := ((Z:ℤ)-t i).toNat
  have e : (Z:ℤ)-n=t i := by unfold n;omega
  refine mem_image.mpr ⟨n%M,v n (by rwa [e]),?_⟩
  rw [Int.natCast_emod,Int.sub_emod_emod,e,u]

theorem Frugal.both (h : Frugal M C P) (r : Frugal M D R) :
    Frugal M (C+D) (fun x => P x ∧ R x) := by
  classical
  obtain ⟨s,u,v⟩ := h
  obtain ⟨t,a,b⟩ := r
  refine ⟨s ∪ t,(card_union_le ..).trans (Nat.add_le_add u a),fun x z => ?_⟩
  by_cases q : P x
  · exact mem_union_right _ (b x (fun y => z ⟨q,y⟩))
  exact mem_union_left _ (v x q)

theorem Frugal.mirror (h : Frugal M C P) : Frugal M C (fun i => P (-i)) := by
  obtain ⟨s,u,v⟩ := h
  refine ⟨s.image (fun j => (0-j)%M),card_image_le.trans u,fun x q => ?_⟩
  exact mem_image.mpr ⟨_,v _ q,by rw [Int.sub_emod_emod,zero_sub,neg_neg]⟩

end Erdos195.Bow
