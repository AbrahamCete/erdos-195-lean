import Erdos195.PivotOrchard

/-!
# An unconditional price-or-obstructions theorem

The dichotomy needs closure of the finite cut only. In particular it
also applies to every prefix of a four-free enumeration, without any
restriction on its eventual continuation.
-/

namespace Erdos195.Pivot

open Finset

abbrev Signature (W : ℕ) := (Tag W → Bool) × (Tag W → Tag W → Bool)

noncomputable def signature (p : Ranking) (n W T : ℕ) : Signature W := by
  classical
  exact (fun a => decide (FitsTag p n T a),
    fun a b => decide (Demand p n (a.point T) (b.point T)))

private theorem equivalent {p : Ranking} {n W T U : ℕ}
    (h : signature p n W T = signature p n W U) :
    (∀ a : Tag W, FitsTag p n T a ↔ FitsTag p n U a) ∧ SameDemands p n W T U := by
  classical
  constructor
  · intro a
    simpa [signature] using congrArg (fun c : Signature W => c.1 a) h
  · intro a b
    simpa [signature] using congrArg (fun c : Signature W => c.2 a b) h

private theorem scale_gap {b Q H z w : ℕ} (hz : z < H) (hw : w < H)
    (ht : 295*(Q*H) < Q*(b+z)) :
    295*((Q*(b+w):ℕ)-(Q*(b+z):ℕ):ℤ).natAbs < Q*(b+z) := by
  have ha := Nat.mul_le_mul_left Q hz.le
  have hb := Nat.mul_le_mul_left Q hw.le
  simp only [Nat.mul_add] at ht ⊢
  omega

/-- Either m old arithmetic progressions near or beyond the fivefold
radius, or m disjoint arithmetic progressions of scales with the same
two-lane obstruction. The latter have pairwise disjoint endpoint shells. -/
theorem harvest (k : ℕ) (hk : 0 < k) :
    ∃ W C : ℕ, 0 < W ∧ 0 < C ∧ ∀ {p : Ranking}, Function.Injective p →
      ∃ B, ∀ {n R m : ℕ}, 0 < m → B+C*m ≤ R → Covers p n R → Closed p n →
        Halo p n k R m C ∨ Orchard p n k R m W C := by
  obtain ⟨W,hw,ho⟩ := stencil
  obtain ⟨L,H,_,_,hp⟩ := parallel k hk (Signature W)
  let Q : ℕ := 2^W
  have hq : 0 < Q := by unfold Q; positivity
  let C := price W Q L H+12*(295*(Q*H))
  have hl : price W Q L H ≤ C := Nat.le_add_right _ _
  refine ⟨W,C,hw,lt_of_lt_of_le (by unfold price; omega) hl,?_⟩
  intro p hi
  obtain ⟨B,hB⟩ := separated hi W
  refine ⟨12*(B+1)+12*Q+W+1,?_⟩
  intro n R m hm h hr hc
  have hh : 12*(B+1+295*(Q*(H*m)))+12*Q+W+1+price W Q L H*m ≤ R := by
    unfold C at h
    rw [Nat.add_mul,Nat.mul_assoc 12, Nat.mul_assoc 295, Nat.mul_assoc Q] at h
    omega
  obtain ⟨b,hb⟩ := budget hq hm hh
  let S := fun z : ℕ => Q*(b+z)
  have he (z) (hz : z < H*m) : 12*S z+W ≤ R ∧ 5*R+W ≤ 60*S z+C*m :=
    ⟨(hb z hz).2.1,(hb z hz).2.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right m hl) _)⟩
  have sep (z) (hz : z < H*m) : Separated p W (S z) :=
    hB _ (by have := (hb _ hz).1; unfold S; omega)
  obtain ⟨d,c,X,hd,hdL,hx,hy,hz⟩ := hp m (fun z => signature p n W (S z))
  have hd' : 295*Q*d ≤ C := by
    apply le_trans _ hl
    have := Nat.mul_le_mul_left (295*Q) hdL
    unfold price
    omega
  let Z := Footprint k d X
  have hz' (z : ℕ) (h : z ∈ Z) : z < H*m ∧ signature p n W (S z) = c := by
    obtain ⟨x,hm,j,hj,rfl⟩ := h
    exact hz x hm j hj
  have eq (z : ℕ) (h : z ∈ Z) (w : ℕ) (h' : w ∈ Z) :=
    equivalent ((hz' z h).2.trans (hz' w h').2.symm)
  by_cases hit : ∃ z ∈ Z, Outlier p n W (S z)
  · obtain ⟨z,ht,i,u,hi₀,hi₁,hu₀,hu₁,hold⟩ := hit
    let a : Tag W := (⟨i,mem_Icc.mpr (by omega)⟩,⟨u.toNat,by omega⟩)
    have hf : FitsTag p n (S z) a := by
      refine ⟨hi₀,?_⟩
      change p (i*S z+↑u.toNat) < n
      rwa [Int.toNat_of_nonneg hu₀]
    refine Or.inl (inflate (c := a) hk hm hq hd hd' hx hy he ?_)
    intro x hxx j hj
    exact ⟨(hz x hxx j hj).1,((eq z ht _ ⟨x,hxx,j,hj,rfl⟩).1 a).mp hf⟩
  refine Or.inr (Balanced.pack (X := X) (b := b) (d := d) ⟨hd,?_,hx,hy,?_,?_⟩)
  · rw [Nat.mul_assoc] at hd'
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 295)).trans hd'
  · intro z ht
    have h₀ := (hz' z ht).1
    have h₁ := sep z h₀
    exact ⟨h₁.1,(he z h₀).1,(he z h₀).2,
      (hit_or_fork ho hi hc (dvd_mul_right _ _) h₁ hr (he z h₀).1).resolve_left
        (fun hh => hit ⟨z,ht,hh⟩)⟩
  · intro z ht w hu
    have h₀ := (hz' z ht).1
    have h₁ := (hz' w hu).1
    exact ⟨(eq z ht w hu).2,scale_gap (Q := Q) h₀ h₁
      (by have := (hb _ h₀).1; omega)⟩

end Erdos195.Pivot
