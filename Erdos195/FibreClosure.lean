import Erdos195.Tape

/-!
# Closing two signed envelopes under finite-rank descent

A demand at a shallow split is allowed to be arbitrarily large, with
no monotonicity assumption. In the one-sided version the negative sweep
uses an upper bound on the entire positive batch, not just the old tape.
-/

namespace Erdos195.Fibre

open Ray

/-- Finite downward closure for any finitely bounded fan of requests. -/
theorem descend (A : Set ℤ) (r B : ℤ → ℕ) {S : Set ℤ} (hs : S.Finite) (ha : S ⊆ A) :
    ∃ F : Set ℤ, F.Finite ∧ S ⊆ F ∧ F ⊆ A ∧
      ∀ x ∈ F, ∀ z ∈ A, r z < r x → z.natAbs ≤ B x → z ∈ F := by
  classical
  suffices ∀ n : ℕ, ∀ S : Set ℤ, S.Finite → S ⊆ A → (∀ x ∈ S, r x ≤ n) →
      ∃ F : Set ℤ, F.Finite ∧ S ⊆ F ∧ F ⊆ A ∧
        ∀ x ∈ F, ∀ z ∈ A, r z < r x → z.natAbs ≤ B x → z ∈ F from
    this (hs.toFinset.sup r) S hs ha (fun _ hx => Finset.le_sup (hs.mem_toFinset.mpr hx))
  intro n
  induction n with
  | zero =>
    exact fun S hf ht hn => ⟨S,hf,Set.Subset.rfl,ht,fun x hx z _ hr _ => by
      have := hn x hx
      omega⟩
  | succ n ih =>
    intro S hf ht hn
    let N := hf.toFinset.sup B
    let T := {z : ℤ | z ∈ A ∧ z.natAbs ≤ N ∧ r z ≤ n}
    have hT : T.Finite := (Set.finite_Icc (-(N:ℤ)) N).subset (by
      rintro z ⟨_,hz,_⟩
      exact Set.mem_Icc.mpr (by omega))
    obtain ⟨E,hf',ht',he,hc⟩ := ih T hT (fun _ hz => hz.1) (fun _ hz => hz.2.2)
    refine ⟨S ∪ E,hf.union hf',Set.subset_union_left,Set.union_subset ht he,?_⟩
    rintro x (hx | hx) z hz hr hb
    · have hB : B x ≤ N := Finset.le_sup (hf.mem_toFinset.mpr hx)
      have := hn x hx
      exact .inr (ht' ⟨hz,hb.trans hB,by omega⟩)
    · exact .inr (hc _ hx z hz hr hb)

abbrev Gauge := ℕ → ℕ → ℕ

def view (half : Bool) (x : ℤ) : ℕ := if half then x.toNat else x.natAbs

def fee (half : Bool) (g : Gauge) (K : ℕ) (x : ℤ) :=
  (Finset.range K).sup fun k => g k (view half x)

def cost (h : Bool) (g : Gauge) (M K : ℕ) (x : ℤ) :=
  4*view h x + M + fee h g K x

/-- The extra rank bit controls the comparison of the first and third
terms, not only the split of adjacent terms. -/
noncomputable def rank (e : Preference) (K : ℕ) := index e (K+1)

structure Envelope (h : Bool) (g : Gauge) (e : Preference) (M K : ℕ) where
  F : Set ℤ
  P : ℕ
  finite : F.Finite
  cover : ∀ x : ℤ, x.natAbs ≤ 5*M+3 → x ∈ F
  bound : ∀ x ∈ F, x ≤ (P:ℤ)
  close : ∀ b ∈ F, ∀ z : ℤ, rank e K z < rank e K b →
    z ≤ (cost h g M K b : ℤ) →
    -z ≤ (4*(b.natAbs:ℤ) + M + fee h g K b + if h then (P:ℤ) else 0) → z ∈ F

theorem envelope_exists (h : Bool) (g : Gauge) (e : Preference) (M K : ℕ) :
    Nonempty (Envelope h g e M K) := by
  let R := 5*M+3
  let r := rank e K
  let S := Set.Icc (-(R:ℤ)) R
  have hs : S.Finite := Set.finite_Icc _ _
  have small : ∀ x : ℤ, x.natAbs ≤ 5*M+3 → x ∈ S := by
    intro x hx
    exact Set.mem_Icc.mpr (by unfold R; omega)
  cases h with
  | false =>
    obtain ⟨F,hf,hS,_,hc⟩ := descend Set.univ r (cost false g M K) hs (Set.subset_univ _)
    obtain ⟨P,hP⟩ := finite_bound hf
    refine ⟨⟨F,P,hf,fun x hx => hS (small x hx),fun x hx => by have := hP x hx; omega,?_⟩⟩
    intro b hb z hr hu hl
    apply hc b hb z (Set.mem_univ _) hr
    simp only [cost,view,Bool.false_eq_true,↓reduceIte] at hu hl ⊢
    omega
  | true =>
    obtain ⟨U,hu,hU,_,hc⟩ := descend (Set.Ici 0) r (cost true g M K)
      (Set.finite_Icc 0 ((R+M+fee true g K 0:ℕ):ℤ)) Set.Icc_subset_Ici_self
    obtain ⟨P,hP⟩ := finite_bound hu
    let B (b : ℤ) := 4*b.natAbs + M + fee true g K b + P
    let N := hu.toFinset.sup B
    obtain ⟨V,hv,hV,hv',hd⟩ := descend (Set.Iio 0) r B
      ((Set.finite_Icc (-((R+N:ℕ):ℤ)) 0).inter_of_left
        (Set.Iio 0)) Set.inter_subset_right
    refine ⟨⟨U ∪ V,P,hu.union hv,?_,?_,?_⟩⟩
    · intro x hx
      rcases le_or_gt 0 x with hp | hn
      · exact .inl (hU (Set.mem_Icc.mpr (by unfold R; omega)))
      · exact .inr (hV ⟨Set.mem_Icc.mpr (by unfold R; omega),hn⟩)
    · rintro x (hx | hx)
      · have := hP x hx
        omega
      · have : x < 0 := hv' hx
        omega
    · intro b hb z hr hz hz'
      rcases le_or_gt 0 z with hp | hn
      · left
        rcases hb with hb | hb
        · exact hc b hb z hp hr (by omega)
        have hnb : b < 0 := hv' hb
        have he : fee true g K b = fee true g K 0 := by
          simp [fee,view,Int.toNat_of_nonpos hnb.le]
        simp only [cost,view,↓reduceIte,Int.toNat_of_nonpos hnb.le,he] at hz
        exact hU (Set.mem_Icc.mpr (by omega))
      · right
        simp only [↓reduceIte] at hz'
        rcases hb with hb | hb
        · have hbn : B b ≤ N := Finset.le_sup (hu.mem_toFinset.mpr hb)
          unfold B at hbn
          exact hV ⟨Set.mem_Icc.mpr (by omega),hn⟩
        · exact hd b hb z hn hr (by unfold B; omega)

end Erdos195.Fibre
