import Erdos195.Edges

/-! # It suffices to search a finite preference tree -/

namespace Erdos195

def Fits (p : Ranking) (n K : ℕ) : Prop :=
  ∀ x y, Demand p n x y → 2*(x.natAbs:ℤ) < 2^K ∧ 2*(y.natAbs:ℤ) < 2^K

def Inversion (p : Ranking) (n : ℕ) (e : Preference) (x y : ℤ) : Prop :=
  Demand p n x y ∧ code e x < code e y

structure FiniteSwaps (p : Ranking) (n K : ℕ) (e : Preference) : Prop where
  closed : Closed p n
  consistent : ∀ x y, Demand p n x y → ¬ Demand p n y x
  separate : ∀ x y z, Inversion p n e x y → Inversion p n e y z → False
  boundary : ∀ x y, Inversion p n e x y → p (2*y-x) < n ∧
    ∃ k < K, FirstBit e x y k ∧
      ∀ j, k < j → j < K → key e x j = true ∧ key e y j = false

variable {p : Ranking} {n K : ℕ} {e : Preference} {x y : ℤ}

theorem fits_of_radius {B : ℕ} (hB : ∀ a : ℤ, p a < n → a.natAbs ≤ B)
    (hK : 10*(B:ℤ) < 2^K) : Fits p n K := by
  rintro a b ⟨h,h',_⟩
  have := hB _ (h.trans h')
  have := hB _ h'
  omega

theorem fits_exists (hp : Function.Injective p) (n : ℕ) : ∃ K : ℕ, Fits p n K := by
  obtain ⟨B,hB⟩ := radius hp n
  exact ⟨10*B,fits_of_radius (B := B) (fun a ha => by
    by_contra! h
    exact not_lt_of_ge (hB a h.le) ha)
    (by exact_mod_cast (Nat.lt_two_pow_self (n := 10*B)))⟩

private theorem close_eq {m : ℤ} (hx : 2*(x.natAbs:ℤ) < m)
    (hy : 2*(y.natAbs:ℤ) < m) (he : x%m = y%m) : x = y := by
  rcases le_total y x with h | h
  · have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  · have := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega

theorem FirstBit.bounded (hne : x%2^K ≠ y%2^K) (h : code e x < code e y) :
    ∃ k < K, FirstBit e x y k := by
  obtain ⟨k,r,a,b,_,_,hd,rfl,rfl⟩ := first_split x y (fun he => h.ne (congrArg (code e) he))
  have hk : k < K := by
    by_contra! he
    obtain ⟨m,hm⟩ := pow_dvd_pow (2:ℤ) he
    apply hne
    rw [hm,add_comm _ r,add_comm _ r,mul_assoc,mul_assoc,
        Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]
  refine ⟨k,hk,fun j hj => (key_below e hj r a).trans (key_below e hj r b).symm,?_⟩
  have hb := (code_split e k r hd).mp h
  rw [key_at,key_at]
  simp [← hb,hd.symm]

theorem Fits.different (hf : Fits p n K) (h : Demand p n x y) : x%2^K ≠ y%2^K :=
  fun he => h.ne (close_eq (hf x y h).1 (hf x y h).2 he)

theorem SwapTest.finite (h : SwapTest p n e) (hf : Fits p n K) : FiniteSwaps p n K e := by
  refine ⟨h.1,fun x y hd => (h.2 x y hd).1,?_,?_⟩
  · intro a b c hab hbc
    exact ((h.2 _ _ hab.1).2 hab.2).1.disjoint ((h.2 _ _ hbc.1).2 hbc.2).1
  · intro a b hab
    obtain ⟨k,hk,he⟩ := FirstBit.bounded (hf.different hab.1) hab.2
    obtain ⟨hn,ho⟩ := (h.2 _ _ hab.1).2 hab.2
    exact ⟨ho,k,hk,he,fun j hj _ => he.boundary hn j hj⟩

namespace FiniteSwaps

/-- At every remaining node, all the endpoints for which a choice is
required are one and the same integer. The two roles cannot coincide. -/
theorem extend (h : FiniteSwaps p n K e) (hf : Fits p n K) :
    ∃ f : Preference, (∀ x j, j < K → key f x j = key e x j) ∧
      ∀ x y, Inversion p n e x y → ∀ j, K ≤ j → key f x j = true ∧ key f y j = false := by
  classical
  have helper (j : ℕ) (r : ℤ) : ∃ v : ℤ,
      (∀ a b, Inversion p n e a b → K ≤ j → a%2^j = r → a/2^j%2 ≠ v%2) ∧
      (∀ a b, Inversion p n e a b → K ≤ j → b%2^j = r → b/2^j%2 = v%2) := by
    by_cases h₁ : ∃ a b, Inversion p n e a b ∧ K ≤ j ∧ a%2^j = r
    · obtain ⟨a,b,hab,hj,har⟩ := h₁
      have hm : (2:ℤ)^K ≤ 2^j := pow_le_pow_right₀ (by decide) hj
      have ha := (hf _ _ hab.1).1.trans_le hm
      refine ⟨1-a/2^j%2,?_,?_⟩
      · intro u v huv _ hur
        have := close_eq ((hf _ _ huv.1).1.trans_le hm) ha (hur.trans har.symm)
        subst u
        omega
      · intro u v huv _ hvr
        have := close_eq ((hf _ _ huv.1).2.trans_le hm) ha (hvr.trans har.symm)
        subst v
        exact (h.separate _ _ _ huv hab).elim
    by_cases h₂ : ∃ a b, Inversion p n e a b ∧ K ≤ j ∧ b%2^j = r
    · obtain ⟨a,b,hab,hj,hbr⟩ := h₂
      have hm : (2:ℤ)^K ≤ 2^j := pow_le_pow_right₀ (by decide) hj
      refine ⟨b/2^j,fun u v huv ht hr => (h₁ ⟨u,v,huv,ht,hr⟩).elim,?_⟩
      intro u v huv _ hvr
      rw [close_eq ((hf _ _ huv.1).2.trans_le hm) ((hf _ _ hab.1).2.trans_le hm)
        (hvr.trans hbr.symm)]
    exact ⟨0,fun u v huv ht hr => (h₁ ⟨u,v,huv,ht,hr⟩).elim,
      fun u v huv ht hr => (h₂ ⟨u,v,huv,ht,hr⟩).elim⟩
  choose g hg using helper
  refine ⟨fun j r => if j < K then e j r else g j r,?_,?_⟩
  · intro a j hj
    simp [key,hj]
  · intro a b hab j hj
    simp [key,not_lt_of_ge hj,(hg j _).1 a b hab hj rfl,(hg j _).2 a b hab hj rfl]

theorem test (h : FiniteSwaps p n K e) (hf : Fits p n K) : ∃ f, SwapTest p n f := by
  obtain ⟨f,hl,hr⟩ := h.extend hf
  have same {a b k} (hk : k < K) (he : FirstBit e a b k) : FirstBit f a b k := by
    constructor
    · intro j hj
      rw [hl _ _ (hj.trans hk),hl _ _ (hj.trans hk),he.1 _ hj]
    · rw [hl _ _ hk,hl _ _ hk]
      exact he.2
  refine ⟨f,h.closed,?_⟩
  intro a b hd
  refine ⟨h.consistent _ _ hd,?_⟩
  intro hab
  have he : code e a < code e b := by
    rcases lt_or_gt_of_ne ((code_injective e).ne hd.ne) with he | he
    · exact he
    obtain ⟨k,hk,hk'⟩ := FirstBit.bounded (hf.different hd).symm he
    exact (lt_asymm hab (same hk hk').lt).elim
  obtain ⟨ho,k,hk,hbit,hedges⟩ := h.boundary _ _ ⟨hd,he⟩
  refine ⟨(same hk hbit).neighbour ?_,ho⟩
  intro j hj
  rcases lt_or_ge j K with hj' | hj'
  · rw [hl _ _ hj',hl _ _ hj']
    exact hedges _ hj hj'
  · exact hr _ _ ⟨hd,he⟩ j hj'

end FiniteSwaps

/-- With sufficiently many bits to separate pending points, the search
for a triple-free tail reduces to a finite test on these low bits. -/
theorem finite_triple_completion_iff (hp : Function.Injective p) (hf : Fits p n K) :
    TripleCompletion p n ↔ ∃ e, FiniteSwaps p n K e :=
  (triple_completion_iff hp).trans
    ⟨fun ⟨e,h⟩ => ⟨e,h.finite hf⟩,fun ⟨_,h⟩ => h.test hf⟩

end Erdos195
