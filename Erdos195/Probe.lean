import Erdos195.Chord
import Erdos195.Approach

/-!
# Finite probe comparisons

Assume all omitted points are in [-B,B]. In a clean order on the
remaining points in [-B,17B], a single probe in (B,5B] for each
residue suffices to read all binary comparisons out of [-B,B],
even with arbitrary targets outside the window.
-/

namespace Erdos195

def InBox (l u x : ℤ) := l ≤ x ∧ x ≤ u

structure CleanOn (p : Ranking) (n : ℕ) (R : RelationZ) (l u : ℤ) : Prop
    extends Line R where
  free : ∀ a b, InBox l u a → InBox l u b → InBox l u (2*b-a) →
    n ≤ p a → n ≤ p b → n ≤ p (2*b-a) → R a b → R b (2*b-a) → False

def BoundedCut (p : Ranking) (n : ℕ) (B : ℤ) := ∀ x, p x < n → InBox (-B) B x

/-- Only one representative per target is needed, regardless of the choice of x. -/
def Probes (p : Ranking) (n : ℕ) (R : RelationZ) (e : Preference) (B : ℤ) : Prop :=
  ∀ z, ∃ Z, B < Z ∧ Z ≤ 5*B ∧ ∀ x, InBox (-B) B x → n ≤ p x → x ≠ z →
    (R x Z ↔ code e x < code e z)

variable {p : Ranking} {n : ℕ} {R : RelationZ} {l u x y B : ℤ}

theorem CleanOn.turn (h : CleanOn p n R l u) (hx : InBox l u x)
    (hy : InBox l u y) (hz : InBox l u (2*y-x))
    (ha : n ≤ p x) (hb : n ≤ p y) (hc : n ≤ p (2*y-x)) (hne : x ≠ y) :
    R x y ↔ ¬ R y (2*y-x) := by
  refine ⟨h.free _ _ hx hy hz ha hb hc,fun hn => ?_⟩
  by_contra hab
  have ht := h.free (2*y-x) y hz hy
  rw [show 2*y-(2*y-x) = x by ring] at ht
  exact ht hx hc hb ha ((h.flip (by omega)).mpr hn) ((h.flip hne).mpr hab)

theorem CleanOn.survey (h : CleanOn p n R (-B) (17*B))
    (hb : BoundedCut p n B) (m r : ℤ) (hm : 0 < m) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ ∀ a b : ℤ, InBox (-B) B (m*a+r) → n ≤ p (m*a+r) →
      B < m*b+r → m*b+r ≤ 5*B → a%2 ≠ b%2 → (R (m*a+r) (m*b+r) ↔ a%2 = f) := by
  let L := (B-r)/m+1
  let H := (17*B-r)/m
  have low (a : ℤ) : L ≤ a ↔ B < m*a+r := by
    unfold L
    rw [Int.add_one_le_iff,Int.ediv_lt_iff_lt_mul hm,mul_comm a]
    omega
  have high (a : ℤ) : a ≤ H ↔ m*a+r ≤ 17*B := by
    unfold H
    rw [Int.le_ediv_iff_mul_le hm,mul_comm a]
    omega
  have big (a : ℤ) (ha : B < a) : n ≤ p a := by
    by_contra! h
    exact ha.not_ge (hb a h).2
  have hs : Segment (fun i j => R (m*i+r) (m*j+r)) L H := by
    refine ⟨h.toLine.pull (s := fun i => m*i+r)
      (fun _ _ he => mul_left_cancel₀ hm.ne' (add_right_cancel he)),?_⟩
    intro a d ha hd hc
    have hu := (low a).mp ha
    have hv := (high _).mp hc
    have h₁ : m*(a+d)+r = m*a+r+m*d := by ring
    have h₂ : m*(a+2*d)+r = m*a+r+2*(m*d) := by ring
    have h₃ : 0 < m*d := mul_pos hm hd
    have hh := h.turn (x := m*a+r) (y := m*(a+d)+r)
      (by unfold InBox; omega) (by unfold InBox; omega) (by unfold InBox; omega)
      (big _ hu) (big _ (by omega)) (big _ (by omega)) (by omega)
    rw [show 2*(m*(a+d)+r)-(m*a+r) = m*(a+2*d)+r by ring] at hh
    exact hh
  obtain ⟨f,hf,hf',he⟩ := hs.parity
  refine ⟨f,hf,hf',?_⟩
  intro a b ha ha' hb' hb'' hd
  unfold InBox at ha
  have hab : a < b := lt_of_mul_lt_mul_left (by omega : m*a < m*b) hm.le
  have hu : 2*(2*b-a)-b ≤ H := by
    rw [high,show m*(2*(2*b-a)-b)+r = 3*(m*b+r)-2*(m*a+r) by ring]
    omega
  have ht := h.turn (x := m*a+r) (y := m*b+r)
    (by unfold InBox; omega) (by unfold InBox; omega) (by unfold InBox; omega)
    ha' (big _ hb') (big _ (by omega)) (by omega)
  rw [show 2*(m*b+r)-(m*a+r) = m*(2*b-a)+r by ring] at ht
  have hx := (low b).mpr hb'
  rw [ht,hs.odd hx (by omega : b < 2*b-a) (by omega) hu,he _ hx (by omega)]
  omega

namespace Probe

theorem depth (hB : 0 < B) : ∃ K : ℕ, 2*B < 2^K ∧ 2^K ≤ 4*B := by
  have he : ∃ K : ℕ, 2*B < 2^K := by
    refine ⟨(2*B).toNat,?_⟩
    have h : ((2*B).toNat:ℤ) < 2^(2*B).toNat := by
      exact_mod_cast Nat.lt_two_pow_self (n := (2*B).toNat)
    omega
  refine ⟨Nat.find he,Nat.find_spec he,?_⟩
  have hn := Nat.find_spec he
  cases h : Nat.find he with
  | zero => rw [h,pow_zero] at hn; omega
  | succ k =>
    have h' := Nat.find_min he (show k < Nat.find he by omega)
    rw [pow_succ]
    omega

def point (B D z : ℤ) : ℤ := B+1+(z-(B+1))%D

theorem bounds (z D : ℤ) (hd : 0 < D) (hh : D ≤ 4*B) :
    B < point B D z ∧ point B D z ≤ 5*B := by
  unfold point
  have := Int.emod_nonneg (z-(B+1)) hd.ne'
  have := Int.emod_lt_of_pos (z-(B+1)) hd
  omega

theorem shift (B D z : ℤ) : ∃ i : ℤ, point B D z = z+D*i := by
  refine ⟨-((z-(B+1))/D),?_⟩
  unfold point
  rw [mul_neg]
  have := Int.emod_add_mul_ediv (z-(B+1)) D
  omega

theorem same (B D r m : ℤ) (hd : D ∣ m) (a : ℤ) :
    point B D (m*a+r) = point B D r := by
  obtain ⟨w,rfl⟩ := hd
  unfold point
  rw [show D*w*a+r-(B+1) = r-(B+1)+D*(w*a) by ring,Int.add_mul_emod_self_left]

end Probe

theorem CleanOn.probes (h : CleanOn p n R (-B) (17*B)) (hB : 0 < B)
    (hb : BoundedCut p n B) : ∃ e, Probes p n R e B := by
  obtain ⟨K,hK,hK'⟩ := Probe.depth hB
  let D : ℤ := 2^K
  have data (k : ℕ) (r : ℤ) : ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧
      ∀ a b : ℤ, InBox (-B) B (2^k*a+r) → n ≤ p (2^k*a+r) → a%2 ≠ b%2 →
        (R (2^k*a+r) (Probe.point B D (2^k*b+r)) ↔ a%2 = f) := by
    rcases lt_or_ge k K with hk | hk
    · obtain ⟨f,hf,hf',he⟩ := h.survey hb (2^k) r (by positivity)
      refine ⟨f,hf,hf',?_⟩
      intro a b ha ha' hd
      obtain ⟨i,hi⟩ := Probe.shift B D (2^k*b+r)
      obtain ⟨w,hw⟩ := pow_dvd_pow (2:ℤ) (Nat.succ_le_of_lt hk)
      have hZ : Probe.point B D (2^k*b+r) = 2^k*(b+2*(w*i))+r := by
        rw [hi]
        unfold D
        rw [hw,pow_succ]
        ring
      have ⟨hl,hu⟩ := Probe.bounds (2^k*b+r) D (by unfold D; positivity) hK'
      rw [hZ] at hl hu ⊢
      exact he _ _ ha ha' hl hu (by omega)
    · by_cases hm : ∃ a : ℤ, InBox (-B) B (2^k*a+r)
      · obtain ⟨a,ha⟩ := hm
        have huniq (c : ℤ) (hc : InBox (-B) B (2^k*c+r)) : c = a := by
          have ht := hK.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hk)
          unfold InBox at ha hc
          rcases lt_trichotomy c a with hh | hh | hh
          · have := mul_le_mul_of_nonneg_left (show c+1 ≤ a by omega)
              (by positivity : 0 ≤ (2:ℤ)^k)
            rw [mul_add,mul_one] at this
            omega
          · exact hh
          · have := mul_le_mul_of_nonneg_left (show a+1 ≤ c by omega)
              (by positivity : 0 ≤ (2:ℤ)^k)
            rw [mul_add,mul_one] at this
            omega
        by_cases ht : R (2^k*a+r) (Probe.point B D r)
        · refine ⟨a%2,by omega,by omega,?_⟩
          intro c b hc _ _
          rw [huniq c hc,Probe.same B D r (2^k) (pow_dvd_pow (2:ℤ) hk) b]
          exact iff_of_true ht rfl
        · refine ⟨1-a%2,by omega,by omega,?_⟩
          intro c b hc _ _
          rw [huniq c hc,Probe.same B D r (2^k) (pow_dvd_pow (2:ℤ) hk) b]
          exact iff_of_false ht (by omega)
      · exact ⟨0,by decide,by decide,fun a _ ha => (hm ⟨a,ha⟩).elim⟩
  choose e he he' hc using data
  refine ⟨e,?_⟩
  intro z
  have hz := Probe.bounds z D (by unfold D; positivity) hK'
  refine ⟨Probe.point B D z,hz.1,hz.2,?_⟩
  intro x hx hx' hne
  obtain ⟨k,r,a,b,hr,hr',hd,rfl,rfl⟩ := first_split x z hne
  rw [code_split e k r hd,bit_canonical _ k hr hr',Int.emod_eq_of_lt (he k r) (he' k r)]
  exact hc _ _ _ _ hx hx' hd

end Erdos195
