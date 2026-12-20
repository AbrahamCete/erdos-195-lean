import Erdos195.Passage

/-!
# Quantitative spacing

The magnitude threshold is 2^(2^n); the guaranteed distance is
n·2^n/8192. Thus the gaps are at least of order log X log log X.
This applies to the union of both endpoint sets, and separately to
the symmetric set of signed common differences.
-/

namespace Erdos195.Thin

open Island Ray

variable {p : Plan} {i j h l J n : ℕ} {x y : ℤ}

def threshold (n : ℕ) := 2^(2^n)

def Spaced (S : Set ℤ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
  ∀ n : ℕ, threshold n ≤ x.natAbs → n*2^n ≤ 8192*(x-y).natAbs

theorem cheap (n : ℕ) : n*2^n ≤ threshold n := by
  have ht : 2*n ≤ 2^n := by
    cases n with
    | zero => decide
    | succ m =>
      have := Nat.lt_two_pow_self (n := m)
      rw [pow_succ]
      omega
  calc
    _ ≤ 2^n*2^n := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ = 2^(2*n) := by rw [two_mul,pow_add]
    _ ≤ threshold n := Nat.pow_le_pow_right (by decide) ht

theorem far_gap (hx : threshold n ≤ x.natAbs) (hd : x.natAbs ≤ 2*(x-y).natAbs) :
    n*2^n ≤ 8192*(x-y).natAbs :=
  (cheap n).trans (hx.trans (hd.trans (Nat.mul_le_mul_right _ (by decide))))

theorem fine_gap {K : ℕ} (hj : J ≤ 7*2^K) (hh : h ≤ 19*2^J)
    (hu : x.natAbs ≤ 100*scale h) (hd : 2^(K+J) ≤ (x-y).natAbs)
    (hx : threshold n ≤ x.natAbs) : n*2^n ≤ 8192*(x-y).natAbs := by
  have hn : n ≤ J+9 := by
    have hh' : 16*h+7 ≤ 2^(J+9) := by
      have := Nat.lt_two_pow_self (n := J)
      rw [pow_add]
      omega
    have hh'' : threshold n ≤ threshold (J+9) := calc
      _ ≤ 100*scale h := hx.trans hu
      _ ≤ 2^(16*h+7) := by rw [pow_add]; unfold scale; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hh'
    by_contra! hgt
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hgt)).not_ge hh''
  have hf : n ≤ 16*2^K := by have := Nat.lt_two_pow_self (n := K); omega
  calc
    _ ≤ (16*2^K)*(2^(J+9)) := Nat.mul_le_mul hf (Nat.pow_le_pow_right (by decide) hn)
    _ = 8192*2^(K+J) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hd

/-- All values of one type lie in disjoint bands. The endpoints have
    one common residue in each band; the steps have residue zero. -/
def Aligned (p : Plan) (i h : ℕ) (step : Bool) (x : ℤ) : Prop :=
  if step then ∃ (k : ℕ) (a b : ℤ), Split k a b ∧ p.H i a = h ∧ p.H i b = h ∧
    (2:ℤ)^k ∣ x
  else p.H i (orient i x) = h

structure Band (p : Plan) (i h : ℕ) (step : Bool) (x : ℤ) : Prop where
  low : p.K i < h
  high : h ≤ (p.clock i).cost
  live : ∃ a b : ℤ, a ≠ b ∧ p.H i a = h ∧ p.H i b = h ∧ (b-a).natAbs ≤ 100 * scale h
  lower : scale h ≤ x.natAbs
  upper : x.natAbs ≤ 100 * scale h
  aligned : Aligned p i h step x

def marks (p : Plan) (step : Bool) : Set ℤ := {x | ∃ i h, Band p i h step x}

theorem Plan.succ_high (p : Plan) (i : ℕ) : (p.clock i).cost < p.K (i+1) := by
  have hb := p.bounds i 0
  have := scale_large (p.clock i).cost (by omega)
  have := p.next i
  omega

variable {r : Bool}

theorem Band.stage_unique (hx : Band p i h r x) (hy : Band p j h r y) : i = j := by
  have := hx.low
  have := hx.high
  have := hy.low
  have := hy.high
  rcases lt_trichotomy i j with ht | ht | ht
  · have := (p.succ_high i).trans_le (p.inc.monotone (show i+1 ≤ j from ht))
    omega
  · exact ht
  · have := (p.succ_high j).trans_le (p.inc.monotone (show j+1 ≤ i from ht))
    omega

theorem Band.far (hx : Band p i h r x) (hy : Band p j l r y)
    (hne : h ≠ l) : x.natAbs ≤ 2*(x-y).natAbs := by
  have := hx.lower
  have := hx.upper
  have := hy.lower
  have := hy.upper
  rcases lt_or_gt_of_ne hne with hh | hh
  · have := scale_ratio hh
    omega
  · have := scale_ratio hh
    omega

theorem step_distance {A B : ℕ} (hx : (2:ℤ)^A ∣ x) (hy : (2:ℤ)^B ∣ y)
    (hne : x ≠ y) : 2^(min A B) ≤ (x-y).natAbs := by
  have hd : (2:ℤ)^(min A B) ∣ x-y :=
    Int.dvd_sub ((pow_dvd_pow _ (min_le_left _ _)).trans hx)
      ((pow_dvd_pow _ (min_le_right _ _)).trans hy)
  have := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
  simpa only [Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl] using this

theorem Band.paired (hx : Band p i h r x) (hy : Band p i h r y) (hne : x ≠ y) :
    ∃ (k : ℕ) (a b : ℤ), Split k a b ∧ p.H i a = h ∧ p.H i b = h ∧
      2^k ≤ (x-y).natAbs := by
  have ax := hx.aligned
  have ay := hy.aligned
  cases r
  · obtain ⟨k,s⟩ := split_exists (show orient i x ≠ orient i y from
      fun he => hne (by simpa using congrArg (orient i) he))
    have hd := le_of_not_gt (fun hl => (lt_irrefl k) (s.low hl))
    rw [orient_dist] at hd
    exact ⟨k,_,_,s,ax,ay,hd⟩
  · simp only [Aligned,ite_true] at ax ay
    obtain ⟨A,a,b,h₁,ha,ha',hax⟩ := ax
    obtain ⟨B,c,d,h₂,hb,hb',hby⟩ := ay
    have hh := step_distance hax hby hne
    rcases le_total A B with h | h
    · exact ⟨A,a,b,h₁,ha,ha',by rwa [min_eq_left h] at hh⟩
    · exact ⟨B,c,d,h₂,hb,hb',by rwa [min_eq_right h] at hh⟩

theorem Band.near (hx : Band p i h r x) (hy : Band p i h r y)
    (hs : p.Ordinary) (hne : x ≠ y) (hn : threshold n ≤ x.natAbs) :
    n*2^n ≤ 8192*(x-y).natAbs := by
  obtain ⟨k,a,b,s,ha,hb,hd⟩ := hx.paired hy hne
  rw [hs] at ha hb
  have ht := height_lock s (ha.trans hb.symm)
  apply fine_gap (width_bound (p.K i) (p.e i) a).2 _ hx.upper
    ((Nat.pow_le_pow_right (by decide) ht).trans hd) hn
  rw [← ha]
  exact (height_range _ _ _).2

theorem spaced_marks (p : Plan) (hs : p.Ordinary) (r : Bool) : Spaced (marks p r) := by
  rintro x ⟨i,h,hx⟩ y ⟨j,l,hy⟩ hne n hn
  by_cases he : h = l
  · subst l
    obtain rfl := hx.stage_unique hy
    exact hx.near hy hs hne hn
  · exact far_gap hn (hx.far hy he)

theorem Spaced.subset {S T : Set ℤ} (h : Spaced S) (ht : T ⊆ S) : Spaced T :=
  fun _ hx _ hy => h _ (ht hx) _ (ht hy)

end Erdos195.Thin
