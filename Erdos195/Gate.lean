import Erdos195.Clock

/-! # Clocks for alternating positive and reflected-negative stages -/

namespace Erdos195.Thin

open Ray Island

def scale (h : ℕ) := 2^(16*h)
def peak (K : ℕ) := scale (ceiling K)

theorem scale_large (h : ℕ) (hh : 1 ≤ h) : 1000*h < scale h := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+10 ≤ 16*h by omega)
  rw [pow_add] at hp
  have := Nat.lt_two_pow_self (n := h)
  unfold scale
  omega

theorem scale_ratio {h j : ℕ} (hj : h < j) : 65536 * scale h ≤ scale j := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show 16*h+16 ≤ 16*j by omega)
  rw [pow_add] at hp
  unfold scale
  omega

theorem peak_large (K : ℕ) : 1000*K < peak K := by
  have h := height_bound K (fun _ _ => 0) 0
  have := scale_large (ceiling K) (by omega)
  unfold peak
  omega

theorem modulus_large {K : ℕ} (hk : 100 ≤ K) : 2*K < 2^K := by
  have hp := Nat.lt_two_pow_self (n := K-2)
  have he : 2^K = 2^(K-2)*4 := by
    calc
      2^K = 2^(K-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ K)]
      _ = _ := pow_add _ _ _
  omega

theorem old_skip (e : Preference) {K : ℕ} (hk : 100 ≤ K) {x : ℤ} (hx : x.natAbs ≤ K)
    (D : ℕ) : skip K D (nextPref e K K) x = 16*D := by
  apply le_antisymm (skip_le _ _ _ _)
  by_contra! h
  let k := K + skip K D (nextPref e K K) x
  have hu : K ≤ k := Nat.le_add_right _ _
  have hs : key (nextPref e K K) x k = false := skip_early h
  let y := x + 2^k
  have hy : x ≠ y := by
    have : (0:ℤ) < 2^k := by positivity
    unfold y
    omega
  obtain ⟨j,s⟩ := split_exists hy
  have hj : j = k := by
    obtain ⟨r,a,b,_,_,hd,ha,hb⟩ := s
    have he : (2:ℤ)^j*(b-a) = 2^k := by
      rw [mul_sub]
      unfold y at hb
      omega
    apply le_antisymm
    · by_contra! hlt
      have hh := Int.natAbs_le_of_dvd_ne_zero (show (2:ℤ)^j ∣ 2^k from ⟨_,he.symm⟩)
        (by positivity)
      rw [Int.natAbs_pow,Int.natAbs_pow] at hh
      exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt).not_ge hh
    · by_contra! hlt
      obtain ⟨w,hw⟩ := pow_dvd_pow (2:ℤ) (Nat.succ_le_of_lt hlt)
      rw [hw,pow_succ,mul_assoc] at he
      have := mul_left_cancel₀ (by positivity : (2:ℤ)^j ≠ 0) he
      omega
  subst j
  have hp := s.central hu e hx (modulus_large hk)
  have hf : code (nextPref e K K) y < code (nextPref e K K) x :=
    s.turn (fun _ => by simp [nextPref, not_lt.mpr hu]) hp
  rw [(split_bits s.symm hf).2] at hs
  contradiction

/-- Equality of terminal cells cannot involve an old value and a
different point of the current band. -/
theorem old_alone {K : ℕ} (hk : 100 ≤ K) (e : Preference) {a b : ℤ}
    (ha : a.natAbs ≤ K) (hb : b.natAbs ≤ 19*scale (height K (nextPref e K K) b))
    (hne : a ≠ b) : height K (nextPref e K K) a ≠ height K (nextPref e K K) b := by
  intro he
  rw [← he] at hb
  obtain ⟨k,s⟩ := split_exists hne
  have hK := height_split s he
  let q := nextPref e K K
  let J := width K q a
  let D := 2^J
  have hh : J < D := Nat.lt_two_pow_self
  have h₀ : skip K D q a = 16*D := old_skip e hk ha _
  have hx : height K q a = D := by
    change level K J q a = D
    unfold level
    change (if J ≤ skip K D q a then 17*D-skip K D q a else _) = D
    rw [h₀,ite_eq_left (by omega : J ≤ 16*D)]
    omega
  rw [hx] at hb
  have hy : level K J q b = D := by
    unfold height at he
    rw [← same_width s hK _] at he
    exact he.symm.trans hx
  have hb' : skip K D q b = 16*D := by
    unfold level at hy
    change (if J ≤ skip K D q b then 17*D-skip K D q b else 18*D+1-offset K J q b) = D at hy
    have hu : offset K J q b ≤ D := offset_le _ _ _ _
    split at hy <;> omega
  have hl := (skip_tie s hK (h₀.trans hb'.symm)).1
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 16*D+10 ≤ k by omega)
  rw [pow_add] at hu
  have hd : K < D := (budget_bound K q a).1
  have hm := Nat.lt_two_pow_self (n := 16*D)
  unfold scale at hb
  exact (s.low (K := k) (by omega)).false

/-- Interface shared by the explicit double clock and the variable
length coding construction. The comparison and copying laws are
independent of how the terminal binary cells are selected. -/
structure Device (K : ℕ) where
  cost : ℕ
  run : Preference → ℤ → ℕ
  bounds : ∀ e x, K < run e x ∧ run e x ≤ cost
  mono : ∀ {e x y}, code e x < code e y → run e y ≤ run e x
  depth : ∀ {k e x y}, Split k x y → run e x = run e y → K ≤ k
  copy : ∀ {k e x y z}, Split k x y → run e x = run e y →
    Split k x z → run e x = run e z
  alone : 100 ≤ K → ∀ e {a b : ℤ}, a.natAbs ≤ K →
    b.natAbs ≤ 19*scale (run (nextPref e K K) b) → a ≠ b →
    run (nextPref e K K) a ≠ run (nextPref e K K) b

noncomputable def standard (K : ℕ) : Device K where
  cost := ceiling K
  run := height K
  bounds := height_bound K
  mono := height_le
  depth := height_split
  copy := height_copy
  alone := old_alone

/-- The extra gaps may be prescribed before any of the heights are known. -/
structure Plan where
  K : ℕ → ℕ
  big : ∀ i, 100+i ≤ K i
  clock : ∀ i, Device (K i)
  next : ∀ i, 10000 * scale (clock i).cost < K (i+1)

namespace Plan

variable (p : Plan) {i j : ℕ} {a b : ℤ}

def seed : ℕ → Preference
  | 0 => fun _ _ => 0
  | i+1 => dual (nextPref (seed i) (p.K i) (p.K i))

def e (i : ℕ) := nextPref (p.seed i) (p.K i) (p.K i)

def H (i : ℕ) (x : ℤ) := (p.clock i).run (p.e i) x
def limit (i : ℕ) := scale (p.clock i).cost
def Ordinary := ∀ i x, p.H i x = height (p.K i) (p.e i) x
noncomputable def V (i : ℕ) (x : ℤ) := scale (p.H i x)

theorem bounds (i : ℕ) (x : ℤ) : p.K i < p.H i x ∧ p.H i x ≤ (p.clock i).cost :=
  (p.clock i).bounds _ _

theorem limit_large (i : ℕ) : 1000*p.K i < p.limit i := by
  have := p.bounds i 0
  have := scale_large (p.clock i).cost (by omega)
  unfold limit
  omega

theorem jump (i : ℕ) : 10000*p.limit i < p.K (i+1) := p.next i

theorem inc : StrictMono p.K := strictMono_nat_of_lt_succ fun i => by
  have := p.limit_large i
  have := p.jump i
  omega

theorem large (i : ℕ) (x : ℤ) : 1000 * p.K i < p.V i x := by
  have hh : p.K i < p.H i x := (p.bounds i x).1
  exact lt_trans (by omega : 1000*p.K i < 1000*p.H i x)
    (scale_large _ (by omega))

theorem bound (i : ℕ) (x : ℤ) : p.V i x ≤ p.limit i :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (p.bounds i x).2)

theorem depth (i : ℕ) : 100 ≤ p.K i := le_trans (by omega) (p.big i)

theorem dual_low {k : ℕ} (hk : k < p.K (i+1)) :
    p.e (i+1) k = dual (p.e i) k := by
  funext r
  simp [e,seed,nextPref,hk]

theorem same_low {k : ℕ} (hk : k < p.K (i+1)) : p.e (i+2) k = p.e i k := by
  rw [p.dual_low (hk.trans (p.inc (Nat.lt_succ_self _))),dual_congr (p.dual_low hk), dual_dual]

theorem low {k : ℕ} (s : Split k a b) (hk : k < p.K i) (h : code (p.e i) a < code (p.e i) b) :
    p.H i b < p.H i a :=
  lt_of_le_of_ne ((p.clock i).mono h) fun he => hk.not_ge ((p.clock i).depth s he.symm)

theorem tied_depth {k : ℕ} (s : Split k a b) (he : p.H i a = p.H i b) : p.K i ≤ k :=
  (p.clock i).depth s he

theorem copies {k : ℕ} {z : ℤ} (s : Split k a b) (he : p.H i a = p.H i b)
    (sz : Split k a z) : p.H i a = p.H i z :=
  (p.clock i).copy s he sz

theorem rev_height (h : code (p.e i) a < code (p.e i) b) : p.H i b ≤ p.H i a :=
  (p.clock i).mono h

theorem isolated (ha : a.natAbs ≤ p.K i) (hb : b.natAbs ≤ 19*p.V i b)
    (hne : a ≠ b) : p.H i a ≠ p.H i b :=
  (p.clock i).alone (p.depth i) (p.seed i) ha hb hne

theorem sorted (h : p.H i b < p.H i a) : code (p.e i) a < code (p.e i) b := by
  rcases code_cases (show a ≠ b from fun he => h.ne (by rw [he])) (p.e i) with h' | h'
  · exact h'
  · exact (h.not_ge (p.rev_height h')).elim

theorem close {k : ℕ} (s : Split k a b) (hd : (a-b).natAbs < p.K i) : k < p.K i :=
  s.low (hd.trans Nat.lt_two_pow_self)

end Plan

end Erdos195.Thin
