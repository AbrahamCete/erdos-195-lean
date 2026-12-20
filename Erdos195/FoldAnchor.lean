import Erdos195.FoldShield

/-! # Foldable prefixes with two fixed initial values -/

namespace Erdos195.Fold.Anchor

open Ray

/-- Prefer the 1-path and disprefer the 0-path at every split. -/
def e : Preference := fun k r => if k = 0 ∨ r = 0 then 1 else 0

def cap (N : ℕ) (x : ℤ) := if x%3 = 0 then (7*N+1)/2 else if x%3 = 1 then (3*N+1)/2 else N
def top (N : ℕ) := 2^(12*N+1)
def cut (N : ℕ) := 3*(top N+1)+2
def back (N : ℕ) : Set ℤ := {x | x%3 ≠ 0 ∧ x.natAbs ≤ 7*N+2}

noncomputable def pos (N : ℕ) (x : ℤ) : ℕ :=
  if x = 0 then 0 else if x = 1 then 1 else
  if x.natAbs ≤ cap N x then
    2 + (x%3).toNat * (top N+1) +
      (if x%3 = 0 then top N - index e (12*N+1) x else index e (12*N+1) x)
  else cut N + if 0 ≤ x then 2*x.natAbs else 2*x.natAbs+1

variable {N : ℕ} {a b x y : ℤ}

private theorem first (h : x ≠ 1) : code e 1 < code e x := by
  obtain ⟨k,r,u,v,hr,hr',hd,hu,hv⟩ := first_split 1 x h.symm
  have hh : u%2 = bit e k r := by
    rw [bit_canonical e k hr hr']
    by_cases hk : k = 0
    · subst k
      norm_num [e] at *
      omega
    · have hp : (2:ℤ) ≤ 2^k := by
        simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 1 ≤ k by omega)
      have hr₁ : r = 1 := by
        have := congrArg (· % (2:ℤ)^k) hu
        simpa [Int.emod_eq_of_lt hr hr',Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) hp] using this.symm
      have : (2:ℤ)^k * u = 0 := by omega
      have := (mul_eq_zero.mp this).resolve_left (by positivity)
      simp [e,hk,hr₁,this]
  rw [hu,hv]
  exact (code_split e k r hd).mpr hh

private theorem last (h : x ≠ 0) : code e x < code e 0 := by
  obtain ⟨k,r,u,v,hr,hr',hd,hu,hv⟩ := first_split x 0 h
  have hr₀ : r = 0 := by
    have := congrArg (· % (2:ℤ)^k) hv
    simpa [Int.emod_eq_of_lt hr hr'] using this.symm
  have : (2:ℤ)^k * v = 0 := by omega
  have hv₀ := (mul_eq_zero.mp this).resolve_left (by positivity)
  have he : u%2 = bit e k r := by
    rw [bit_canonical e k hr hr']
    simp [e,hr₀]
    omega
  rw [hu,hv]
  exact (code_split e k r hd).mpr he

private theorem bounds (N : ℕ) (x : ℤ) (hx : x ≠ 0) (hx' : x ≠ 1)
    (hs : x.natAbs ≤ cap N x) :
    2 ≤ pos N x ∧ pos N x < cut N ∧
    (x%3 = 0 → pos N x ≤ 2+top N) ∧
    (x%3 = 1 → 3+top N ≤ pos N x ∧ pos N x ≤ 3+2*top N) ∧
    (x%3 = 2 → 4+2*top N ≤ pos N x) := by
  have hh : index e (12*N+1) x ≤ top N := Thin.index_le _ _ _
  unfold pos cut
  rw [ite_eq_right hx,ite_eq_right hx',ite_eq_left hs]
  rcases (show x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 by omega) with he | he | he <;>
    rw [he] <;> norm_num <;> omega

theorem old (hn : 0 < N) : pos N x < cut N ↔ x.natAbs ≤ cap N x := by
  by_cases hx : x = 0
  · subst x; simp [pos,cut]
  by_cases hx' : x = 1
  · subst x; norm_num [pos,cap,cut]; omega
  by_cases hs : x.natAbs ≤ cap N x
  · exact iff_of_true (bounds N x hx hx' hs).2.1 hs
  · unfold pos
    rw [ite_eq_right hx,ite_eq_right hx',ite_eq_right hs]
    omega

private theorem low {x : ℤ} (hx : x.natAbs ≤ cap N x) : x.natAbs ≤ 6*N := by
  unfold cap at hx
  split_ifs at hx <;> omega

private theorem sort (hx : x.natAbs ≤ cap N x) (hy : y.natAbs ≤ cap N y)
    (hxy : code e x < code e y) : index e (12*N+1) x < index e (12*N+1) y := by
  simpa only [show 6*(2*N)+1 = 12*N+1 by omega] using
    Shield.precedes (N := 2*N) ((low hx).trans (by omega)) ((low hy).trans (by omega)) hxy

private theorem cost (hn : 0 < N) (hx : pos N x < cut N) :
    (x = 0 ∧ pos N x = 0) ∨ (x = 1 ∧ pos N x = 1) ∨
    (x ≠ 0 ∧ x ≠ 1 ∧ 2 ≤ pos N x ∧
      (x%3 = 0 → pos N x ≤ 2+top N) ∧
      (x%3 = 1 → 3+top N ≤ pos N x ∧ pos N x ≤ 3+2*top N) ∧
      (x%3 = 2 → 4+2*top N ≤ pos N x)) := by
  by_cases h : x = 0
  · left; simp [h,pos]
  by_cases h' : x = 1
  · right; left; simp [h',pos]
  have hb := bounds N x h h' ((old hn).mp hx)
  exact Or.inr (Or.inr ⟨h,h',hb.1,hb.2.2⟩)

theorem blocks (hn : 0 < N) (hx : pos N x < cut N) (hy : pos N y < cut N)
    (h : x%3 < y%3) (hne : y ≠ 1) : pos N x < pos N y := by
  have := cost hn hx
  have := cost hn hy
  omega

theorem within_block (hn : 0 < N) (hx : pos N x < cut N) (hy : pos N y < cut N)
    (he : x%3 = y%3) (hlt : code e x < code e y) :
    (x%3 = 0 → pos N y < pos N x) ∧ (x%3 ≠ 0 → pos N x < pos N y) := by
  have hx' : x ≠ 0 := by
    rintro rfl
    exact lt_asymm hlt (last (fun h => hlt.ne (by rw [h])))
  have hy' : y ≠ 1 := by
    rintro rfl
    exact lt_asymm hlt (first (fun h => hlt.ne (by rw [h])))
  by_cases ha : x = 1
  · have := cost hn hy
    have := cost hn hx
    omega
  by_cases hb : y = 0
  · have := cost hn hy
    have := cost hn hx
    omega
  have h₁ := (old hn).mp hx
  have h₂ := (old hn).mp hy
  have ho := sort h₁ h₂ hlt
  have hh : index e (12*N+1) y ≤ top N := Thin.index_le _ _ _
  unfold pos
  rw [ite_eq_right hx',ite_eq_right ha,ite_eq_right hb,ite_eq_right hy',
    ite_eq_left h₁,ite_eq_left h₂,he]
  split <;> omega

theorem inj (hn : 0 < N) : Function.Injective (pos N) := by
  intro x y he
  by_contra hn'
  by_cases hx : pos N x < cut N
  · have hy : pos N y < cut N := by omega
    have hp := cost hn hx
    have hq := cost hn hy
    have h : x%3 = y%3 := by omega
    rcases code_cases hn' e with h' | h'
    · have := within_block hn hx hy h h'
      omega
    · have := within_block hn hy hx h.symm h'
      omega
  · have hy : ¬ pos N y < cut N := by omega
    have hu := mt (old hn).mpr hx
    have hv := mt (old hn).mpr hy
    have hz : pos N 0 = 0 := by simp [pos]
    have hw : pos N 1 = 1 := by simp [pos]
    have hc : 1 < cut N := by unfold cut; omega
    have hx₀ : x ≠ 0 := fun h => hx (by rw [h,hz]; omega)
    have hx₁ : x ≠ 1 := fun h => hx (by rw [h,hw]; omega)
    have hy₀ : y ≠ 0 := fun h => hy (by rw [h,hz]; omega)
    have hy₁ : y ≠ 1 := fun h => hy (by rw [h,hw]; omega)
    unfold pos at he
    rw [ite_eq_right hx₀,ite_eq_right hx₁,ite_eq_right hy₀,ite_eq_right hy₁,
      ite_eq_right hu,ite_eq_right hv] at he
    split_ifs at he <;> omega

private theorem same (hn : 0 < N) (hab : pos N a < pos N b) (hb : pos N b < cut N)
    (he : a%3 = b%3) :
    (a%3 = 0 → code e b < code e a) ∧ (a%3 ≠ 0 → code e a < code e b) := by
  rcases code_cases (show a ≠ b from fun h => hab.ne (congrArg _ h)) e with h | h
  · have := within_block hn (hab.trans hb) hb he h
    exact ⟨fun h₀ => (lt_asymm hab (this.1 h₀)).elim,fun _ => h⟩
  · have := within_block hn hb (hab.trans hb) he.symm h
    exact ⟨fun _ => h,fun h₀ => (lt_asymm hab (this.2 (by omega))).elim⟩

theorem closed (hn : 0 < N) : Closed (pos N) (cut N) := by
  intro a b hab hbc hc
  have hb := hbc.trans hc
  have ha := hab.trans hb
  have hs : a%3 ≠ b%3 := by
    intro he
    have hu := same hn hab hb he
    have hv := same hn hbc hc (by omega)
    obtain ⟨_,s⟩ := split_exists (show a ≠ b from fun h => hab.ne (congrArg _ h))
    by_cases h : a%3 = 0
    · exact lt_asymm (hu.1 h) ((s.order_third _).mp (hv.1 (by omega)))
    · exact binary_no_three (hu.2 h) (hv.2 (by omega))
  have hcase : (a%3 = 0 ∨ a = 1) ∧ (2*b-a)%3 = 2 := by
    have := cost hn ha
    have := cost hn hb
    have := cost hn hc
    omega
  have hd : pos N (3*b-2*a) < cut N := by
    apply (old hn).mpr
    have := (old hn).mp hb
    have := (old hn).mp hc
    unfold cap at *
    split_ifs at * <;> omega
  exact blocks hn hd hc (by omega) (by omega)

theorem resolve (hn : 0 < N) (hab : pos N a < pos N b) (hb : pos N b < cut N)
    (hc : cut N ≤ pos N (2*b-a)) : Before e (back N) (3*b-2*a) (2*b-a) := by
  obtain ⟨_,s⟩ := split_exists (show a ≠ b from fun h => hab.ne (congrArg _ h))
  have ha := hab.trans hb
  have hA := (old hn).mp ha
  have hB := (old hn).mp hb
  have hC := mt (old hn).mpr (not_lt_of_ge hc)
  have imp : a%3 ≠ 0 → b%3 = 0 → a = 1 := by
    have := cost hn ha
    have := cost hn hb
    omega
  have barred : a%3 = 2 → b%3 ≠ 1 := by
    have := cost hn ha
    have := cost hn hb
    omega
  refine reverse.mpr ⟨?_,?_,s.last.ne⟩
  · intro h
    have hh := (s.order_last e).mp h
    have hne : a%3 = 0 → b%3 ≠ 0 := by
      intro hx hy
      exact lt_asymm hh ((same hn hab hb (hx.trans hy.symm)).1 hx)
    change (2*b-a)%3 ≠ 0 ∧ (2*b-a).natAbs ≤ 7*N+2
    unfold cap at hA hB hC
    split_ifs at * <;> omega
  · intro h
    change ¬ ((3*b-2*a)%3 ≠ 0 ∧ (3*b-2*a).natAbs ≤ 7*N+2)
    intro ht
    have h₀ : a%3 ≠ 0 := by omega
    apply lt_asymm h
    apply (s.order_last e).mpr
    by_cases he : a%3 = b%3
    · exact (same hn hab hb he).2 h₀
    have he' : b%3 = 0 := by
      unfold cap at hA hB hC
      split_ifs at * <;> omega
    rw [imp h₀ he']
    exact first (by omega)

theorem test (hn : 0 < N) : Test (pos N) (cut N) e (back N) := by
  refine ⟨closed hn,?_,?_⟩
  · intro x y hd
    have hc : 2*(2*x-y)-(3*x-2*y) = x := by omega
    have ht := resolve hn hd.1 hd.2.1 (by rw [hc]; exact hd.2.2.1)
    rwa [hc,show 3*(2*x-y)-2*(3*x-2*y) = y by omega] at ht
  · rintro x b ⟨a,ha,hb,_,_,he,_⟩ hx
    have ha' := (old hn).mp ha
    have hb' := mt (old hn).mpr (not_lt_of_ge hb)
    change x%3 ≠ 0 ∧ x.natAbs ≤ 7*N+2 at hx
    change b%3 ≠ 0 ∧ b.natAbs ≤ 7*N+2
    unfold cap at ha' hb'
    split_ifs at * <;> omega

end Erdos195.Fold.Anchor

namespace Erdos195.Fold

/-- Both the starting pair 0,1 and the preference tree may be fixed
once and for all, independently of the size of the interval. -/
theorem anchored_coverage (N : ℕ) (hn : 0 < N) :
    ∃ (p : Ranking) (n : ℕ), Function.Injective p ∧ p 0 = 0 ∧ p 1 = 1 ∧
      (∀ x : ℤ, x.natAbs ≤ N → p x < n) ∧
      (∀ x : ℤ, p x < n → x.natAbs ≤ (7*N+1)/2) ∧ Pass p n Anchor.e := by
  refine ⟨Anchor.pos N,Anchor.cut N,Anchor.inj hn,by simp [Anchor.pos],by simp [Anchor.pos],
    ?_,?_,(Anchor.test hn).pass⟩
  · intro x hx
    rw [Anchor.old hn]
    unfold Anchor.cap
    split_ifs <;> omega
  · intro x hx
    rw [Anchor.old hn] at hx
    unfold Anchor.cap at hx
    split_ifs at hx <;> omega

end Erdos195.Fold
