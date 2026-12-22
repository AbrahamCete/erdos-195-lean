import Erdos195.SailMeter

/-!
# Walking one octave and changing row widths

The bank starts at 3·2^m and ends at 6·2^m. A precision extension at
the end of the walk can choose either of the last two rows. The
underlying board has room for both and for the comparison margins.
-/

namespace Erdos195.Sail
open Tide Surf

def deck (p : Ranking) (m : ℕ) : Board := ⟨p,2*2^m,8*2^m⟩

def stage (c m : ℕ) (u : ℤ) := 3*2^m+u%2^(m-c)

def steps (c : ℕ) := 3*2^c+1

def Spill (p : Ranking) (Z : Stop) (D T m : ℕ) (t : ℤ) (s : ℕ) (u : ℤ) :=
  ∃ i : ℕ, i < s ∧ Dip p Z D T m (t+i) u

def Held (p : Ranking) (Z : Stop) (D T c m : ℕ) (u : ℤ) :=
  Open Z D u ∧ p (stage c m u) < T

variable {p : Ranking} {w : Board} {Z : Stop} {a : ℕ → ℕ} {m n P q D T s c : ℕ} {t u : ℤ}

private theorem march (h : Open Z D u) (ht : p (site t m u) < T)
    (e : ¬ Spill p Z D T m t s u) (i : ℕ) (hi : i ≤ s) :
    p (site (t+i) m u) < T := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Nat.cast_succ,show site (t+((i:ℤ)+1)) m u=site (t+i) m u+2^m by unfold site;ring]
    exact lt_of_not_ge (fun he => e ⟨i,hi,⟨h,ih (by omega),he⟩⟩)

theorem Fare.walk (hp : Function.Injective w.p) (e : Fare w Z a q n)
    (hf : 8 + bill a n ≤ (P : ℝ)) (hm : m+1 ≤ 2^n) (hq : q ≤ m) (hd : m ≤ D)
    (room : ∀ i : ℕ, i < s → Room w (width P) (t+i) (2^m)) (T : ℕ) :
    frac D (Spill w.p Z D T m t s) ≤ s*(1/(2:ℝ)^q) := by
  induction s with
  | zero =>
    rw [frac_none (fun _ _ h => by obtain ⟨i,hi,_⟩ := h;omega)]
    simp
  | succ s ih =>
    have h₀ := ih (fun i hi => room i (by omega))
    have h₁ := e.fee hp hf hm hq hd (room s (by omega)) T
    refine le_trans (frac_mono ?_) ((frac_union D (Spill w.p Z D T m t s)
      (Dip w.p Z D T m (t+s))).trans ?_)
    · rintro x _ ⟨i,hi,hx⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact .inr hx
      exact .inl ⟨i,hl,hx⟩
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add h₀ h₁

private theorem next (hc : c ≤ m) (u : ℤ) :
    ∃ i : ℕ, i ≤ steps c ∧ stage c (m+1) u = site (3*2^c+i) (m-c) u := by
  have he : (2:ℤ)^c * 2^(m-c) = 2^m := by rw [←pow_add,Nat.add_sub_of_le hc]
  have hw : u%(2*2^(m-c)) = u%2^(m-c) ∨ u%(2*2^(m-c)) = u%2^(m-c)+2^(m-c) := by
    let x := u%(2*2^(m-c))
    have hm : 0 ≤ x := Int.emod_nonneg _ (by positivity)
    have hu : x < 2*2^(m-c) := Int.emod_lt_of_pos _ (by positivity)
    have hx : x%2^(m-c) = u%2^(m-c) := Int.emod_emod_of_dvd _ (dvd_mul_left _ _)
    change x = _ ∨ x = _
    rcases lt_or_ge x (2^(m-c)) with h|h
    · exact .inl ((Int.emod_eq_of_lt hm h).symm.trans hx)
    right
    have hz : (x-2^(m-c))%2^(m-c)=x-2^(m-c) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [Int.sub_emod,Int.emod_self,sub_zero,Int.emod_emod,hx] at hz
    omega
  unfold stage site
  rw [show m+1-c=m-c+1 by omega,pow_succ' _ (m-c),pow_succ' _ m]
  rcases hw with h|h
  · refine ⟨3*2^c,by unfold steps;omega,?_⟩
    push_cast;linarith
  · refine ⟨steps c,le_rfl,?_⟩
    unfold steps;push_cast;linarith


private theorem space (hc : c ≤ m) (hp : width P+2 ≤ 2^c) (p : Ranking)
    (i : ℕ) (hi : i < steps c) : Room (deck p m) (width P) (3*2^c+i) (2^(m-c)) := by
  have he : (2:ℤ)^c * 2^(m-c) = 2^m := by rw [←pow_add,Nat.add_sub_of_le hc]
  have hw := mul_le_mul_of_nonneg_right hp (show (0:ℤ) ≤ 2^(m-c) by positivity)
  have ht : (i:ℤ) ≤ 3*2^c := by
    exact_mod_cast Nat.le_of_lt_succ hi
  have := mul_le_mul_of_nonneg_right ht (show (0:ℤ) ≤ 2^(m-c) by positivity)
  have h₀ : (0:ℤ) ≤ i*2^(m-c) := by positivity
  simp only [Room,deck]
  constructor <;> linarith [show (0:ℤ) < 2^(m-c) by positivity]

theorem Fare.octave (hp : Function.Injective p) (e : Fare (deck p m) Z a q n)
    (hf : 8 + bill a n ≤ (P : ℝ)) (hm : m+1 ≤ 2^n) (hd : m ≤ D)
    (hc : c ≤ m) (hw : width P+2 ≤ 2^c) (hq : q ≤ m-c) (T : ℕ) :
    frac D (Held p Z D T c m) ≤ frac D (Held p Z D T c (m+1)) + steps c*(1/(2:ℝ)^q) := by
  have he := e.walk hp hf (by omega) hq (by omega : m-c ≤ D) (space hc hw p) T
  refine le_trans (frac_mono ?_) ((frac_union D (Held p Z D T c (m+1))
    (Spill p Z D T (m-c) (3*2^c) (steps c))).trans (add_le_add_right he _))
  rintro u _ ⟨op,ht⟩
  apply or_iff_not_imp_right.mpr
  intro hn
  obtain ⟨i,hi,hu⟩ := next hc u
  refine ⟨op,?_⟩
  rw [hu]
  apply march op _ hn i hi
  rwa [show site (3*2^c) (m-c) u = stage c m u by
    unfold site stage;rw [mul_assoc,←pow_add,Nat.add_sub_of_le hc]]

end Erdos195.Sail
