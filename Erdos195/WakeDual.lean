import Erdos195.WakeMesh

/-! # Reversing a finite rank interval preserves the local mesh counts -/

namespace Erdos195.Wake
open Tide Chord Beacon Finset

def flip (p : Ranking) (M : ℕ) : Ranking :=
  fun x => if p x ≤ M then M-p x else p x

variable {p : Ranking} {M X H T n : ℕ}

theorem flip_inj (hp : Function.Injective p) (M : ℕ) : Function.Injective (flip p M) := by
  intro x y he
  apply hp
  unfold flip at he
  split_ifs at he <;> omega

def Covers (p : Ranking) (M H : ℕ) := ∀ x : ℤ, 0 ≤ x → x ≤ H → p x ≤ M

theorem cover (p : Ranking) (T H : ℕ) : ∃ M ≥ T, Covers p M H := by
  refine ⟨T + (Icc (0:ℤ) (H:ℤ)).sup p,by omega,?_⟩
  intro x h h'
  exact le_add_left (le_sup (s := Icc (0:ℤ) (H:ℤ)) (f := p) (mem_Icc.mpr ⟨h,h'⟩))

namespace Covers

theorem dual (hc : Covers p M H) (hw : Tide.Safe (octave p X))
    (hh : 9*X ≤ H) : Tide.Safe (octave (flip p M) X) := by
  refine ⟨flip_inj hw.1 _,?_⟩
  intro a b ha hd e f g
  simp only [octave,Band] at ha hd
  simp only [octave,flip,hc a (by omega) (by omega),hc b (by omega) (by omega),
    hc (2*b-a) (by omega) (by omega),hc (3*b-2*a) (by omega) (by omega),ite_true] at e f g
  have ea := hc a (by omega) (by omega)
  have eb := hc b (by omega) (by omega)
  have ec := hc (2*b-a) (by omega) (by omega)
  have ed := hc (3*b-2*a) (by omega) (by omega)
  apply hw.2 (3*b-2*a) (2*b-a) hd
  all_goals
    simp only [show 3*(2*b-a)-2*(3*b-2*a)=a by ring,
      show 2*(2*b-a)-(3*b-2*a)=b by ring,octave,Band]
    omega

theorem same (hc : Covers p M H) (hp : Function.Injective p)
    (hh : 9*X+2*2^n ≤ H) :
    scale (octave (flip p M) X) n = scale (octave p X) n := by
  unfold scale weight
  apply sum_congr rfl
  intro j hj
  have he : (octave (flip p M) X).starts (2^j) = (octave p X).starts (2^j) := by
    ext x
    simp only [Board.mem,octave,Band]
    apply and_congr_right
    intro hx
    have d : (0:ℤ) < 2^j := by positivity
    have hn : 9*(X:ℤ)+2*2^n ≤ H := by exact_mod_cast hh
    have dn := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (mem_range.mp hj).le
    have h₀ := hc x (by omega) (by omega)
    have h₁ := hc (x+2^j) (by omega) (by omega)
    have h₂ := hc (x+2^j+2^j) (by omega) (by omega)
    have h₃ : p x ≠ p (x+2^j) := hp.ne (by omega)
    have h₄ : p (x+2^j) ≠ p (x+2^j+2^j) := hp.ne (by omega)
    simp only [Turn,Fast,flip,h₀,h₁,h₂,ite_true]
    omega
  rw [he]

theorem opposite (hc : Covers p M H) (ht : T ≤ M) (hx : 0 < X) (hh : 4*X ≤ H) :
    Outward.density (flip p M) (M+1-T) X + Outward.density p T X = 1 := by
  have he : Outward.mass (flip p M) (M+1-T) (2*X) (2*X) +
      Outward.mass p T (2*X) (2*X) = 2*X := by
    unfold Outward.mass
    rw [← sum_add_distrib]
    apply Eq.trans (b := ∑ _i ∈ range (2*X), (1:ℕ))
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [flip,ite_eq_left (hc (↑(2*X+i)) (by omega) (by omega))]
      have := hc (↑(2*X+i)) (by omega) (by omega)
      split_ifs <;> omega
    · simp
  rw [Outward.density,Outward.density,← add_div,← Nat.cast_add,he,Nat.cast_mul,
    Nat.cast_ofNat,div_self (by positivity)]

end Covers

/-- The same price controls gains and losses at every rank threshold. -/
theorem oscillation {k s u : ℕ} (hw : Tide.Safe (octave p (2^k)))
    (hs : 0 < s) (hk : s+s+18 ≤ k) (hu : k < 2^u) (T : ℕ) :
    |Outward.density p T (2^k) - Outward.density p T (2^(k+1))| ≤
      786432*cost (octave p (2^k)) s u := by
  let X := 2^k
  let n := s+s+u+3
  obtain ⟨M,ht,hc⟩ := cover p T (9*X+2*2^n)
  have hx : X = 262144*2^(s+s+(k-(s+s+18))) := by
    unfold X
    rw [show (262144:ℕ)=2^18 by decide,← pow_add]; congr 1; omega
  have hr : k-(s+s+18)+1 ≤ 2^u := by omega
  have hx' : 0 < X := by unfold X; positivity
  have b := local_drop hw hs hr hx T
  have a := local_drop (hc.dual hw (by omega)) hs hr hx (M+1-T)
  unfold cost at a b ⊢
  rw [hc.same hw.1 (n := n) (X := X) le_rfl] at a
  rw [pow_succ' _ k]
  have c := hc.opposite ht hx' (by omega)
  have d := hc.opposite ht (X := 2*X) (by omega) (by omega)
  simp only [X,n] at a c d
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Erdos195.Wake
