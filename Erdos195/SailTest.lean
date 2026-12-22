import Erdos195.SailGather
import Erdos195.SurfFlux

/-! # The short turn and packet tests, including their time and width cuts -/

namespace Erdos195.Sail
open Chord Tide Surf Shoal Beacon

/-- B prices the isolated turns. A packet i bits deeper has to beat
2^(a i), even after fixing the extra bits and compressing its span.
N cuts off both physical scales and times. -/
structure Test where
  B : ℕ → ℝ
  pos : ∀ i, 0 < B i
  sum : Summable (fun i => 1/B i)
  a : ℕ → ℕ
  cheap : Surge.Cheap a
  N : ℕ

/-- First bit: packet (true) versus isolated test (false).
Second bit: increasing (true) versus decreasing (false). -/
abbrev Kind := Bool × Bool

def signed (p : Ranking) (up : Bool) (x d : ℤ) := if up then Asc p x d else Desc p x d

def timely (p : Ranking) (N : ℕ) (x d : ℤ) :=
  N ≤ p x ∧ N ≤ p (x+d) ∧ N ≤ p (x+2*d)

def single (p : Ranking) (t : Test) (up : Bool) (m j : ℕ) (u : ℤ) :=
  (2:ℝ)*2^j ≤ t.B m ∧ ∃ x, Band (2^m) (9*2^m) x ∧ 2^j ∣ x-u ∧
    signed p up x (2^j) ∧ timely p t.N x (2^j)

def group (p : Ranking) (t : Test) (up : Bool) (m j : ℕ) (u : ℤ) :=
  (2:ℝ)*2^j ≤ ((m:ℝ)+1)*t.B m ∧
    ∃ i h : ℕ, i+h=j ∧ (2:ℝ)*2^i ≤ t.B m ∧ 2^h ≤ 8*(m+1) ∧
      ∃ E, Cluster p m j (t.a h) u E ∧
        ∀ x ∈ E, signed p up x (2^j) ∧ timely p t.N x (2^j)

def prize (p : Ranking) (t : Test) (s : Kind) : Pattern := fun j u =>
  ∃ m ≥ t.N, 2*2^j ≤ 2^m ∧
    if s.1 then group p t s.2 m j u else single p t s.2 m j u

def union (p : Ranking) (t : Test) : Pattern := fun j u => ∃ s, prize p t s j u

variable {p : Ranking} {x u : ℤ} {m i j N : ℕ} {t : Test}

theorem late {M : ℕ} (h : ∀ y : ℤ, M ≤ y.natAbs → N ≤ p y) (hm : M ≤ m)
    (hx : Band (2^m) (9*2^m) x) : timely p N x (2^j) := by
  have := Nat.lt_two_pow_self (n := m)
  have he : ((2^m:ℕ):ℤ)=2^m := by push_cast;rfl
  have : (0:ℤ)<2^j := by positivity
  have := hx.1
  exact ⟨h _ (by omega),h _ (by omega),h _ (by omega)⟩

theorem turn_signed (hp : Function.Injective p) (h : Turn p (2^j) x) :
    ∃ s : Bool, signed p s x (2^j) := by
  unfold Turn Fast at h
  rw [show x+2^j+2^j=x+2*2^j by ring] at h
  have : (0:ℤ)<2^j := by positivity
  have := hp.ne (by omega : x ≠ x+2^j)
  have := hp.ne (by omega : x+2^j ≠ x+2*2^j)
  by_cases e : p x < p (x+2^j)
  · exact ⟨true,e,h.mp e⟩
  exact ⟨false,by change Desc p x (2^j);unfold Desc;omega⟩

theorem Test.price (t : Test) (h : (2:ℝ)^i ≤ cap t.B m)
    {k : ℕ} (hk : 2^k ≤ 8*(m+1)) :
    2*2^(i+k) ≤ 2^m ∧ (2:ℝ)*2^(i+k) ≤ ((m:ℝ)+1)*t.B m ∧ (2:ℝ)*2^i ≤ t.B m := by
  have h₀ : (0:ℝ) < 2^i := by positivity
  have hl : 16*(2:ℝ)^i ≤ t.B m := by
    unfold cap at h;linarith [min_le_left (t.B m) (2^m/((m:ℝ)+1))]
  have hu : 16*(2:ℝ)^i*((m:ℝ)+1) ≤ 2^m := by
    rw [←le_div_iff₀ (by positivity)]
    unfold cap at h;linarith [min_le_right (t.B m) (2^m/((m:ℝ)+1))]
  have hw : (2:ℝ)^k ≤ 8*((m:ℝ)+1) := by exact_mod_cast hk
  have hx : (2:ℝ)*2^(i+k) ≤ 16*2^i*((m:ℝ)+1) := by
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_left hw h₀.le]
  exact ⟨by exact_mod_cast hx.trans hu,
    hx.trans (by rw [mul_comm _ ((m:ℝ)+1)];gcongr),by linarith⟩

theorem no_crash (hp : (bank p m).Sealed) (x : ℤ) (i : ℕ) : ¬ Crash (bank p m) i x := by
  rintro ⟨hx,z,_,hy,⟨ha,hb⟩,hc⟩
  let d := (2:ℤ)^i*z
  have hh := hp x (x+d) hx
  rw [show 3*(x+d)-2*x=x+3*d by ring,show 2*(x+d)-x=x+2*d by ring] at hh
  exact hh hy ha hb hc

end Erdos195.Sail
