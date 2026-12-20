import Erdos195.HarbourClose
import Erdos195.SievePromotion

/-!
# Alternating ray supports with persistent reversals

The first row contains only zero. The low preferences always reverse.
At a new level the choice is the opposite of the old-positive-first
rule: a representative in the central box loses on either ray.
-/

namespace Erdos195.Harbour

open Sieve Ray

def depth (M : ℕ) := 4*M+4

def outer (i M : ℕ) : Preference := fun k r =>
  if i%2 = 0 then if 2^k-r ≤ (M:ℤ) then 0 else 1
  else if r ≤ (M:ℤ) then 1 else 0

def reset (i M : ℕ) (e : Preference) : Preference := fun k r =>
  if k < depth M then 1 - e k r else outer i M k r

theorem tall {M k : ℕ} (h : depth M ≤ k) : 2*(M:ℤ) < 2^k := by
  have hh : 2*M < 2^k := lt_trans (by unfold depth at h; omega) Nat.lt_two_pow_self
  exact_mod_cast hh

theorem outer_slow {e : Preference} {i M : ℕ} (h : ∀ k ≥ depth M, e k = outer i M k) :
    Fibre.Slow e M (depth M) := by
  intro x hx k hk
  have hh := tall hk
  rcases le_or_gt 0 x with hp | hn
  · rw [low_bit _ hp (by omega),h k hk]
    unfold outer
    split_ifs <;> simp <;> omega
  · rw [upper_bit _ hn (by omega),h k hk]
    unfold outer
    split_ifs <;> simp <;> omega

structure Pier (u : ℕ → ℕ) (i : ℕ) where
  M : ℕ
  C : ℕ
  q : Preference
  F : Set ℤ
  high : ∀ k ≥ depth M, q k = outer i M k
  cover : Box (5*M) ⊆ F
  bound : ∀ x ∈ F, x.natAbs ≤ C
  down : ∀ x ∈ F, ∀ y, Request Set.univ u q (Box M) (depth M) M y x → y ∈ F

namespace Pier

variable {u : ℕ → ℕ} {i : ℕ} (R : Pier u i)

def top := 10*(R.C+1)

theorem enough : R.M ≤ R.C := by
  have h := R.bound (R.M:ℤ) (R.cover (by change _ ≤ 5*R.M; simp; omega))
  simpa using h

theorem slow : Fibre.Slow R.q R.M (depth R.M) := outer_slow R.high

def seed (u : ℕ → ℕ) : Pier u 0 where
  M := 0
  C := 0
  q := outer 0 0
  F := Box 0
  high _ _ := rfl
  cover := Set.Subset.rfl
  bound _ h := h
  down := by
    rintro x hx y ⟨_,_,_,hy,_⟩
    change x.natAbs ≤ 0 at hx
    change y.natAbs ≤ 0
    omega

def Next (g : ℕ → ℕ) (S : Pier u (i+1)) :=
  (i+10)*(R.C+1) + R.top + g R.top < S.M ∧
  ∀ k < depth S.M, ∀ r, S.q k r = 1 - R.q k r

theorem successor (hd : Free Set.univ u) (hm : Monotone u) (T : ℕ) (g : ℕ → ℕ) :
    ∃ S : Pier u (i+1), T < S.M ∧ R.Next g S := by
  let M := (i+10)*(R.C+1) + R.top + g R.top + T + 1
  let q := reset (i+1) M R.q
  obtain ⟨F,hF,hc,hf⟩ := close hd hm q (finite_box M) (depth M) M (finite_box (5*M))
  obtain ⟨C,hb⟩ := finite_bound hF
  have hh (k : ℕ) (hk : depth M ≤ k) : q k = outer (i+1) M k := by
    funext r
    simp [q,reset,not_lt.mpr hk]
  refine ⟨⟨M,C,q,F,hh,hc,hb,hf⟩,?_,?_,?_⟩
  · change T < M
    unfold M
    omega
  · change _ < M
    unfold M
    omega
  · intro k hk r
    change k < depth M at hk
    change q k r = _
    simp [q,reset,hk]

end Pier

structure Run (u g : ℕ → ℕ) (T : ℕ) where
  R : ∀ i, Pier u i
  start : (R 0).C = 0
  big : ∀ i, T < (R (i+1)).M
  next : ∀ i, (R i).Next g (R (i+1))

theorem run {u : ℕ → ℕ} (hd : Free Set.univ u) (hm : Monotone u)
    (T : ℕ) (g : ℕ → ℕ) : Nonempty (Run u g T) := by
  choose mk hb hn using fun i (r : Pier u i) => r.successor hd hm T g
  let R : ∀ i, Pier u i := Nat.rec (Pier.seed u) mk
  exact ⟨⟨R,rfl,fun i => hb i (R i),fun i => hn i (R i)⟩⟩

end Erdos195.Harbour
