import Erdos195.SieveMass

/-!
# Finite saturation along the active levels

A floor at t costs the charge of the first t shells plus the right
endpoint of the current code interval. A required predecessor may
double the radius (with an offset) but strictly improves the code
at the next precision. Divergence guarantees a finite stopping floor.
-/

namespace Erdos195.Sieve

open Ray

def floor₀ (M : ℕ) := 12*M+8

def Accepted (D : Set ℕ) (M : ℕ) (e : Preference) (x : ℤ) := ∃ t : ℕ,
  2*(x.natAbs+M) < 2^t ∧ paid D t + upper D e x t ≤ paid D (floor₀ M) + 1

variable {D : Set ℕ} {M k : ℕ} {e : Preference} {x y : ℤ}

theorem accept_small (hx : x.natAbs ≤ 5*M+3) : Accepted D M e x :=
  ⟨floor₀ M,lt_trans (by unfold floor₀; omega) Nat.lt_two_pow_self,
    add_le_add_right (upper_le _ _ _ _) _⟩

theorem Accepted.close (hx : Accepted D M e x) (hs : y.natAbs ≤ 2*x.natAbs+M)
    (s : Split k y x) (hk : k ∈ D) (ho : code e y < code e x) : Accepted D M e y := by
  obtain ⟨t,ht,hu⟩ := hx
  have hh : k < t+1 := s.low (by rw [pow_succ]; omega)
  exact ⟨t+1,by rw [pow_succ]; omega,(cheaper s hk ho hh).trans hu⟩

theorem Accepted.bound (hx : Accepted D M e x) {N : ℕ}
    (hN : paid D (floor₀ M) + 1 < paid D N) : x.natAbs ≤ 2^N := by
  obtain ⟨t,ht,hu⟩ := hx
  have hl : t < N := by
    by_contra! h
    have := paid_mono D h
    have : 0 < upper D e x t := by unfold upper; positivity
    linarith
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hl.le
  omega

def Face (i : ℕ) (x : ℤ) := if i % 2 = 0 then 0 ≤ x else x ≤ 0

theorem face_two (i : ℕ) (x : ℤ) : Face (i+2) x ↔ Face i x := by
  unfold Face
  split_ifs <;> omega

structure Row where
  M : ℕ
  L : ℕ
  K : ℕ
  N : ℕ
  A : Set ℕ
  deep : 4*M + 4 ≤ L
  gap : L < K
  spill : paid A (floor₀ M) + 1 < paid A N
  room : 2*2^N < 2^K

namespace Row

abbrev cap (R : Row) := 2^R.N
def top (R : Row) := 5*(R.cap+R.K+1)

def S (R : Row) (i : ℕ) (q : Preference) : Set ℤ :=
  {x | Face i x ∧ Accepted R.A R.M q x}

variable (R : Row) {i : ℕ} {q : Preference}

theorem bound (hx : x ∈ R.S i q) : x.natAbs ≤ R.cap := hx.2.bound R.spill

theorem finite (i : ℕ) (q : Preference) : (R.S i q).Finite :=
  (Set.finite_Icc (-(R.cap:ℤ)) R.cap).subset (fun x hx =>
    Set.mem_Icc.mpr (by have := R.bound hx; omega))

theorem cover (hf : Face i x) (hx : x.natAbs ≤ 5*R.M+3) : x ∈ R.S i q :=
  ⟨hf,accept_small hx⟩

theorem down (hx : x ∈ R.S i q) (hy : Face i y) (hs : y.natAbs ≤ 2*x.natAbs+R.M)
    (s : Split k y x) (hk : k ∈ R.A) (ho : code q y < code q x) : y ∈ R.S i q :=
  ⟨hy,hx.2.close hs s hk ho⟩

theorem enough : R.M ≤ R.cap := by
  have hs : Accepted R.A R.M (fun _ _ => 0) (R.M:ℤ) := accept_small (by simp; omega)
  exact_mod_cast hs.bound R.spill

end Row
end Erdos195.Sieve
