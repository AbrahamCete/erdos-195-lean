import Erdos195.Binary

/-!
# Changing a binary preference outside a protected initial segment

The finite rank sees only the first K bits. At every higher split the
central representative of a residue class is favoured in the current
batch; the opposite bit is favoured in the continuation.
-/

namespace Erdos195.Ray

def Split (k : ℕ) (u v : ℤ) : Prop :=
  ∃ (r a b : ℤ), 0 ≤ r ∧ r < 2^k ∧ a%2 ≠ b%2 ∧
    u = 2^k*a+r ∧ v = 2^k*b+r

theorem split_exists {u v : ℤ} (h : u ≠ v) : ∃ k, Split k u v :=
  first_split u v h

def current (e : Preference) (M K : ℕ) : Preference := fun k r =>
  if k < K then e k r else if r + M < 2^k then 0 else 1

def nextPref (e : Preference) (M K : ℕ) : Preference := fun k r =>
  if k < K then e k r else 1 - current e M K k r

def lowCode (e : Preference) (K : ℕ) (x : ℤ) : Lex (Fin K → Bool) :=
  toLex fun i => key e x i

noncomputable def index (e : Preference) (K : ℕ) (x : ℤ) : ℕ :=
  (Set.Iio (lowCode e K x)).ncard

namespace Split

variable {k K : ℕ} {u v : ℤ}

theorem symm (s : Split k u v) : Split k v u := by
  obtain ⟨r,a,b,hr,hr',hd,hx,hy⟩ := s
  exact ⟨r,b,a,hr,hr',hd.symm,hy,hx⟩

theorem ne (s : Split k u v) : u ≠ v := by
  obtain ⟨r,a,b,_,_,hd,rfl,rfl⟩ := s
  intro he
  exact hd (congrArg (· % 2) (mul_left_cancel₀ (by positivity : (2:ℤ)^k ≠ 0)
    (add_right_cancel he)))

theorem low (s : Split k u v) (h : (u-v).natAbs < 2^K) : k < K := by
  have hn := s.ne
  obtain ⟨r,a,b,_,_,_,rfl,rfl⟩ := s
  have hd : (2:ℤ)^k ∣ 2^k*a+r-(2^k*b+r) := ⟨a-b, by ring⟩
  have hm := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hn)
  rw [Int.natAbs_pow, show (2:ℤ).natAbs = 2 from rfl] at hm
  by_contra! h'
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h').trans hm)) h

theorem third (s : Split k u v) : Split k (2*v-u) v := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  exact ⟨r,2*b-a,b,hr,hr',by omega,by ring,rfl⟩

theorem last (s : Split k u v) : Split k (2*v-u) (3*v-2*u) := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  exact ⟨r,2*b-a,3*b-2*a,hr,hr',by omega,by ring,by ring⟩

theorem order_third (s : Split k u v) (e : Preference) :
    code e (2*v-u) < code e v ↔ code e u < code e v := by
  obtain ⟨r,a,b,_,_,hd,rfl,rfl⟩ := s
  rw [show (2:ℤ)*(2^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring,
      code_split e k r (a := 2*b-a) (b := b) (by omega), code_split e k r hd]
  omega

theorem order_last (s : Split k u v) (e : Preference) :
    code e (2*v-u) < code e (3*v-2*u) ↔ code e u < code e v := by
  obtain ⟨r,a,b,_,_,hd,rfl,rfl⟩ := s
  rw [show (2:ℤ)*(2^k*b+r)-(2^k*a+r) = 2^k*(2*b-a)+r by ring,
      show (3:ℤ)*(2^k*b+r)-2*(2^k*a+r) = 2^k*(3*b-2*a)+r by ring,
      code_split e k r (a := 2*b-a) (b := 3*b-2*a) (by omega), code_split e k r hd]
  omega

theorem congr (s : Split k u v) {e e' : Preference} (he : e k = e' k) :
    code e u < code e v ↔ code e' u < code e' v := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  rw [code_split _ _ _ hd, code_split _ _ _ hd, bit_canonical _ k hr hr',
      bit_canonical _ k hr hr', he]

theorem turn (s : Split k u v) {q z : Preference}
    (he : ∀ r, z k r = 1 - q k r) (hu : code q u < code q v) : code z v < code z u := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  rw [code_split _ _ _ hd, bit_canonical _ k hr hr'] at hu
  rw [code_split _ _ _ hd.symm, bit_canonical _ k hr hr', he]
  omega

theorem same (M : ℕ) (s : Split k u v) (hk : k < K) (e : Preference) :
    (code (current e M K) u < code (current e M K) v ↔ code e u < code e v) ∧
    (code (nextPref e M K) u < code (nextPref e M K) v ↔ code e u < code e v) := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  simp only [code_split _ _ _ hd, bit_canonical _ k hr hr', current, nextPref,
    ite_eq_left hk, and_self, iff_self]

theorem central {M : ℕ} (s : Split k u v) (hk : K ≤ k) (e : Preference)
    (hu : u.natAbs ≤ M) (hM : 2*M < 2^K) :
    code (current e M K) u < code (current e M K) v := by
  have hh := hM.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have he : 2*(M : ℤ) < 2^k := by exact_mod_cast hh
  obtain ⟨r,a,b,hr,hr',hd,ha,hb⟩ := s
  have hdiv : u / 2^k = a := by
    rw [ha, add_comm _ r, Int.add_mul_ediv_left _ _ (by positivity),
        Int.ediv_eq_zero_of_lt hr hr', zero_add]
  rw [ha, hb, code_split _ k r hd, bit_canonical _ k hr hr']
  simp only [current, ite_eq_right (not_lt.mpr hk)]
  rcases le_or_gt 0 u with h | h
  · have : a = 0 := hdiv.symm.trans (Int.ediv_eq_zero_of_lt h (by omega))
    rw [this] at ha ⊢
    rw [mul_zero, zero_add] at ha
    rw [ite_eq_left (by omega : r + M < 2^k)]
  · have : a = -1 := hdiv.symm.trans (Int.ediv_eq_neg_one_of_neg_of_le h (by omega))
    rw [this] at ha ⊢
    rw [mul_neg_one] at ha
    rw [ite_eq_right (by omega : ¬r + M < 2^k)]
    decide

theorem index_lt (s : Split k u v) (hk : k < K) {e : Preference}
    (hu : code e u < code e v) : index e K u < index e K v := by
  have hl : lowCode e K u < lowCode e K v := by
    obtain ⟨r,a,b,_,_,hd,rfl,rfl⟩ := s
    have hc := (code_split e k r hd).mp hu
    change ∃ i : Fin K, (∀ j, j < i → key e (2^k*a+r) j = key e (2^k*b+r) j) ∧
      key e (2^k*a+r) i < key e (2^k*b+r) i
    refine ⟨⟨k,hk⟩, fun j hj => (key_below e hj r a).trans (key_below e hj r b).symm, ?_⟩
    change key e (2^k*a+r) k < key e (2^k*b+r) k
    rw [key_at, key_at]
    simp [← hc, hd.symm]
  exact Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hl)

theorem index_eq (s : Split k u v) (hk : K ≤ k) (e : Preference) :
    index e K u = index e K v := by
  have he : lowCode e K u = lowCode e K v := by
    obtain ⟨r,a,b,_,_,_,rfl,rfl⟩ := s
    apply ofLex.injective
    funext j
    exact (key_below e (j.isLt.trans_le hk) r a).trans
      (key_below e (j.isLt.trans_le hk) r b).symm
  unfold index
  rw [he]

end Split

theorem code_cases {u v : ℤ} (h : u ≠ v) (e : Preference) :
    code e u < code e v ∨ code e v < code e u :=
  lt_or_gt_of_ne (fun he => h (code_injective e he))

end Erdos195.Ray
