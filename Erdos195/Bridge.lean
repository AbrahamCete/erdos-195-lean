import Erdos195.Reflect

/-!
# The reflected binary order

Reflection complements both the low residue and the bit at the split.
The preference bit itself does not change under this correspondence.
-/

namespace Erdos195.Ray

def dual (e : Preference) : Preference := fun k r => e k (2^k-1-r)

@[simp] theorem dual_dual (e : Preference) : dual (dual e) = e := by
  funext k r
  simp [dual]

theorem dual_congr {k : ℕ} {e f : Preference} (he : e k = f k) : dual e k = dual f k := by
  funext r
  rw [dual,dual,he]

variable {k : ℕ} {u v : ℤ}

private theorem reverse_block (k : ℕ) (a r : ℤ) :
    rev (2^k*a+r) = 2^k*(-a-1)+(2^k-1-r) := by unfold rev; ring

theorem Split.mirror (s : Split k u v) : Split k (rev u) (rev v) := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  exact ⟨2^k-1-r,-a-1,-b-1,by omega,by omega,by omega,reverse_block _ _ _,reverse_block _ _ _⟩

theorem Split.dual_lt (s : Split k u v) {e : Preference}
    (h : code e u < code e v) : code (dual e) (rev v) < code (dual e) (rev u) := by
  obtain ⟨r,a,b,hr,hr',hd,rfl,rfl⟩ := s
  rw [code_split _ _ _ hd,bit_canonical _ k hr hr'] at h
  rw [reverse_block,reverse_block,code_split _ k (2^k-1-r)
    (a := -b-1) (b := -a-1) (by omega),
    bit_canonical _ k (by omega : 0 ≤ (2:ℤ)^k-1-r) (by omega),dual,
    show (2:ℤ)^k-1-(2^k-1-r) = r by omega]
  omega


/-- Only low bits enter obligations involving a bounded, already seen start. -/
theorem Stable.change_on {A : Set ℤ} {t : Tape} {e f : Preference} {M K : ℕ}
    (h : Stable A t e) (hs : Scope t A M) (hd : 2*M < 2^K)
    (he : ∀ j, j < K → e j = f j) : Stable A t f := by
  constructor
  · intro x y hx hy hyx hn
    obtain ⟨j,s⟩ := split_exists (show x ≠ y by omega)
    have hm := hs x hx (.inl (by omega))
    exact (s.congr (he _ (s.low (lt_of_le_of_lt (by omega) hd)))).mp
      (h.down x y hx hy hyx hn)
  · intro a b ha hab hb hb' hc
    rcases h.pair a b ha hab hb hb' hc with ho | ⟨hl,ho | ⟨hn,hr⟩⟩
    · exact .inl ho
    · exact .inr ⟨hl,.inl ho⟩
    obtain ⟨j,s⟩ := split_exists (show a ≠ b by omega)
    have hma := hs _ (hab.trans hb) (.inr ha)
    have hmb := hs _ hb (.inl hb')
    exact .inr ⟨hl,.inr ⟨hn,(s.last.symm.congr (he _
      (s.low (lt_of_le_of_lt (by omega) hd)))).mp hr⟩⟩

theorem Stable.change {A : Set ℤ} {t : Tape} {e f : Preference} {M K : ℕ}
    (h : Stable A t e) (hs : t.size M) (hd : 2*M < 2^K)
    (he : ∀ j, j < K → e j = f j) : Stable A t f :=
  h.change_on (fun _ hx _ => hs _ hx) hd he

open scoped Classical

/-- At each high split the unique old representative, if any, gets priority.
Otherwise the zero bit gets priority. -/
noncomputable def select (t : Tape) (e : Preference) (K : ℕ) : Preference :=
  fun k r => if k < K then e k r else if t.Seen (r-2^k) then 1 else 0

noncomputable def update (t : Tape) (e : Preference) (K : ℕ) : Preference :=
  fun k r => if k < K then e k r else 1 - select t e K k r

theorem select_low (t : Tape) (e : Preference) {j K : ℕ} (hj : j < K) :
    select t e K j = e j ∧ update t e K j = e j := by
  constructor <;> funext r <;> simp [select, update, hj]

private theorem quotient {x r a : ℤ} (hr : 0 ≤ r) (hr' : r < 2^k)
    (hx : x = 2^k*a+r) : x / 2^k = a := by
  rw [hx,add_comm _ r,Int.add_mul_ediv_left _ _ (by positivity),
    Int.ediv_eq_zero_of_lt hr hr', zero_add]

theorem select_step {t z : Tape} {e : Preference} {M K : ℕ} {F : Set ℤ}
    (hs : t.size M) (hd : 2*M < 2^K) (hF : Saturated e M K F)
    (hu : Adds t z F (select t e K)) :
    Step Set.univ t z e M K F (select t e K) (update t e K) := by
  refine ⟨hu,fun _ hx _ => hs _ hx,hd,hF,fun _ hj => select_low _ _ hj,?_,?_⟩
  · intro j hj r
    simp [update,not_lt.mpr hj]
  intro j hj x y hx _ sp
  have hh := hd.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have he : 2*(M : ℤ) < 2^j := by exact_mod_cast hh
  have hm := hs _ hx
  obtain ⟨r,a,b,hr,hr',hd',ha,hb⟩ := sp
  have hdiv := quotient hr hr' ha
  rw [ha,hb,code_split _ _ _ hd',bit_canonical _ j hr hr']
  simp only [select,ite_eq_right (not_lt.mpr hj)]
  rcases le_or_gt 0 x with h | h
  · have eq : a = 0 := hdiv.symm.trans (Int.ediv_eq_zero_of_lt h (by omega))
    rw [eq,mul_zero,zero_add] at ha
    have hn : ¬t.Seen (r-2^j) := fun h' => by have := hs _ h'; omega
    rw [eq,ite_eq_right hn]
  · have eq : a = -1 := hdiv.symm.trans (Int.ediv_eq_neg_one_of_neg_of_le h (by omega))
    rw [eq,mul_neg_one] at ha
    have hy : t.Seen (r-2^j) := by rwa [show r-2^j = x by omega]
    rw [eq,ite_eq_left hy]
    decide

theorem far_cross {t : Tape} {e : Preference} {M K : ℕ} {c b : ℤ}
    (hs : t.size M) (hk : K ≤ k) (s : Split k c b) (hc : c < 0) (hb : 0 ≤ b)
    (hn : ¬t.Seen c) (he : code (select t e K) c < code (select t e K) b) :
    2^k-(M:ℤ) ≤ b ∧ c < -(2:ℤ)^k := by
  obtain ⟨r,x,y,hr,hr',hd,hx,hy⟩ := s
  rw [hx,hy,code_split _ _ _ hd,bit_canonical _ k hr hr'] at he
  simp only [select,ite_eq_right (not_lt.mpr hk)] at he
  constructor
  · by_contra! h
    have eq : y = 0 := (quotient hr hr' hy).symm.trans (Int.ediv_eq_zero_of_lt hb (by omega))
    rw [eq,mul_zero,zero_add] at hy
    have hn' : ¬t.Seen (r-2^k) := fun h' => by have := hs _ h'; omega
    rw [ite_eq_right hn'] at he
    omega
  · by_contra! h
    have eq : x = -1 := (quotient hr hr' hx).symm.trans
      (Int.ediv_eq_neg_one_of_neg_of_le hc (by omega))
    rw [eq,mul_neg_one] at hx
    rw [show r-2^k = c by omega,ite_eq_right hn] at he
    omega

end Erdos195.Ray
