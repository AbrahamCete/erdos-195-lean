import Erdos195.AlbumLimit
import Erdos195.LaneNat

/-!
# Classification of the directional limit points

The possible 2-adic limits of permutations avoiding increasing fours
and decreasing threes are exactly the points outside the embedded
nonnegative integers. The construction can start at zero.
-/

namespace Erdos195

namespace Album

open Escape

variable {s : Signal} {p r : ℕ → ℕ} {f : ℕ ≃ ℕ}

def Reads (s : Signal) (r : ℕ → ℕ) :=
  ∀ k : ℕ, r (k+1) = r k + 2^k*s.read k

def Signal.drop (s : Signal) (k : ℕ) : Signal where
  read i := s.read (k+i)
  bit i := s.bit (k+i)
  live n := by
    obtain ⟨i,hi,he⟩ := s.live (k+n)
    exact ⟨i-k,by omega,by rwa [show k+(i-k) = i by omega]⟩

private theorem eq_signal {u v : Signal} (h : ∀ i, u.read i = v.read i) : u = v := by
  cases u; cases v
  congr 1
  exact funext h

theorem Stable.along (h : Stable s p) (e : Reads s r) (hz : r 0 = 0) (k : ℕ) :
    Stable (s.drop k) (fun x => p (r k+2^k*x)) := by
  induction k with
  | zero =>
    rw [show s.drop 0 = s by apply eq_signal; intro i; simp [Signal.drop]]
    simpa [hz] using h
  | succ k ih =>
    have hh := ih.next
    have hg : (s.drop k).next = s.drop (k+1) := by
      apply eq_signal
      intro i
      simp only [Signal.drop,Signal.next]
      congr 1; omega
    rw [hg] at hh
    have he : (s.drop k).head = s.read k := by simp [Signal.head,Signal.drop]
    simp only [he] at hh
    rw [show (fun x => p (r (k+1)+2^(k+1)*x)) =
        (fun x => p (r k+2^k*(2*x+s.read k))) by
      funext x; rw [e]; congr 1; ring]
    exact hh

private theorem decode (h : Coherent r) (hn : ∀ a : ℕ, ∃ k : ℕ, r k ≠ a%2^k) :
    ∃ s : Signal, Reads s r := by
  let b := fun k : ℕ => r (k+1)/2^k
  have hb (k) : b k ≤ 1 := by
    have ht := (h (k+1)).1
    rw [pow_succ'] at ht
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^k)).mpr ht)
  have he (k) : r (k+1) = r k + 2^k*b k := by
    simpa only [b,(h k).2] using (Nat.mod_add_div (r (k+1)) (2^k)).symm
  have hl (n : ℕ) : ∃ i, n ≤ i ∧ b i = 1 := by
    by_contra! hno
    have ht (i : ℕ) (hi : n ≤ i) : r i = r n := by
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        have := hno i hi
        have := hb i
        rw [he,show b i = 0 by omega,mul_zero,add_zero,ih]
    obtain ⟨k,hk⟩ := hn (r n)
    rcases le_total n k with hw|hw
    · have hq := (h k).1
      rw [ht k hw] at hq hk
      exact hk (Nat.mod_eq_of_lt hq).symm
    apply hk
    clear hk ht hno
    induction n, hw using Nat.le_induction with
    | base => exact (Nat.mod_eq_of_lt (h k).1).symm
    | succ i hi ih =>
      rw [← Nat.mod_mod_of_dvd _ (pow_dvd_pow (2:ℕ) hi),(h i).2]
      exact ih
  exact ⟨⟨b,hb,hl⟩,he⟩

private theorem one_contact (h : Limit f.symm r) (k j : ℕ) :
    ∃ x : ℕ, 2^k ≤ x ∧ f.symm j < f.symm x ∧ x%2^(k+1) = r (k+1) ∧
      f.symm x ≤ x ∧ (f.symm (x+2^k) ≤ x+2^k → False) := by
  obtain ⟨T,ht⟩ := (h (k+1)).2.2 1
  let L := (Finset.range (f.symm j+1)).sup f
  obtain ⟨x,hx,he,hp⟩ := h.hits (k+1) (T+L+2^k+1)
  have hw : f.symm j < f.symm x := by
    by_contra! hh
    have hb : f (f.symm x) ≤ L := Finset.le_sup (f := f)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hh))
    rw [f.apply_symm_apply] at hb
    omega
  refine ⟨x,by omega,hw,he,hp,fun hg => ?_⟩
  have ha := ht (x+2^k) (by omega) (by simpa using hg)
  have hd : 2^(k+1) ∣ 2^k := by
    have hh : (2:ℤ)^(k+1) ∣ ((↑(x+2^k):ℤ)-x) :=
      Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (by exact_mod_cast ha.trans he.symm))
    push_cast at hh
    rw [add_sub_cancel_left] at hh
    exact_mod_cast hh
  have := Nat.le_of_dvd (by positivity) hd
  rw [pow_succ] at this
  have : 0 < (2:ℕ)^k := by positivity
  omega

theorem Stable.identifies (h : Stable s f.symm) (g : Limit f.symm r) {u : ℕ → ℕ}
    (hu : Reads s u) (hz : u 0 = 0) : r = u := by
  funext k
  induction k with
  | zero =>
    have := (g 0).1
    rw [pow_zero] at this
    omega
  | succ k ih =>
    let j := s.read k
    let a := u k+2^k*j
    obtain ⟨x,hx,hb,he,hp,hn⟩ := one_contact g k a
    have hm : x%2^k = u k := by
      rw [← Nat.mod_mod_of_dvd x (pow_dvd_pow (2:ℕ) (Nat.le_succ k)),he,(g k).2.1,ih]
    let b := x/2^k
    have hq : u k+2^k*b = x := by rw [← hm]; exact Nat.mod_add_div _ _
    have ht : 0 < b := Nat.div_pos hx (by positivity)
    have hv : b%2 = j := by
      by_contra hno
      have hh := h.along hu hz k
      have hj : (s.drop k).head = j := by simp [j,Signal.drop,Signal.head]
      have h₀ : f.symm (u k+2^k*(s.drop k).head) < f.symm (u k+2^k*b) := by
        rw [hj,hq]; exact hb
      have hl := hh.delay b (by rwa [hj]) ht h₀
      rw [show u k+2^k*(b+1) = x+2^k by rw [mul_add,mul_one,← add_assoc,hq],hq] at hl
      exact hn (by omega)
    rw [← he,pow_succ,Nat.mod_mul,hm,hu]
    exact congrArg (fun z => u k+2^k*z) hv

theorem realize (h : Coherent r) (hn : ∀ a : ℕ, ∃ k : ℕ, r k ≠ a%2^k) :
    ∃ f : ℕ ≃ ℕ, f 0 = 0 ∧ Forward f.symm ∧
      (∀ a t : ℕ, 0 < t → f.symm (a+2*t) < f.symm (a+t) → f.symm (a+t) < f.symm a → False) ∧
      Limit f.symm r ∧ Concentrated f r := by
  obtain ⟨s,e⟩ := decode h hn
  obtain ⟨f,hf,hz⟩ := permutation s
  obtain ⟨_,_,u,⟨hu,hd⟩,_⟩ := directional_escape (f := f) hf.forward hf.backward
  have hr : r 0 = 0 := by have := (h 0).1; rw [pow_zero] at this; omega
  obtain rfl := hf.identifies hu e hr
  exact ⟨f,hz,hf.forward,hf.backward,hu,hd⟩

end Album

open Escape

/-- The possible 2-adic limits, with or without the initial-zero
normalization, are exactly the points outside the ordinary ray. -/
theorem directional_limits (r : ℕ → ℕ) :
    (Coherent r ∧ ∀ a : ℕ, ∃ k : ℕ, r k ≠ a%2^k) ↔
    ∃ f : ℕ ≃ ℕ, f 0 = 0 ∧ Forward f.symm ∧
      (∀ a t : ℕ, 0 < t → f.symm (a+2*t) < f.symm (a+t) → f.symm (a+t) < f.symm a → False) ∧
      Limit f.symm r ∧ Concentrated f r := by
  refine ⟨fun h => Album.realize h.1 h.2,?_⟩
  rintro ⟨f,_,h,h₃,he,_⟩
  obtain ⟨u,hu,_,hn⟩ := directional_nonordinary h h₃
  rw [he.unique hu] at hn
  exact ⟨fun k => ⟨(he k).1,(he k).2.1⟩,hn⟩

end Erdos195
