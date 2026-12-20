import Erdos195.StackBoost

/-!
# Multiplicity-preserving full-depth replacement

The two centre classes differ at the last available bit. At least half
of a low class is usable for one of them. Two arms of the resulting grid
recover sixteen shares of representatives from eight and fourteen.
-/

namespace Erdos195.Stack

variable {V R H U T j a b t r l : ℤ} {K s m L k n : ℕ}

theorem Slot.fine (h : Slot k t a) (hn : ¬Slot (k+1) t a) :
    Slot (k+1) (t+2^k) a := by
  obtain ⟨i,hi⟩ := h
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with he|he
  · exact False.elim (hn ⟨i/2,by rw [hi]; nth_rw 1 [he]; ring⟩)
  · exact ⟨i/2,by rw [hi]; nth_rw 1 [he]; ring⟩

theorem Slot.combine (ha : Slot (k+2) (2*t-(2*r+j)+2^(k+1)*l) a)
    (hb : Slot (k+1) (t+2^k*l) b) : Slot (k+2) (2*r+j) (2*b-a) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨u,hu⟩ := hb
  exact ⟨u-i,by rw [hi,hu]; ring⟩

namespace Tower

variable {v : Tower K V R}

structure Pair (v : Tower K V R) (n k m : ℕ) (H U j t : ℤ) : Prop where
  slow : t%2 ≠ j
  rows : ∀ l : ℤ, 0 ≤ l → l ≤ 1 →
    Supply (14*m) (v.Part n (Shell H U) (k+1) (t+2^k*l))

structure Phase (v : Tower K V R) (n k m : ℕ) (T H U j t : ℤ) : Prop where
  low : v.Low n T (k+1) m
  floor : v.Floor n T
  span : Narrow R H U
  large : R*T ≤ H
  bit : 0 ≤ j ∧ j < 2
  thin : Thin K (Hit v.p v.u V R j (Shell H U))
  pair : v.Pair n k m H U j t

theorem kickoff (lo : v.Low n T (k+1) m) (hf : v.Floor n T)
    (hs : Narrow R H U) (hh : R*T ≤ H) (hi : v.High n H U (k+1) m) :
    ∃ j t, v.Phase n k m T H U j t := by
  obtain ⟨j,hj,h⟩ := v.base hs
  exact ⟨j,1-j,lo,hf,hs,hh,hj,h,⟨by omega,fun _ _ _ => hi _⟩⟩

namespace Phase

variable (f : v.Phase n k m T H U j t) (c : Kit K s m L V R)

include f c

theorem lift (hk : k+1 ≤ L) :
    ∃ B, Shell H U B ∧ (v.down j).High n (2*B-T) (2*B) k m := by
  obtain ⟨E,he,hg⟩ := f.low.rich c hk f.thin
  have := c.pos
  obtain ⟨b,⟨hb,hu,hz⟩,hn⟩ := (f.pair.rows 0 le_rfl (by decide)).pick
    (by omega : m < 14*m) he
  have he' : b%2 ≠ j := by have h₁ := hz.even; simp only [mul_zero,add_zero] at h₁; have := f.pair.slow; omega
  exact ⟨v.u b,hu,(hg b hn).images f.bit le_rfl le_rfl c.start
    (returns c f.floor hb hu he' (f.large.trans hu.1))⟩

private theorem deliver (hk : 1 ≤ k) (hl : 0 ≤ l) (hu : l ≤ 1)
    (low : Supply (8*m) (v.Part n (Shell V T) (k+2) (2*t-(2*r+j)+2^(k+1)*l))) :
    Supply (16*m) ((v.down j).Part n (Shell V (2*U)) (k+1) r) := by
  obtain ⟨A,ha,g⟩ := low
  obtain ⟨B,hb,z⟩ := f.pair.rows l hl hu
  let Q (x : ℤ) := v.Part n (Shell V (2*U)) (k+2) (2*r+j) x
  have place : Supply (16*m) Q := by
    apply cross f.thin c.toSize ha hb
    intro x hx y hy hn
    obtain ⟨px,tx,ix⟩ := g x hx
    obtain ⟨py,ty,iy⟩ := z y hy
    have hz : (2:ℤ)^k*l%2 = 0 := by
      obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le hk
      rw [e,pow_add,pow_one,mul_assoc]
      omega
    have slow : y%2≠j := by have := iy.even; have := f.pair.slow; omega
    have fast : x%2=j := by
      have e := ix.even
      have := f.bit
      rw [show (2:ℤ)^(k+1)*l = 2*(2^k*l) by ring] at e
      omega
    have h₀ := returns c f.floor py ty slow (f.large.trans ty.1) x px tx fast hn
    refine ⟨h₀,?_,ix.combine iy⟩
    rw [v.third]
    have := c.start
    have := f.large
    have := mul_le_mul_of_nonneg_right c.big
      (show 0 ≤ T by have := tx.1; have := tx.2; omega)
    unfold Shell at *
    omega
  apply place.map (fun x => (x-j)/2)
  · rintro x ⟨hx,he,hz⟩
    obtain ⟨e,hs⟩ := hz.down
    exact ⟨show v.p (2*((x-j)/2)+j) < n by rw [e]; exact hx,
      show Shell _ _ (v.u (2*((x-j)/2)+j)) by rw [e]; exact he,hs⟩
  · intro x y hx hy he
    have := hx.2.2.down.1
    have := hy.2.2.down.1
    omega

theorem renew (hk : 1 ≤ k) : (v.down j).Low n (2*U) (k+1) m := by
  intro r
  let a := 2*t-(2*r+j)
  have old := f.low a
  rw [show 16*m = 2*(8*m) by omega] at old
  rcases old.half (Slot (k+2) a) with h|h
  · apply deliver f c (l := 0) hk le_rfl (by decide)
    simpa [Part,a] using h.mono (P := v.Part n (Shell V T) (k+2) a)
      (fun _ hx => ⟨hx.1.1,hx.1.2.1,hx.2⟩)
  · apply deliver f c (l := 1) hk (by decide) le_rfl
    rw [mul_one]
    exact h.mono (fun _ hx => ⟨hx.1.1,hx.1.2.1,hx.1.2.2.fine hx.2⟩)

end Phase
end Tower
end Erdos195.Stack
