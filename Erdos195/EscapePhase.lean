import Erdos195.EscapeGate

/-! # Phase stabilization using three adjacent anchors on one ray -/

namespace Erdos195.Escape

variable {p : Ranking} {x a b T : ℤ}

structure Phase (p : Ranking) (j : ℤ) : Prop where
  bit : 0 ≤ j ∧ j < 2
  sign : ∃ T : ℤ, ∀ b : ℤ, T ≤ b → (p b < p (b+1) ↔ b%2 = j)

/-- Each of three candidate anchors is before b. Choose one for which
the third and fourth points are both nonminimal in their rows. -/
theorem Road.pulse (h : Road p) (h₀ : 128 ≤ T)
    (ht : ∀ x : ℤ, T ≤ x → Gate p x)
    (hs : ∀ i : ℤ, 0 ≤ i → i ≤ 105 → p i < p b)
    (hb : T ≤ b) (ha : 0 ≤ a) (hu : a ≤ 101) (he : a%2 ≠ b%2)
    (hr : p b < p (b+1)) :
    ∃ z, 2*b-a-3 ≤ z ∧ z ≤ 2*b-a+1 ∧ z%2 = b%2 ∧ p z < p (z+1) := by
  let c (i : ℤ) := 2*b-(a+2*i)
  let d (i : ℤ) := 3*b-2*(a+2*i)
  obtain ⟨i,j,k,hi,hi',hj,hj',hk,hk',u,v⟩ :=
    lanes (fun i => p (c i)) (fun i => p (d i))
      (fun _ _ hz => by have := h.inj hz; unfold c at this; omega)
      (fun _ _ hz => by have := h.inj hz; unfold d at this; omega)
  have hc : p b < p (c i) := (ht b hb).low (by unfold c; omega) (by unfold c; omega)
    (by unfold c; omega) hr u (by unfold c; omega) (by unfold c; omega) (by unfold c; omega)
  have hd := ht (c i) (by unfold c; omega)
  have hn : ¬ p (c i) < p (c i+1) := by
    intro ht'
    have hcd : p (c i) < p (d i) :=
      hd.low (by unfold c d; omega) (by unfold c d; omega) (by unfold c d; omega)
        ht' v (by unfold d; omega) (by unfold d; omega) (by unfold d; omega)
    have hq := h.up (a+2*i) (b-(a+2*i)) (by omega) (by omega)
    rw [show a+2*i+(b-(a+2*i)) = b by omega,
        show a+2*i+2*(b-(a+2*i)) = c i by unfold c; omega,
        show a+2*i+3*(b-(a+2*i)) = d i by unfold d; omega] at hq
    exact hq (hs _ (by omega) (by omega)) hc hcd
  have hh := (hd.either le_rfl (by decide : (0:ℤ) < 1) (by decide)).resolve_left hn
  exact ⟨c i+1,by unfold c; omega,by unfold c; omega,by unfold c; omega,
    by rwa [show c i+1+1 = c i+2*1 by omega]⟩

theorem Road.switch (h : Road p) :
    ∃ T : ℤ, ∀ x : ℤ, T ≤ x → (p x < p (x+1) ↔ ¬ p (x+1) < p (x+2)) := by
  let n := (Finset.Icc (0:ℤ) 105).sup p + 1
  obtain ⟨B,hB⟩ := radius h.inj n
  obtain ⟨W,hW⟩ := h.nodes.root
  let T := max (max 128 W) (B+1)
  have h₀ : 128 ≤ T := by unfold T; omega
  have ht (x : ℤ) (hx : T ≤ x) := hW x (by unfold T at hx; omega)
  have hs (b : ℤ) (hb : T ≤ b) (i : ℤ) (hi : 0 ≤ i) (hu : i ≤ 105) : p i < p b := by
    have hh : p i < n := Nat.lt_succ_of_le (Finset.le_sup (f := p) (Finset.mem_Icc.mpr ⟨hi,hu⟩))
    by_contra! hle
    unfold T at hb
    have := hB b (by omega)
    omega
  refine ⟨T,fun x hx => ⟨?_,?_⟩⟩
  · intro hx' hy
    rw [show x+2 = x+1+1 by omega] at hy
    obtain ⟨l,hl,hl',hl₁,hl₂⟩ := h.pulse h₀ ht (hs x hx) hx
      (a := 100+(1-x%2)) (by omega) (by omega) (by omega) hx'
    obtain ⟨m,hm,hm',hm₁,hm₂⟩ := h.pulse h₀ ht (hs (x+1) (by omega)) (by omega)
      (a := 50+x%2) (by omega) (by omega) (by omega) hy
    obtain ⟨r,hr,hr',hr₁,hr₂⟩ := h.pulse h₀ ht (hs x hx) hx
      (a := 1-x%2) (by omega) (by omega) (by omega) hx'
    obtain ⟨H,hh,w⟩ := (ht l (by omega)).grid
    exact w.zigzag le_rfl (by omega : l < m) (by omega : m < r) (by omega) (by omega)
      (by omega) hl₂ hm₂ hr₂
  · intro hn
    exact ((ht x hx).either le_rfl (by decide : (0:ℤ) < 1) (by decide)).resolve_right
      (by simpa using hn)

theorem Road.settle (h : Road p) : ∃ j, Phase p j := by
  obtain ⟨b,hb⟩ := h.switch
  let j := if p b < p (b+1) then b%2 else 1-b%2
  have hj : 0 ≤ j ∧ j < 2 := by unfold j; split <;> omega
  have hh (n : ℕ) : p (b+n) < p (b+n+1) ↔ (b+(n:ℤ))%2 = j := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,add_zero]
      unfold j; split <;> omega
    | succ n ih =>
      have ht := hb (b+n) (by omega)
      push_cast
      rw [← add_assoc,show b+(n:ℤ)+1+1 = b+n+2 by omega]
      omega
  refine ⟨j,hj,b,fun x hx => ?_⟩
  simpa only [show b+((x-b).toNat:ℤ) = x by omega] using hh (x-b).toNat

end Erdos195.Escape
