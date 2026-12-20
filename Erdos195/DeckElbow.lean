import Erdos195.DeckBackstep

/-! # A two-chord return through an interior midpoint -/

namespace Erdos195.Direction

variable {R : RelationZ} {L H a b q g m z : ℤ}

private theorem lower (hg : 2*q ∣ g) : 2*q ∣ 2*g := by
  obtain ⟨i,hi⟩ := hg
  exact ⟨2*i,by rw [hi]; ring⟩

private theorem flip (hd : 2*g ∣ a-b) (z : ℤ) : 2*g ∣ 2*z-a-(2*z-b) := by
  obtain ⟨i,hi⟩ := hd
  exact ⟨-i,by rw [mul_neg,← hi]; ring⟩

private theorem twice (hd : 2*g ∣ a-b) (z : ℤ) : 2*g ∣ 2*a-z-(2*b-z) := by
  obtain ⟨i,hi⟩ := hd
  exact ⟨2*i,by rw [show 2*g*(2*i) = 2*(2*g*i) by ring,← hi]; ring⟩

private theorem advance (he : 2*q ∣ g) (hf : 2*g ∣ m-(a-g)) : 2*q ∣ m-a := by
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := hf
  exact ⟨i*(2*j-1),by rw [← mul_assoc,← hi,show g*(2*j-1) = 2*g*j-g by ring,← hj]; ring⟩

/-- Two consecutive reverse comparisons. The four outside witnesses
are selected from five candidate midpoints at distance at most 8192. -/
private theorem elbow (w : Deck R L H) (hq : 0 < q)
    (hl : 2*(L+buffer)+100000 ≤ 3*a-b) (hu : 3*b-a+100000 ≤ 2*(H-buffer))
    (hab : 100000 ≤ b-a) (e : Across q a b) (hf : Hot R L H b q)
    (hg : 0 < g) (he : 2*q ∣ g) (hs : Hot R L H (a-g) g)
    (hm : a+b-1 ≤ 2*m) (hm' : 2*m ≤ a+b+24000) (hd : 2*g ∣ m-(a-g))
    {i j k v : ℤ}
    (hi : 2*g ∣ i-m) (hi' : |i-m| ≤ 8192) (h₁ : R (2*a-m) (2*a-i))
    (hj : 2*g ∣ j-m) (hj' : |j-m| ≤ 8192) (h₂ : R (2*j-a) (2*m-a))
    (hk : 2*g ∣ k-m) (hk' : |k-m| ≤ 8192) (h₃ : R (2*m-b) (2*k-b))
    (hv : 2*g ∣ v-m) (hv' : |v-m| ≤ 8192) (h₄ : R (2*b-v) (2*b-m)) : R b a := by
  have ea : Across g a m := by
    obtain ⟨n,hn⟩ := hd
    exact ⟨n-1,by rw [mul_sub,mul_one,← hn]; ring⟩
  have eb : Across q m b := (e.symm.add (advance he hd)).symm
  have ek := dvd_trans (lower he) hk
  have ev := dvd_trans (lower he) hv
  obtain ⟨_,_⟩ := abs_le.mp hi'
  obtain ⟨_,_⟩ := abs_le.mp hj'
  obtain ⟨_,_⟩ := abs_le.mp hk'
  obtain ⟨_,_⟩ := abs_le.mp hv'
  have ha := w.backstep (a := a) (b := m) hg
    (by unfold Inside; omega) (by unfold Inside; omega) (by omega) ea
    (hs.move hd) (flip hi a) (abs_le.mpr ⟨by omega,by omega⟩) h₁
    (twice hj a) (abs_le.mpr ⟨by omega,by omega⟩) h₂
  have hb := w.backstep (a := m) (b := b) hq
    (by unfold Inside; omega) (by unfold Inside; omega) (by omega) eb
    hf (twice ek b) (abs_le.mpr ⟨by omega,by omega⟩) h₃
    (flip ev b) (abs_le.mpr ⟨by omega,by omega⟩) h₄
  exact w.trans hb ha

private theorem position (a b : ℤ) (hg : 0 < g) (hg' : g ≤ 1024) :
    ∃ r : ℤ, a+b-1 ≤ 2*r ∧ 2*r ≤ a+b+4096 ∧ 2*g ∣ r-(a-g) := by
  let c := (a+b)/2
  let r := c+(a-g-c)%(2*g)
  have hp : 0 < 2*g := by omega
  have := Int.emod_nonneg (a-g-c) hp.ne'
  have := Int.emod_lt_of_pos (a-g-c) hp
  refine ⟨r,by unfold r c at *; omega,by unfold r c at *; omega,?_⟩
  have := Int.emod_add_mul_ediv (a-g-c) (2*g)
  exact ⟨-((a-g-c)/(2*g)),by rw [mul_neg]; unfold r; omega⟩

/-- Long reverse comparison, under proportional room for its two
outside half-steps and a bounded earlier neighbour at the left. -/
theorem Deck.returning (w : Deck R L H) (hq : 0 < q)
    (hl : 2*(L+buffer)+100000 ≤ 3*a-b) (hu : 3*b-a+100000 ≤ 2*(H-buffer))
    (hab : 100000 ≤ b-a) (e : Across q a b) (hf : Hot R L H b q)
    (hz : 2*q ∣ z-a) (hb : |z-a| ≤ 1024) (hr : R z a) : R b a := by
  obtain ⟨g,hg,hg',he,hs⟩ := w.slow (by omega : L+buffer+1024 ≤ a) (by omega) hb hz hr
  obtain ⟨r,h₀,h₁,h₂⟩ := position a b hg hg'
  let M := fun i : ℤ => r+2*g*i
  have hm : Function.Injective M := fun _ _ h =>
    mul_left_cancel₀ (by omega : 2*g ≠ 0) (add_left_cancel h)
  obtain ⟨f,hf₀,hf₁,⟨i,hi,hi',ha⟩,⟨j,hj,hj',hc⟩,⟨k,hk,hk',hd⟩,⟨v,hv,hv',hv''⟩⟩ :=
    w.toLine.rev.four w.toLine w.toLine.rev w.toLine
      (show Function.Injective (fun i => 2*a-M i) from fun i j h => hm (by dsimp at h; omega))
      (show Function.Injective (fun i => 2*M i-a) from fun i j h => hm (by dsimp at h; omega))
      (show Function.Injective (fun i => 2*M i-b) from fun i j h => hm (by dsimp at h; omega))
      (show Function.Injective (fun i => 2*b-M i) from fun i j h => hm (by dsimp at h; omega))
  have box (u : ℤ) (h : 0 ≤ u) (h' : u ≤ 4) : r ≤ M u ∧ M u ≤ r+8192 := by
    have := mul_nonneg (by omega : 0 ≤ 2*g) h
    have := mul_le_mul_of_nonneg_left h' (by omega : 0 ≤ 2*g)
    unfold M; omega
  have diff (u : ℤ) : 2*g ∣ M u-M f := ⟨u-f,by unfold M; ring⟩
  have b₀ := box f hf₀ hf₁
  have b₁ := box i hi hi'
  have b₂ := box j hj hj'
  have b₃ := box k hk hk'
  have b₄ := box v hv hv'
  have hf' : 2*g ∣ M f-(a-g) := by
    obtain ⟨n,hn⟩ := h₂
    exact ⟨n+f,by rw [mul_add,← hn]; unfold M; ring⟩
  exact elbow w hq hl hu hab e hf hg he hs (by omega) (by omega) hf'
    (diff i) (abs_le.mpr ⟨by omega,by omega⟩) ha
    (diff j) (abs_le.mpr ⟨by omega,by omega⟩) hc
    (diff k) (abs_le.mpr ⟨by omega,by omega⟩) hd
    (diff v) (abs_le.mpr ⟨by omega,by omega⟩) hv''

end Erdos195.Direction
