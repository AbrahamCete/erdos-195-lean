import Erdos195.DeckDoor

/-! # A two-sided chronological pin in any short residue strip -/

namespace Erdos195.Direction

structure Pin (R : RelationZ) (a m : ℤ) : Prop where
  incoming : ∃ z, m ∣ z-a ∧ |z-a| ≤ 1024 ∧ R z a
  outgoing : ∃ z, m ∣ z-a ∧ |z-a| ≤ 1024 ∧ R a z

/-- Among five successive representatives of any prescribed residue,
one avoids both extremes of the order. -/
theorem pin {R : RelationZ} (w : Line R) (x j : ℤ) {m : ℤ}
    (hm : 0 < m) (hm' : m ≤ 256) :
    ∃ a : ℤ, x ≤ a ∧ a ≤ x+1280 ∧ m ∣ a-j ∧ Pin R a m := by
  let f := fun i : ℤ => x+(j-x)%m+m*i
  have hf : Function.Injective f :=
    fun _ _ h => mul_left_cancel₀ hm.ne' (add_left_cancel h)
  obtain ⟨i,hi,hu,⟨k,hk,hk',hp⟩,⟨b,hb,hb',hs⟩⟩ := w.two w.rev hf hf
  have box (u : ℤ) (hl : 0 ≤ u) (hh : u ≤ 4) :
      x+(j-x)%m ≤ f u ∧ f u ≤ x+(j-x)%m+1024 := by
    have := mul_nonneg hm.le hl
    have := mul_le_mul_of_nonneg_left hh hm.le
    unfold f; omega
  have := Int.emod_nonneg (j-x) hm.ne'
  have := Int.emod_lt_of_pos (j-x) hm
  have := box i hi hu
  have := box k hk hk'
  have := box b hb hb'
  have eq (z : ℤ) : m ∣ f z-f i := ⟨z-i,by unfold f; ring⟩
  refine ⟨f i,by omega,by omega,?_,⟨⟨f k,eq k,abs_le.mpr ⟨by omega,by omega⟩,hp⟩,
    ⟨f b,eq b,abs_le.mpr ⟨by omega,by omega⟩,hs⟩⟩⟩
  have := Int.emod_add_mul_ediv (j-x) m
  exact ⟨i-(j-x)/m,by rw [mul_sub]; unfold f; omega⟩

namespace Deck

variable {R : RelationZ} {L H q g x y a b : ℤ}

private theorem factor (h : 2*q ∣ g) : 2*q ∣ 2*g := by
  obtain ⟨i,hi⟩ := h
  exact ⟨2*i,by rw [hi]; ring⟩

theorem relay (w : Deck R L H) (hg : 0 < g) (hu : g ≤ 64) (y u v : ℤ) :
    ∃ a b : ℤ, u ≤ a ∧ a ≤ u+1280 ∧ v ≤ b ∧ b ≤ v+1280 ∧
      2*g ∣ a-(y-g) ∧ Across (2*g) a b ∧ Hot R L H a (2*g) ∧
      Pin R a (2*(2*g)) ∧ Pin R b (2*(2*g)) := by
  have ex : ∃ c : ℤ, 2*g ∣ c-(y-g) ∧ Hot R L H c (2*g) := by
    rcases w.pick (y-g) (show 0 < 2*g by omega) (by omega) with h|h
    · exact ⟨_,by simp,h⟩
    exact ⟨_,by simp,h⟩
  obtain ⟨c,hc,he⟩ := ex
  obtain ⟨a,ha,ha',hd,hs⟩ := pin w.toLine u c (show 0 < 2*(2*g) by omega) (by omega)
  obtain ⟨b,hb,hb',hf,ht⟩ := pin w.toLine v (c+2*g) (show 0 < 2*(2*g) by omega) (by omega)
  refine ⟨a,b,ha,ha',hb,hb',?_,?_,he.move hd,hs,ht⟩
  · obtain ⟨i,hi⟩ := hc
    obtain ⟨j,hj⟩ := hd
    exact ⟨i+2*j,by rw [mul_add,show 2*g*(2*j) = 2*(2*g)*j by ring,← hi,← hj]; ring⟩
  · obtain ⟨i,hi⟩ := hd
    obtain ⟨j,hj⟩ := hf
    exact ⟨j-i,by rw [mul_sub,← hj,← hi]; ring⟩

theorem wires (h : 2*q ∣ g) (e : Across q x y) (ha : 2*g ∣ a-(y-g))
    (hb : Across (2*g) a b) :
    Across q x a ∧ Across g b y := by
  have hd : 2*g ∣ b-(y-g) := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨i+2*j+1,by
      rw [mul_add,mul_add,mul_one,show 2*g*(2*j) = 2*(2*g)*j by ring,← hi,← hj]
      ring⟩
  refine ⟨e.add ?_,?_⟩
  · obtain ⟨i,hi⟩ := dvd_trans (factor h) ha
    obtain ⟨j,hj⟩ := h
    exact ⟨i-j,by rw [mul_sub,← hi,← hj]; ring⟩
  · obtain ⟨i,hi⟩ := hd
    exact ⟨-i,by rw [mul_neg,← hi]; ring⟩

end Deck
end Erdos195.Direction
