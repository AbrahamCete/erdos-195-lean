import Erdos195.SpanEight
import Erdos195.SpanLoad

/-! # Sampling the eight-pair frame with integer row spacing -/

namespace Erdos195.Span.Race

variable {p : Clock} {m n t L V S i a J : ℤ}

private theorem marks (h : Race p m n t L V S)
    (hj : J*V ≤ S*L) (hj' : S*L < (J+1)*V) (ha : -900 ≤ a) (ha' : a ≤ 900)
    (hi : 2048*J+a*J-24 ≤ i) (hi' : i ≤ 2048*J+a*J+24) :
    (2048+a)*(S*L)-3000*V ≤ i*V ∧ i*V ≤ (2048+a)*(S*L)+24*V := by
  have hb : 0 ≤ 2048+a := by omega
  have h₁ := mul_le_mul_of_nonneg_right hi h.pos.le
  have h₂ := mul_le_mul_of_nonneg_right hi' h.pos.le
  have h₃ := mul_le_mul_of_nonneg_left hj hb
  have h₄ := mul_le_mul_of_nonneg_left hj'.le hb
  have h₅ := mul_le_mul_of_nonneg_right (show 2048+a ≤ 2948 by omega) h.pos.le
  rw [add_mul J,one_mul,mul_add] at h₄
  rw [sub_mul,← add_mul,mul_assoc] at h₁
  rw [add_mul _ 24,← add_mul 2048 a J,mul_assoc] at h₂
  have := h.pos
  omega

theorem sample (h : Race p m n t L V S)
    (hj : J*V ≤ S*L) (hj' : S*L < (J+1)*V) (ha : -900 ≤ a) (ha' : a ≤ 900)
    (hi : 2048*J+a*J-24 ≤ i) (hi' : i ≤ 2048*J+a*J+24) :
    0 ≤ i ∧ i ≤ n ∧ 4*((2048+a)*S-wt (early p m i t)) < S ∧
      4*(wt (early p m i t)-(2048+a)*S) < S := by
  obtain ⟨hl,hu⟩ := h.marks hj hj' ha ha' hi hi'
  have hp := mul_pos h.pos h.len
  have hq := mul_le_mul_of_nonneg_right h.scale h.len.le
  rw [mul_assoc] at hq
  have hh := le_mul_of_one_le_right h.pos.le (show 1 ≤ L by have := h.len;omega)
  have he := mul_pos h.large h.len
  have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ 2048+a by omega) he.le
  have h₂ := mul_le_mul_of_nonneg_right (show 2048+a ≤ 4095 by omega) he.le
  rw [one_mul] at h₁
  have hn := (h.run h.board.len le_rfl).2
  rw [h.last,h.width,mul_assoc] at hn
  have hl' : 0 ≤ i := le_of_mul_le_mul_right (by rw [zero_mul];omega) h.pos
  have hu' : i ≤ n := le_of_mul_le_mul_right (by omega) h.pos
  have := h.run hl' hu'
  refine ⟨hl',hu',lt_of_mul_lt_mul_right ?_ h.len.le,lt_of_mul_lt_mul_right ?_ h.len.le⟩ <;>
    rw [mul_assoc 4,sub_mul,mul_assoc (2048+a)] <;> omega

/-- No strip can transport a whole cut with this little slack. -/
theorem impossible (h : Race p m n t L V S) : False := by
  let J := S*L/V
  have hj : J*V ≤ S*L := Int.ediv_mul_le _ h.pos.ne'
  have hj' : S*L < (J+1)*V := (Int.ediv_lt_iff_lt_mul h.pos).mp (by unfold J;omega)
  have he : 64 ≤ J := by
    apply (Int.le_ediv_iff_mul_le h.pos).mpr
    have := mul_le_mul_of_nonneg_left h.rate h.large.le
    have := mul_le_mul_of_nonneg_right (show 64 ≤ S by have := h.scale;have := h.pos;omega) h.pos.le
    omega
  exact Rapid.impossible ⟨p,m,n,t,S,2048*J,J,fun _ => True,h.board.arch,
    h.board.charts h.width h.large h.first h.last 16,h.width,h.large,he,h.first,h.last,
    fun _ _ hi hij hj _ _ => h.loss hi hij hj,fun _ _ _ hi hij hj _ _ => h.flow hi hij hj _,
    fun _ _ _ _ _ _ => trivial,
    fun _ _ => h.sample hj hj'⟩

end Erdos195.Span.Race
