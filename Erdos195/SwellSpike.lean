import Erdos195.SwellOrder

/-! # Charging an irregular neighbourhood to a sparse rising triple -/

namespace Erdos195.Swell
open Erdos195.Span Chord Tide Flare

structure Spike (p : Ranking) (m c h j r : ℤ) : Prop where
  site : ∃ x : ℤ, (c+h)*m-66000*m ≤ x ∧ x ≤ (c+h)*m+66000*m ∧
    x%2^j.toNat = r ∧ Asc p x (2^j.toNat)
  exp : j ∈ row 43
  residue : r ∈ row (4*Q)

namespace Purse
variable {p : Ranking} {m i j c h k x y d r : ℤ} (w : Purse p m)
include w

theorem spike (hl : c+h-24 ≤ i) (hu : i ≤ c+h+24)
    (hn : ¬ Regular (stamp p) m i) (hi : 0 ≤ i) : ∃ j r, Spike p m c h j r := by
  have hh' : ¬Tranquil p m (i*m) := fun g => hn (w.regular hi g)
  unfold Tranquil Flat at hh'
  push Not at hh'
  obtain ⟨x,q,hx,hq,⟨j,rfl⟩,hb,hg⟩ := hh'
  have hj : j ≤ 42 := by
    by_contra! h
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show 43 ≤ j by omega)
    norm_num [Q] at hb this;omega
  have hm := w.pos
  have hm' := mul_nonneg hi hm.le
  have fw := w.long (a := x) (by have := hx.1;omega) (q := 2^j) ⟨j,rfl⟩ hb
  let q : ℤ := 2^j
  have hg' : Fast p q x ∨ Fast p q (x+q) := by
    simpa [Rise, Fast,lane,q,mul_two,add_assoc] using (fw.either (x := 0) (by decide))
  have hg'' : Fast p q x ∧ Fast p q (x+q) := by
    exact hg.resolve_right (fun hs => hg'.elim hs.1 hs.2)
  have h₁ := mul_le_mul_of_nonneg_right hl hm.le
  have h₂ := mul_le_mul_of_nonneg_right hu hm.le
  rw [sub_mul] at h₁
  rw [add_mul] at h₂
  refine ⟨j,x%q,⟨x,by have := hx.1;omega,by have := hx.2;omega,?_,?_⟩,?_,?_⟩
  · rw [Int.toNat_natCast]
  · rw [Int.toNat_natCast, Asc, two_mul, ←add_assoc]
    exact hg''
  · exact mem_row.mpr ⟨by omega,by omega⟩
  · exact mem_row.mpr ⟨Int.emod_nonneg _ hq.ne', (Int.emod_lt_of_pos _ hq).trans_le hb⟩

theorem apart (hx : -2^24*m ≤ x) (hxy : x < y) (hu : y-x ≤ (rad+132000)*m)
    (hd : Dy d) (hb : d ≤ 4*Q) (he : x%d = y%d) (hg : Asc p x d) (hg' : Asc p y d) :
    False := by
  have ha := w.long hx hd hb
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp (show x ≡ y [ZMOD d] from he)
  have hl : 0 < z := pos_of_mul_pos_right (by rw [←hz];omega) hd.pos.le
  have hs (i : ℤ) (e : x+d*i = y) : Asc (lane p x d) i 1 := by
    unfold Asc lane
    rw [mul_add,mul_one,←add_assoc,e,mul_add,←add_assoc,e,mul_comm d]
    exact hg'
  have hh := ha.spacing (x := 0) (by decide)
    (fun a _ b _ => Rill.laneFree w.free _ _ a b) hl
    (by simpa [Asc,lane,mul_comm d] using hg) (hs z (by omega))
  have hp := le_mul_of_one_le_left hl.le (show 1 ≤ d from hd.pos)
  have := w.pos
  rw [add_mul] at hu
  norm_num [rad,start] at hu hh;omega

theorem spaced (hc : 0 ≤ c) (hh : 0 ≤ h) (hk : k ≤ rad) (hl : h+2^20 ≤ k)
    (s : Spike p m c h j r) (u : Spike p m c k j r) : False := by
  obtain ⟨x,hx,hx',he,hg⟩ := s.site
  obtain ⟨y,hy,hy',he',hg'⟩ := u.site
  have hb : (2:ℤ)^j.toNat ≤ 4*Q :=
    (pow_le_pow_right₀ (by decide) (show j.toNat ≤ 42 by have := mem_row.mp s.exp;omega)).trans
      (by decide)
  have hp := mul_nonneg (show 0 ≤ c+h by omega) w.pos.le
  have h₁ := mul_le_mul_of_nonneg_right (show c+h+1048576 ≤ c+k by omega) w.pos.le
  have h₂ := mul_le_mul_of_nonneg_right (show c+k ≤ c+h+rad by omega) w.pos.le
  rw [add_mul] at h₁
  rw [add_mul (c+h)] at h₂
  have := w.pos
  refine w.apart (by omega) (by omega) ?_ ⟨j.toNat,rfl⟩ hb (he.trans he'.symm) hg hg'
  rw [add_mul];omega

end Purse

end Erdos195.Swell
