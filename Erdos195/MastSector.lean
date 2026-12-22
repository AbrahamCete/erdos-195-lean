import Erdos195.MastSlope

/-! # A closed cone within either angular window -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {j K A B C a b d : ℕ} {u : Bool}

theorem Arc.reduce (h : Arc j u K (a*d) (b*d)) : Arc j u K a b := by
  obtain ⟨p,h⟩ := h
  refine ⟨Nat.pos_of_mul_pos_right p,?_⟩
  split at h <;> rename_i v <;> simp only [v,↓reduceIte] <;>
    simp only [←mul_assoc (j+1) a d,←mul_assoc j b d,←Nat.sub_mul,←mul_assoc K _ d] at h <;>
    exact ⟨lt_of_mul_lt_mul_right' h.1,lt_of_mul_lt_mul_right' h.2⟩

theorem Arc.between (l : Arc j u K a B) (h : Arc j u K a C)
    (lo : B ≤ b) (hi : b ≤ C) : Arc j u K a b := by
  obtain ⟨p,l⟩ := l
  obtain ⟨_,h⟩ := h
  refine ⟨p,?_⟩
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte] at l h ⊢
  · exact ⟨lt_of_le_of_lt (by gcongr) h.1,lt_of_le_of_lt (by gcongr) l.2⟩
  exact ⟨lt_of_lt_of_le l.1 (by gcongr),lt_of_le_of_lt (by gcongr) h.2⟩

theorem Sector.of_endpoints (ha : 0 < A) (hb : A < B) (hc : B+1 < C)
    (l : Arc j u K A B) (h : Arc j u K A C) : Sector j u K A B C := by
  refine ⟨ha,hb,hc,?_⟩
  intro a b p lo hi
  have v := (l.zoom p).between (h.zoom p) lo hi
  rw [mul_comm A a,mul_comm A b] at v
  exact v.reduce

theorem sector (j K : ℕ) (u : Bool) (hj : 0 < j) :
    ∃ A B C, Sector j u K A B C := by
  let M := 4*K+8
  let A := j*M
  have hm : 3*K<M := by unfold M;omega
  have hz : 0 < M := by omega
  have p := Nat.mul_pos hj hz
  have up : K*(3*j)<A := by rw [←mul_assoc,mul_comm,mul_comm K];exact Nat.mul_lt_mul_of_pos_left hm hj
  have adj : K*j<A := lt_of_le_of_lt (Nat.mul_le_mul_left K (by omega)) up
  have e : (j+1)*A = j*(A+M) := by unfold A;ring
  have w : 0 < A := p
  cases u
  · refine ⟨A,A+M-3,A+M-1,Sector.of_endpoints w (by unfold M;omega) (by omega) ?_ ?_⟩
    · simp only [Arc,Bool.false_eq_true,↓reduceIte,e,Nat.mul_sub j]
      have h := Nat.mul_le_mul_left j (show 3≤A+M by omega)
      have := Nat.mul_pos hj (by decide : 0<3)
      rw [mul_comm 3 j] at up
      exact ⟨w,by omega,by rwa [Nat.sub_sub_self h]⟩
    simp only [Arc,Bool.false_eq_true,↓reduceIte,e,Nat.mul_sub j,mul_one]
    have h := Nat.le_mul_of_pos_right j (show 0<A+M by omega)
    exact ⟨w,by omega,by rwa [Nat.sub_sub_self h]⟩
  refine ⟨A,A+M+1,A+M+3,Sector.of_endpoints w (by omega) (by omega) ?_ ?_⟩
  · simp only [Arc,↓reduceIte,e,mul_add,mul_one,Nat.add_sub_cancel_left]
    exact ⟨w,by omega,adj⟩
  simp only [Arc,↓reduceIte,e,mul_add,Nat.add_sub_cancel_left]
  rw [mul_comm 3 j] at up
  exact ⟨w,by omega,up⟩

end Erdos195.Mast
