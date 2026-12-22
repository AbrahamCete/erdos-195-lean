import Erdos195.CrestScore

/-! # A paid residue when both halves lose -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {p : Ranking} {T a n d c m r x y i j : ℕ}

private theorem locate (hd : 0 < d) (h : x%d = (a+r)%d) (hr : r < d)
    (lo : a ≤ x) (hi : x < a+d*m) :
    ∃ i : ℕ, i < m ∧ x=a+r+i*d := by
  have he : a+r ≤ x := by
    by_contra! e
    have := distinct hd h (by omega) (by omega)
    omega
  obtain ⟨i,hi'⟩ := (Nat.modEq_iff_dvd' he).mp h.symm
  rw [mul_comm] at hi'
  refine ⟨i,?_,by omega⟩
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  rw [mul_comm d i]
  omega

private theorem differ (hd : 0 < d)
    (hx : x=a+r+i*d) (hy : y=a+r+j*d)
    (u : x%(d*2)=c%(d*2)) (v : y%(d*2)=(c+d)%(d*2)) :
    (i:ℤ)%2 ≠ (j:ℤ)%2 := by
  intro e
  have h : i ≡ j [MOD 2] := by unfold Nat.ModEq;omega
  have he : x ≡ y [MOD d*2] := by
    rw [hx,hy,mul_comm i,mul_comm j];exact (h.mul_left' d).add_left _
  have g : c ≡ c+d [MOD d*2] := (u.symm.trans he).trans v
  have := distinct (by omega : 0 < d*2) g (by omega) (by omega)
  omega

private theorem lane (_hd : 0 < d) (h : x%(d*2)=c%(d*2) ∨ x%(d*2)=(c+d)%(d*2)) :
    x%d=c%d := by
  rcases h with t|t
  · exact Nat.ModEq.of_dvd (dvd_mul_right d 2) t
  have := show x%d=(c+d)%d from Nat.ModEq.of_dvd (dvd_mul_right d 2) t
  rwa [Nat.add_mod_right] at this

theorem link (hd : 0 < d) (hw : 2*n ≤ d*m)
    (w : Patch (sub p (↑(a+r:ℕ)) d) T 0 m)
    (hr : r < d) (he : c%d=(a+r)%d)
    (f : Falls p T a n (d*2) c) (g : Falls p T a n (d*2) (c+d)) : False := by
  obtain ⟨⟨x,hx₀,hx₁,ox,ex⟩,y,hy₀,hy₁,oy,ey⟩ := f.pair (by omega)
  obtain ⟨⟨u,hu₀,hu₁,ou,eu⟩,v,hv₀,hv₁,ov,ev⟩ := g.pair (by omega)
  obtain ⟨i,hi,xi⟩ := locate (m := m) hd ((lane hd (.inl ox)).trans he) hr hx₀ (by omega)
  obtain ⟨j,hj,yj⟩ := locate (m := m) hd ((lane hd (.inl oy)).trans he) hr (by omega) (by omega)
  obtain ⟨k,hk,uk⟩ := locate (m := m) hd ((lane hd (.inr ou)).trans he) hr hu₀ (by omega)
  obtain ⟨z,hz,vz⟩ := locate (m := m) hd ((lane hd (.inr ov)).trans he) hr (by omega) (by omega)
  have ik := differ hd xi uk ox ou
  have iz := differ hd xi vz ox ov
  have jk := differ hd yj uk oy ou
  let q := sub p (↑(a+r:ℕ)) d
  have eq (b h : ℕ) (e : b=a+r+h*d) : q h=p b := by
    unfold q sub;rw [e];push_cast;rfl
  rw [←eq _ _ xi] at ex
  rw [←eq _ _ yj] at ey
  rw [←eq _ _ uk] at eu
  rw [←eq _ _ vz] at ev
  have co : Cove.Core (-↑(guard 0*m:ℕ)) (↑((guard 0+2)*m:ℕ)-1) 0 m := by
    rw [show guard 0=151200 by decide]
    push_cast
    constructor <;> omega
  have h (b : ℕ) (hb : b < m) : Inside 0 m (b:ℤ) := by unfold Inside;omega
  exact ik (Cove.lock w (co.padded (h i hi) (h z hz)) (co.padded (h k hk) (h j hj))
    iz jk.symm ex ev eu ey)

end Erdos195.Crest
