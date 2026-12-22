import Erdos195.BoomCrash

/-! # Finite angular oscillation strictly below three -/

namespace Erdos195.Boom
open Erdos195.Keel Erdos195.Mast

variable {K M H A B C x y D : ℕ} {r : ℕ → ℕ → Prop}

theorem Near.zoom (h : Near K x y) (hd : 0 < D) : Near K (x*D) (y*D) := by
  obtain ⟨p,e,w⟩ := h
  refine ⟨Nat.mul_pos p hd,?_,?_⟩
  · rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right e hd
  rw [←mul_assoc,←Nat.sub_mul,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right w hd

theorem Near.mono (h : Near M x y) (e : K ≤ M) : Near K x y :=
  ⟨h.1,h.2.1,lt_of_le_of_lt (by gcongr) h.2.2⟩

theorem Safe.band (s : Safe K H r) (hc : C < 3*A)
    (hk : K*(3*A-B) < A) : Band A B C H r := by
  intro x y p l h b
  have lt := h.trans_lt (Nat.mul_lt_mul_of_pos_right hc p)
  rw [mul_comm 3 A,mul_assoc] at lt
  refine s ⟨p,lt_of_mul_lt_mul_left' lt,?_⟩ b
  apply lt_of_mul_lt_mul_left' (a := A)
  calc
    _ = K*(3*A*x-A*y) := by
      rw [mul_left_comm A K,Nat.mul_sub,←mul_assoc,mul_comm A 3]
    _ ≤ K*(3*A*x-B*x) := by gcongr
    _ = K*(3*A-B)*x := by rw [mul_assoc K,Nat.sub_mul]
    _ < _ := Nat.mul_lt_mul_of_pos_right hk p

/-- Neither temporal sign can be omitted from any one-sided open interval
immediately below ratio 3. Only forward four-avoidance is used here. -/
theorem window (K : ℕ) :
    ∃ H : ℕ, 0 < H ∧ ∀ {r : ℕ → ℕ → Prop}, Chart r →
      ∃ x y : ℕ, x < y ∧ Near K x y ∧ y ≤ H ∧ r y x := by
  let A := 4*K+4
  let B := 12*K+9
  let C := 12*K+11
  obtain ⟨n,f⟩ := reach (show 0<A by unfold A;omega)
    (show A<B by unfold A B;omega) (show B<C by unfold B C;omega)
  let M := K+1+B^n
  obtain ⟨H,hp,w⟩ := impossible M (by unfold M;omega)
  obtain ⟨D,hd,v⟩ := f.tail H
  refine ⟨H*D,Nat.mul_pos hp hd,?_⟩
  intro r hr
  by_contra! no
  have s : Safe (K+1) (H*D) r := by
    intro x y e b
    have q := e.2.2
    have p := e.1
    rw [add_mul,one_mul] at q
    have lt : x<y := by omega
    exact (hr.total lt.ne).resolve_right (no x y lt (e.mono (by omega)) b)
  have g : Band A B C (H*D) r :=
    s.band (by unfold C A;omega) (by
      rw [show 3*A-B=3 by unfold A B;omega]
      unfold A
      omega)
  apply w (r := fun i j => r (i*D) (j*D))
  refine ⟨by unfold M;omega,hr.zoom hd,?_,?_⟩
  · intro x y e u
    exact s ((e.mono (show K+1≤M by unfold M;omega)).zoom hd) (Nat.mul_le_mul_right _ u)
  intro x y p e u
  exact v (track hr) g p ((Nat.mul_le_mul_right x (show B^n≤M by unfold M;omega)).trans e) u

end Erdos195.Boom
