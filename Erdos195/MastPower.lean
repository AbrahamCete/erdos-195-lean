import Erdos195.MastSector

/-! # Clearing a whole cone at a common integer denominator -/

namespace Erdos195.Mast
open Erdos195.Keel

variable {j K H A B C a b n D : ℕ} {u : Bool} {r : ℕ → ℕ → Prop}

/-- No avoidance assumption is needed for clearance and the later order engine. -/
structure Track (r : ℕ → ℕ → Prop) : Prop where
  trans : ∀ {i j k}, r i j → r j k → r i k
  asymm : ∀ {i j}, r i j → r j i → False
  total : ∀ {i j}, i ≠ j → r i j ∨ r j i

theorem track (h : Chart r) : Track r := ⟨h.trans,h.asymm,h.total⟩

def Band (A B C H : ℕ) (r : ℕ → ℕ → Prop) :=
  ∀ {a b : ℕ}, 0 < a → B*a ≤ A*b → A*b ≤ C*a → b ≤ H → r a b

theorem Band.zoom (v : Band A B C H r) (ha : 0 < a) (hd : 0 < D)
    (lo : B*a ≤ A*b) (hi : A*b ≤ C*a) (cap : b*D ≤ H) : r (a*D) (b*D) := by
  apply v (Nat.mul_pos ha hd) _ _ cap
  · rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ lo
  rw [←mul_assoc,←mul_assoc];exact Nat.mul_le_mul_right _ hi

/-- Only comparisons in the stated initial window are spent. -/
theorem Band.chain (v : Band A B C H r) (h : Track r)
    (x : 0 < A) (y : A < B) (z : B < C)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < D)
    (div : clear A C n ∣ D) (size : b*D ≤ H)
    (lo : B^n*a ≤ A^n*b) (hi : A^n*b ≤ C^n*a) :
    r (a*D) (b*D) := by
  have hy : 0 < B := by omega
  have hz : 0 < C := by omega
  induction n,hn using Nat.le_induction generalizing a b D with
  | base =>
    rw [pow_one,pow_one] at lo hi
    exact v.zoom ha hd lo hi size
  | succ n _ ih =>
    rw [pow_succ,pow_succ] at lo hi
    rw [clear] at div
    obtain ⟨E,he⟩ := div
    have ep : 0 < E := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at he;omega)
    have cp := clear_pos x hz n
    by_cases q : A^n*A*b ≤ C^n*B*a
    · let t := C^n*clear A C n*E
      have tp : 0 < t := by unfold t;positivity
      have eq : D=A*t := by unfold t;rw [he];ring
      have e : B^n*(a*B) ≤ A^n*(b*A) := by linarith only [lo]
      have g : A^n*(b*A) ≤ C^n*(a*B) := by linarith only [q]
      have le : a*B ≤ b*A := by
        apply Nat.le_of_mul_le_mul_left _ (show 0 < A^n by positivity)
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : A ≤ B) _)).trans e
      have hd' : clear A C n ∣ t := dvd_mul_of_dvd_left (dvd_mul_left ..) _
      rw [eq,←mul_assoc] at size
      rw [eq,←mul_assoc a,←mul_assoc b]
      refine h.trans (v.zoom (a := a*A) (b := a*B) (by positivity) tp
        (by exact le_of_eq (by ring)) (by
          rw [show A*(a*B)=B*(a*A) by ring];gcongr)
        ((Nat.mul_le_mul_right _ le).trans size)) ?_
      exact ih (by positivity) (by positivity) tp hd' size e g
    let t := A*clear A C n*E
    have tp : 0 < t := by unfold t;positivity
    have eq : D=C^n*t := by unfold t;rw [he];ring
    have le : b*A^n ≤ b*C^n := by gcongr;omega
    have hd' : clear A C n ∣ t := dvd_mul_of_dvd_left (dvd_mul_left ..) _
    rw [eq,←mul_assoc] at size
    rw [eq,←mul_assoc a,←mul_assoc b]
    refine h.trans (v.zoom (a := a*C^n) (b := b*A^n) (by positivity) tp
      (by linarith only [q]) (by linarith only [hi])
      ((Nat.mul_le_mul_right _ le).trans size)) ?_
    refine ih (by positivity) (by positivity) tp hd' size ?_ ?_
    · rw [show B^n*(b*A^n)=A^n*(b*B^n) by ring];gcongr
    exact le_of_eq (by ring)

theorem Sector.chain (s : Sector j u K A B C) (h : Chart r) (v : Safe j u K H r)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hd : 0 < D)
    (div : clear A C n ∣ D) (size : b*D ≤ H)
    (lo : B^n*a ≤ A^n*b) (hi : A^n*b ≤ C^n*a) :
    r (a*D) (b*D) := by
  have e : Band A B C H r := fun p l h b => v _ _ (s.base p l h) b
  exact e.chain (track h) s.pos s.lo (lt_trans (Nat.lt_succ_self _) s.span) hn ha hb hd div size lo hi

end Erdos195.Mast
