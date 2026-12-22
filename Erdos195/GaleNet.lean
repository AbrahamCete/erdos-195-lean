import Erdos195.GaleToll

/-! # A size obstruction for any transversal of all triples crossing one cut -/

namespace Erdos195.Gale
open Erdos195.Squall Finset

/-- A drop certified at a specified threshold, not an optimized cut. -/
def Dip (p : Ranking) (T X B : ℕ) :=
  mass p blank T (2*X) + 256/B < mass p blank T X

/-- A row of width `R` and an arbitrary positive mesh `D`. -/
structure Mesh (X k B D R : ℕ) : Prop where
  pos : 0 < D
  width : ∃ j ≤ k, R = D*2^j
  lower : B*X*D ≤ R*R
  upper : 4*B*R ≤ X
  room : 2*((guard k+2)*R) ≤ X

variable {p : Ranking} {X T k j a R D P i n C B s : ℕ} {E : Finset ℕ}

theorem Mesh.length (q : Mesh X k B D R) : 0 < R := by
  obtain ⟨j,_,rfl⟩ := q.width
  have := q.pos
  positivity

theorem Mesh.adjust (q : Mesh X k B D R) (hb : 0 < B) :
    ∃ P, 0 < P ∧ 3*X ≤ 4*(R*P) ∧ R*P ≤ X ∧ B*(X-R*P) ≤ X ∧ B*P*D ≤ R := by
  have hr := q.length
  have hi := q.upper
  let P := X/R
  have he : R*P ≤ X := Nat.mul_div_le ..
  have hh : X < R*P + R := by
    have := Nat.mod_lt X hr
    have : X%R + R*P = X := Nat.mod_add_div ..
    omega
  have hp : 0 < P := Nat.div_pos (by nlinarith) hr
  refine ⟨P,hp,by nlinarith,he,?_,?_⟩
  · have := Nat.mul_le_mul_left B (show X-R*P ≤ R by omega)
    linarith
  apply Nat.le_of_mul_le_mul_left _ hr
  calc R*(B*P*D) = B*(R*P)*D := by ring
       _ ≤ B*X*D := by gcongr
       _ ≤ R*R := q.lower

theorem Dip.pulse (h : Dip p T X B) : Pulse p X B := ⟨T,h⟩

theorem Dip.transversal (h : Dip p T X B) (hp : Function.Injective p)
    (h4 : Span.Protected p X) (hb : 0 < B) (q : Mesh X k B D R)
    (v : Net p X T D ((guard k+1)*R) E) :
    120*R < B*k*(2*guard k+2)*#E := by
  obtain ⟨j,hj,he⟩ := q.width
  obtain ⟨P,hP,h₀,h₁,h₂,h₃⟩ := q.adjust hb
  have hy := Nat.mul_pos q.length hP
  have hh := (tested p T hy (show 0 < 2*B by omega)).mp (trimmed h hy h₁ hb h₂)
  have ht := v.toll hp h4 h₀ h₁ q.room hj q.pos he
  have hu : 128*R < B*(6*P*D+k*((2*guard k+2)*#E)) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 8*P)
    linarith only [Nat.mul_le_mul_right (2*B) ht,hh]
  linarith only [hu,h₃,q.length]

theorem Dip.avoid (h : Dip p T X B) (hp : Function.Injective p)
    (h4 : Span.Protected p X) (hb : 0 < B) (q : Mesh X k B D R)
    (he : B*k*(2*guard k+2)*#E ≤ 120*R) :
    ∃ a : Tile, Shot p X T D ((guard k+1)*R) a ∧ Disjoint (sites a) E := by
  by_contra no
  apply (not_lt_of_ge he)
  apply h.transversal hp h4 hb q
  intro x t h
  by_contra h₀
  exact no ⟨_,h,clear_iff.mpr h₀⟩

theorem Dip.packing (h : Dip p T X B) (hp : Function.Injective p)
    (h4 : Span.Protected p X) (hb : 0 < B) (q : Mesh X k B D R)
    (he : B*k*(2*guard k+2)*(E.card+3*s) ≤ 120*R) :
    ∃ S : Finset Tile, S.card=s+1 ∧ Pack S E (Shot p X T D ((guard k+1)*R)) :=
  pack (fun _ => h.avoid hp h4 hb q) he

end Erdos195.Gale
