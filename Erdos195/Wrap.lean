import Erdos195.LocalSandwich

/-!
# Gluing directional orders

The first child must respect a specified spatial cut, but otherwise
the two children may be ordered independently. The whole second child
is placed inside that cut.
-/

namespace Erdos195.Direction
open Directional

def Wrap (j : ℤ) (A : ℤ → Prop) (P Q : RelationZ) (x y : ℤ) : Prop :=
  if x%2 = j then
    if y%2 = j then P (x/2) (y/2) else A x
  else
    if y%2 = j then ¬A y else Q (x/2) (y/2)

def Cuts (P : RelationZ) (A : ℤ → Prop) := ∀ x y, A x → ¬A y → P x y

structure Seam (j : ℤ) (A : ℤ → Prop) (P Q : RelationZ) : Prop where
  low : 0 ≤ j
  high : j < 2
  down : ∀ x y, x ≤ y → A y → A x
  first : Directional P
  second : Directional Q
  cut : Cuts P (fun z => A (2*z+j))

namespace Seam

variable {j : ℤ} {A : ℤ → Prop} {P Q : RelationZ}

theorem line (s : Seam j A P Q) : Line (Wrap j A P Q) := by
  have ha (x y : ℤ) (hx : x%2 = j) (hy : y%2 = j) (ax : A x) (ay : ¬A y) :
      P (x/2) (y/2) := by
    apply s.cut
    · rwa [show 2*(x/2)+j = x by omega]
    · change ¬ A (2*(y/2)+j)
      rwa [show 2*(y/2)+j = y by omega]
  constructor
  · intro x y he hf
    by_cases hx : x%2 = j <;> by_cases hy : y%2 = j <;>
      simp only [Wrap,hx,hy,↓reduceIte] at he hf
    · exact s.first.asymm he hf
    · exact hf he
    · exact he hf
    · exact s.second.asymm he hf
  · intro x y z he hf
    by_cases hx : x%2 = j <;> by_cases hy : y%2 = j <;> by_cases hz : z%2 = j <;>
      simp only [Wrap,hx,hy,hz,↓reduceIte] at he hf ⊢
    · exact s.first.trans he hf
    · by_contra hn
      exact s.first.asymm he (ha _ _ hy hx hf hn)
    · exact ha _ _ hx hz he hf
    · exact he
    · exact fun hz' => s.first.asymm hf (ha _ _ hz hy hz' he)
    · exact (he hf).elim
    · exact hf
    · exact s.second.trans he hf
  · intro x y hne
    have low := s.low
    have high := s.high
    by_cases hx : x%2 = j <;> by_cases hy : y%2 = j <;>
      simp only [Wrap,hx,hy,↓reduceIte]
    · exact s.first.total (by omega)
    · exact Classical.em _
    · exact (Classical.em _).symm
    · exact s.second.total (by omega)

private theorem odd (s : Seam j A P Q) (x d : ℤ) (hd : d%2 = 1)
    (hj : Jump (Wrap j A P Q) x d) :
    0 < d ∧ ¬ Wrap j A P Q (x+2*d) (x+3*d) := by
  have hs : Sandwich (Wrap j A P Q) :=
    ⟨j,A,s.low,s.high,s.down,fun _ _ hx hy => by simp [Wrap,hx,hy]⟩
  obtain ⟨i,B,_,_,hb,ht⟩ := hs.jumps s.line
  obtain ⟨hi,h₁,h₂⟩ := (ht x d hd).mp hj
  refine ⟨by by_contra hn; exact h₂ (hb _ _ (by omega) h₁),?_⟩
  intro he
  have hj' : Jump (Wrap j A P Q) (x+d) d := by
    unfold Jump
    rw [show x+d+d = x+2*d by omega,show x+d+2*d = x+3*d by omega]
    exact ⟨hj.2,he⟩
  have := ((ht _ _ hd).mp hj').1
  omega

private theorem next {R : RelationZ} (h : Directional R) (x d : ℤ)
    (hd : d ≠ 0) (hj : Jump R x d) :
    0 < d ∧ ¬ R (x+2*d) (x+3*d) := by
  rcases lt_or_gt_of_ne hd with hd'|hd'
  · exfalso
    have hh := h.falling (x+2*d) (-d) (by omega)
    rw [show x+2*d+2*(-d) = x by omega,show x+2*d+ -d = x+d by omega] at hh
    exact hh hj.1 hj.2
  · exact ⟨hd',h.rising x d hd' hj.1 hj.2⟩

private theorem trail (s : Seam j A P Q) (x d : ℤ) (hd : d ≠ 0)
    (hj : Jump (Wrap j A P Q) x d) :
    0 < d ∧ ¬ Wrap j A P Q (x+2*d) (x+3*d) := by
  by_cases ho : d%2 = 1
  · exact s.odd x d ho hj
  have he : d/2 ≠ 0 := by omega
  have h₁ : (x+d)%2 = x%2 := by omega
  have h₂ : (x+2*d)%2 = x%2 := by omega
  have h₃ : (x+3*d)%2 = x%2 := by omega
  have i₁ : (x+d)/2 = x/2+d/2 := by omega
  have i₂ : (x+2*d)/2 = x/2+2*(d/2) := by omega
  have i₃ : (x+3*d)/2 = x/2+3*(d/2) := by omega
  by_cases hx : x%2 = j <;>
    simp only [Jump,Wrap,h₁,h₂,h₃,i₁,i₂,i₃,hx,↓reduceIte] at hj ⊢
  · obtain ⟨hp,hn⟩ := next s.first (x/2) (d/2) he hj
    exact ⟨by omega,hn⟩
  · obtain ⟨hp,hn⟩ := next s.second (x/2) (d/2) he hj
    exact ⟨by omega,hn⟩

theorem directional (s : Seam j A P Q) : Directional (Wrap j A P Q) := by
  refine ⟨s.line,?_,fun x d hd h₁ h₂ => (s.trail x d hd.ne' ⟨h₁,h₂⟩).2⟩
  intro x d hd h₁ h₂
  have ht := s.trail (x+2*d) (-d) (by omega)
  simp only [Jump,show x+2*d+ -d = x+d by omega,show x+2*d+2*(-d) = x by omega] at ht
  have := (ht ⟨h₁,h₂⟩).1
  omega

end Seam
end Erdos195.Direction
