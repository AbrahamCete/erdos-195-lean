import Erdos195.CornerFrame

/-!
# Finding two widely separated bands with the same unit phase
-/

namespace Erdos195.Corner

open Direction

/-- 10^32. No optimization of the absolute constant is intended. -/
def width : ℤ := 1000*Tunnel.pad

theorem wide : 100000000 ≤ width := by decide

/-- A rising parity on a short strip starting at the indicated point. -/
def Stripe (R : RelationZ) (a j : ℤ) := ∀ n : ℤ, a ≤ n → n ≤ a+200 →
  n%2 = j → R n (n+1)

variable {R : RelationZ} {L H m t r : ℤ}

theorem stripe (w : Window R L H)
    (hl : L ≤ m-4000000) (hu : m+4000000 ≤ H) :
    ∃ a j : ℤ, m ≤ a ∧ a ≤ m+256 ∧ 0 ≤ j ∧ j < 2 ∧ Stripe R a j := by
  let c := m+256
  have hw := w.affine c (by decide : (0:ℤ) < 1)
    (A := -3584000) (B := 3584000) (by unfold c; omega) (by unfold c; omega)
  obtain ⟨j,A,hj,hj',hn,h⟩ := local_sandwich hw
    (by decide : (0:ℤ) < 256) (by decide) (by decide)
  by_cases ha : A 0
  · refine ⟨m,(j+c)%2,le_rfl,by omega,by omega,by omega,?_⟩
    intro n h₁ h₂ h₃
    have hc : c = m+256 := rfl
    have he := (h (n-c) (n+1-c) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mpr (hn _ _ (by omega) ha)
    simpa using he
  · refine ⟨c,(1-j+c)%2,by unfold c; omega,le_rfl,by omega,by omega,?_⟩
    intro n h₁ h₂ h₃
    apply (w.total (by omega : n ≠ n+1)).resolve_right
    intro he
    have hc := (h (n+1-c) (n-c) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).mp (by simpa using he)
    exact ha (hn _ _ (by omega) hc)

/-- Two out of three strips agree. Their offsets from the left edge
of the final block have ratio at least five. -/
theorem slots (w : Window R t (2*t+r-1)) (ht : 512*width ≤ t) (hr : 256*width ≤ r) :
    ∃ a b j : ℤ, width ≤ a ∧ 5*a ≤ b ∧ b ≤ 65*width ∧ 0 ≤ j ∧ j < 2 ∧
      Stripe R (t+a) j ∧ Stripe R (t+b) j := by
  have hh := wide
  obtain ⟨x,i,hx,hx',hi,hi',h₁⟩ := stripe w (m := t+width) (by omega) (by omega)
  obtain ⟨y,j,hy,hy',hj,hj',h₂⟩ := stripe w (m := t+8*width) (by omega) (by omega)
  obtain ⟨z,k,hz,hz',hk,hk',h₃⟩ := stripe w (m := t+64*width) (by omega) (by omega)
  rcases (show i = j ∨ i = k ∨ j = k by omega) with e|e|e
  · subst j
    exact ⟨x-t,y-t,i,by omega,by omega,by omega,hi,hi',by simpa,by simpa⟩
  · subst k
    exact ⟨x-t,z-t,i,by omega,by omega,by omega,hi,hi',by simpa,by simpa⟩
  · subst k
    exact ⟨y-t,z-t,j,by omega,by omega,by omega,hj,hj',by simpa,by simpa⟩

end Erdos195.Corner
