import Erdos195.RillCover

/-! # A change of phase survives in the child that contains the outer terms -/

namespace Erdos195.Rill

def Jump (R : RelationZ) (a q : ℤ) := R a (a+q) ∧ R (a+q) (a+2*q)
def Rev (R : RelationZ) (m : ℤ) : RelationZ := fun x y => R (m-1-y) (m-1-x)
def Sub (R : RelationZ) (r q : ℤ) : RelationZ := fun x y => R (r+q*x) (r+q*y)
def Nimble (R : RelationZ) (x : ℤ) := ¬R (x-1) x

structure Rules (R : RelationZ) (m : ℤ) : Prop where
  either : ∀ {i}, 0 ≤ i → i < m → R (i-1) i ∨ R i (i+1)
  single : ∀ {a b}, -2 ≤ a → a < b → b < m → Jump R a 1 → Jump R b 1 → False
  carry : ∀ {a}, -2 ≤ a → a < m → Jump R a 1 → Jump R (a-2) 2 ∨ Jump R a 2

variable {R : RelationZ} {m a b x y : ℤ}

private theorem back {q : ℤ} :
    Jump (Rev R m) a q ↔ Jump R (m-1-a-2*q) q := by
  simp only [Jump,Rev,show m-1-(a+2*q) = m-1-a-2*q by ring,
    show m-1-a-2*q+2*q=m-1-a by ring, show m-1-a-2*q+q=m-1-(a+q) by ring,and_comm]

theorem Rules.rev (h : Rules R m) : Rules (Rev R m) m where
  either := by
    intro i hi hu
    unfold Rev
    rw [show m-1-(i-1) = m-1-i+1 by omega,show m-1-(i+1) = m-1-i-1 by omega]
    exact (h.either (by omega) (by omega)).symm
  single := by
    intro a b ha hb hc h₁ h₂
    exact h.single (by omega) (by omega) (by omega) (back.mp h₂) (back.mp h₁)
  carry := by
    intro a ha hb hj
    rw [back,back]
    convert (h.carry (by omega) (by omega) (back.mp hj)).symm using 2 <;> ring_nf

theorem Rules.crop (h : Rules R m) (ha : 0 ≤ a) (hb : a+b ≤ m) :
    Rules (Sub R a 1) b where
  either := by
    intro i hi hu
    simp only [Sub,one_mul,←add_sub_assoc,←add_assoc]
    exact h.either (by omega) (by omega)
  single := by
    intro u v hu hv hw h₁ h₂
    simp only [Sub,Jump,one_mul,←add_assoc] at h₁ h₂
    exact h.single (a := a+u) (b := a+v) (by omega) (by omega) (by omega) h₁ h₂
  carry := by
    intro i hi hu hj
    simp only [Jump,Sub,one_mul,←add_assoc,←add_sub_assoc] at hj ⊢
    exact h.carry (a := a+i) (by omega) (by omega) hj

/-- Two points with no incoming rise in different parities enclose
a double rise. The upper endpoint uses the stronger margin of two. -/
theorem Rules.between {x y : ℤ} (h : Rules R m) (hl : 0 ≤ x) (hu : y < m) (ho : x < y)
    (hx : Nimble R x) (hy : Nimble R y) (hp : x%2 ≠ y%2) :
    ∃ b, x ≤ b ∧ b+2 ≤ y ∧ Jump R b 1 := by
  have h₁ : R (y-2) (y-1) := by
    rw [show y-2=y-1-1 by omega]
    exact
    (h.either (by omega : 0 ≤ y-1) (by omega)).resolve_right
      (by rw [show y-1+1=y by omega];exact hy)
  have he : x ≠ y-1 := by
    intro hxy
    subst x
    exact hy (by simpa using (h.either hl (by omega)).resolve_left hx)
  by_cases hn : R (y-2-1) (y-2)
  · refine ⟨y-3,by omega,by omega,?_⟩
    unfold Jump
    rw [show y-3+1=y-2 by omega,show y-3+2*1=y-1 by omega]
    exact ⟨by rwa [show y-3=y-2-1 by omega],h₁⟩
  obtain ⟨b,hb,hb',hj⟩ := h.between hl (by omega : y-2 < m) (by omega) hx hn (by omega)
  exact ⟨b,hb,by omega,hj⟩
termination_by (y-x).toNat
decreasing_by omega

theorem Rules.before (h : Rules R m) (hb : -2 ≤ b) (hu : b < m) (hj : Jump R b 1)
    (hx : 0 ≤ x) (hl : x ≤ b+1) (hn : Nimble R x) :
    x ≤ b ∧ x%2 = b%2 := by
  have he : x ≠ b+1 := by
    rintro rfl
    exact hn (by simpa using hj.1)
  have hh : x ≤ b := by omega
  by_contra! hne
  have he' : x%2 ≠ b%2 := hne hh
  have hi : Nimble R b := by
    intro hr
    apply h.single (a := b-1) (by omega) (by omega) hu _ hj
    simp only [Jump,show b-1+1=b by omega,show b-1+2*1=b+1 by omega]
    exact ⟨hr,hj.1⟩
  obtain ⟨i,hi,hi',hj'⟩ := h.between hx hu (by omega) hn hi he'
  exact h.single (by omega) (by omega) hu hj' hj

theorem Rules.after (h : Rules R m) (hb : -2 ≤ b) (hu : b < m) (hj : Jump R b 1)
    (ht : x < m) (hl : b+1 < x) (hn : Nimble R x) :
    x%2 ≠ b%2 := by
  have hq : b+2 ≠ x := by
    intro he
    exact hn (by rw [←he, show b+2-1=b+1 by omega]; simpa using hj.2)
  have hi : Nimble R (b+3) := by
    intro hr
    refine h.single hb (by omega : b < b+1) (by omega) hj ?_
    unfold Jump
    rw [show b+1+1=b+2 by omega,show b+1+2*1=b+3 by omega]
    exact ⟨by simpa using hj.2,by rwa [show b+2=b+3-1 by omega]⟩
  intro he
  obtain ⟨i,hi,hi',hj'⟩ := h.between (by omega : 0 ≤ b+3) ht (by omega) hi hn (by omega)
  exact h.single hb (by omega) (by omega) hj hj'

end Erdos195.Rill
