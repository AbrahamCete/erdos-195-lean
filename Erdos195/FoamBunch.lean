import Erdos195.FoamTernary

/-! # Simultaneous 2+2 demands and peaks on unrestricted NoCross pairs -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

open Erdos195.RayMerge Erdos195.Bow

variable {A B : Ray} {k M y : ℕ} {S : Finset ℕ}

/-- All extremal words at one landing on A: the peak (k = 1) or
the last site of the valley (k = 2). The steps vary affinely. -/
def Bunch (A B : Ray) (k : ℕ) (S : Finset ℕ) (m : ℕ) :=
  ∃ T : ℕ, T ≤ A m ∧ ∀ y ∈ S, ∃ t : ℕ, Mark A B k y t ∧
    (k+1)*t=m+(y+1) ∧ A (m-t)<T

theorem Fan.bunch (v : Fan A k M (y+1)) (i : Function.Injective A)
    (j : Function.Injective B) (h : NoCross A B) (p : 0 < k) (u : k ≤ 2)
    (l : ∀ x ∈ S, x%M=y%M) : Heavy (Bunch A B k S) := by
  choose L g using late i j
  apply ((v (S.sup id+1)).late (3*S.sup L)).mono
  rintro m ⟨a,T,o,w⟩
  refine ⟨T,o,fun x c => ?_⟩
  have sm : x ≤ S.sup id := le_sup (f := id) c
  have e : (x+1)%M=(y+1)%M := by rw [Nat.add_mod x 1,Nat.add_mod y 1,l _ c]
  obtain ⟨n,⟨t,z,d,q⟩,b⟩ := w (x+1) (by omega) e
  have eq : (k+1)*t=m+(x+1) := by rw [add_mul,one_mul,d];omega
  have w := le_sup (f := L) c
  have r := Nat.mul_le_mul_right t u
  obtain ⟨lower,tb,old⟩ := g x t (by omega)
  refine ⟨t,read i h lower tb old p u ?_,eq,by rwa [show m-t=n by omega]⟩
  refine ⟨z,?_⟩
  rw [d,eq,Nat.add_sub_cancel,Nat.add_sub_cancel]
  exact b.trans_le o

/-- All but one binary class support *every finite family* of
anchors of that class at a common peak. -/
theorem peaks (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (J : ℕ) : ∃ E : Finset ℕ, E.card ≤ 1 ∧ ∀ y : ℕ, y%2^J ∉ E →
      ∀ S : Finset ℕ, (∀ x ∈ S, x%2^J=y%2^J) → Heavy (Bunch A B 1 S) := by
  obtain ⟨E,v,b⟩ := binary i J
  exact ⟨E,v,fun y l _ e =>
    (not_not.mp (mt (b y) l)).bunch i j h (by decide) (by decide) e⟩

/-- All but J+1 ternary classes support every finite family of anchors
of that class with direct 2+2 arrows at a common landing. -/
theorem valleys (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (J : ℕ) : ∃ E : Finset ℕ, E.card ≤ J+1 ∧ ∀ y : ℕ, y%3^J ∉ E →
      ∀ S : Finset ℕ, (∀ x ∈ S, x%3^J=y%3^J) → Heavy (Bunch A B 2 S) := by
  obtain ⟨E,v,b⟩ := ternary i J
  exact ⟨E,v,fun y l _ e =>
    (not_not.mp (mt (b y) l)).bunch i j h (by decide) le_rfl e⟩

end Erdos195.Foam
