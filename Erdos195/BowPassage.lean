import Erdos195.BowBoth

/-! # Charging every late rank cut to exact peaks or direct 2+2 valleys -/

namespace Erdos195.Bow
open Erdos195.Cable Erdos195.RayMerge Finset

variable {A B : Ray} {k d a : ℕ} {S : Finset ℕ}

def Paid (A B : Ray) (k : ℕ) (S : Finset ℕ) (T n : ℕ) :=
  ∃ y ∈ S, ∃ t : ℕ, k*t = n+(y+1) ∧ Mark A B k y t ∧ A n < T ∧ T ≤ A (n+t)

/-- The edge coordinate n, not the number of arrows, is charged once.
This applies to any fixed pair of opposite parities for k = 1 or any
fixed three representatives of the classes modulo three for k = 2. -/
theorem toll (i : Function.Injective A) (j : Function.Injective B) (h : NoCross A B)
    (p : 0 < k) (v : k ≤ 2) (g : Basis k (S.image (·+1))) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → Mass A ((S.image (·+1)).sup id) L T (Paid A B k S T) := by
  classical
  choose b w using late i j
  obtain ⟨V,u⟩ := g.mass p v i (L+2*S.sup b)
  refine ⟨V,fun T q => ?_⟩
  obtain ⟨s,r,f⟩ := u T q
  have good (n) (hn : n ∈ s) : L ≤ n ∧ A n < T ∧ Paid A B k S T n := by
    obtain ⟨c,m,z,zs,t,low,e,l,d⟩ := r n hn
    obtain ⟨y,ys,rfl⟩ := mem_image.mp zs
    have bw := le_sup (f := b) ys
    have tt := Nat.mul_le_mul_right t v
    obtain ⟨small,up,old⟩ := w y t (by omega)
    have edge : Edge A k (y+1) t := by
      refine ⟨low,?_⟩
      rw [add_mul,one_mul,e,Nat.add_sub_cancel,show n+(y+1)+t-(y+1)=n+t by omega]
      exact l.trans_le d
    exact ⟨by omega,m,y,ys,t,e,read i h small up old p v edge,l,d⟩
  refine ⟨s,good,?_⟩
  convert f using 2
  exact sum_congr rfl fun n hn => by simp only [fee,(good n hn).2.2,(r n hn).2.2,↓reduceIte]

end Erdos195.Bow
