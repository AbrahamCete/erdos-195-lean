import Erdos195.FoamChoose

/-! # Charging common landing fans at every late cut -/

namespace Erdos195.Foam
open Erdos195.Cable Erdos195.Crane Finset

variable {s : Finset ℕ} {k D q r m M L Q T : ℕ} {P : ℕ → Prop} {A f : ℕ → ℕ}

theorem Field.response (g : Field s k D P f) (p : 0 < k) (v : k ≤ 2)
    (u : s.sup id ≤ Q) (A : ℕ → ℕ) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      Response (clock A f D) (slope k) (Q+2*D) L (T*D)
        (fun n => f n = n ∧ Band A k ((k+1)*D) Q s T n) := by
  let e := range (4*(L+Q+1)+D)
  refine ⟨e.sup A+1,fun T h y z => ?_⟩
  have top := (g.proj.cut A y T).mp z
  have lo := g.proj.low y
  have l : 4*(L+Q+1)+D ≤ f y := by
    by_contra! i
    have := le_sup (f := A) (show f y ∈ e from mem_range.mpr i)
    omega
  obtain ⟨n,i,b,c,⟨r,j,a⟩,w⟩ := g.choose p v u
    (by omega : 4*(L+Q+1) ≤ f y) (g.proj.live y (by omega)) top
  have eq := g.proj.fixes n c
  refine ⟨n,i,b.trans_le lo,a.link p v j lo (g.proj.close y),fun d => ⟨eq,w ?_⟩⟩
  rwa [←not_le,g.proj.cut,eq,not_le] at d

theorem Field.toll (g : Field s k D P f) (p : 0 < k) (v : k ≤ 2)
    (u : s.sup id ≤ Q) (a : Function.Injective A) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → Mass A (Q+2*D) L T (Band A k ((k+1)*D) Q s T) := by
  classical
  obtain ⟨T₀,h⟩ := g.response p v u A (L+8*(Q+2*D)+1)
  refine ⟨T₀,fun T c => ?_⟩
  obtain ⟨r,t,e⟩ := (h T c).mass (steep p v) (g.proj.inj a) (by omega)
  refine ⟨r,?_,?_⟩
  · intro i z
    obtain ⟨l,m,w,o⟩ := t i z
    rw [←not_le,g.proj.cut,w,not_le] at m
    exact ⟨by omega,m,o⟩
  convert e using 2
  exact sum_congr rfl fun n hn => by
    simp only [fee,(t n hn).2.2.1,(t n hn).2.2.2,true_and,↓reduceIte]

end Erdos195.Foam
