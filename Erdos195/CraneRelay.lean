import Erdos195.CraneProject

/-! # Sending every remote site through a live edge -/

namespace Erdos195.Crane
open Erdos195.Cable Finset

variable {s : Finset ℕ} {j L D Q : ℕ} {f A : ℕ → ℕ}

theorem relay (a : Start s) (b : Split s (j+1))
    (g : Project (fun m => Live s (j+1) m) D f)
    (w : s.sup id ≤ Q) {m : ℕ} (u : D ≤ m) (l : 4*(L+Q+1) ≤ f m) :
    ∃ n : ℕ, L ≤ n ∧ n < m ∧ f n = n ∧ Link (slope 2) (Q+2*D) n m ∧
      ∃ q ∈ s, ∃ t : ℕ, q < t ∧ 2*t = n+q ∧ n+t = f m := by
  obtain ⟨q,h,t,r,v⟩ := (g.live _ u).back a b
  have small := (le_sup (f := id) h).trans w
  change q ≤ Q at small
  have lo := g.low m
  have cl := g.close m
  let n := (2*t-q).toNat
  have x : (n:ℤ) = 2*t-q := by unfold n;omega
  have fix : f n = n := g.fixes n (by rw [x];exact v)
  have link' := Cable.link (k := 2) (n := n) (m := m) (by decide)
    (q := q+2*(m-f m)) (by omega) (show q+2*(m-f m) ≤ Q+2*D by omega)
  exact ⟨n,by omega,by omega,fix,link',q,h,t.toNat,by omega,by omega,by omega⟩

theorem response (a : Start s) (b : Split s (j+1))
    (g : Project (fun m => Live s (j+1) m) D f) (A : ℕ → ℕ) (L : ℕ) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      Response (clock A f D) (slope 2) (s.sup id+2*D) L (T*D)
        (fun n => f n = n ∧ ∃ q ∈ s, Pulse A 2 q T n) := by
  let v := range (4*(L+s.sup id+1)+D)
  refine ⟨v.sup A+1,fun T h m r => ?_⟩
  have top := (g.cut A m T).mp r
  have lo := g.low m
  have l : 4*(L+s.sup id+1)+D ≤ f m := by
    by_contra! e
    have := le_sup (f := A) (show f m ∈ v from mem_range.mpr e)
    omega
  obtain ⟨n,u,o,w,e,q,z,t,p,d,y⟩ := relay a b g le_rfl (m := m) (by omega) (by omega : 4*(L+s.sup id+1) ≤ f m)
  refine ⟨n,u,o,e,fun k => ⟨w,q,z,t,p,d,?_,by rwa [y]⟩⟩
  rwa [←not_le,g.cut,w,not_le] at k

end Erdos195.Crane
