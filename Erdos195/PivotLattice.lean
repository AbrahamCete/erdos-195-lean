import Erdos195.PivotPrice

/-!
# The price of a folded completion on every affine sublattice

Affine pullback preserves the obstruction: odd multiplication may change
a canonical representative, but it does not change parity in the local
coordinates. No extension of the pulled-back order is needed.
-/

namespace Erdos195.Pivot

open Ray

variable {p : Ranking} {n W T k : ℕ} {u v A B x y : ℤ}

private theorem map_side (s : Split k A B) (h : Face k A x) (g : Face k B y)
    (u : ℤ) (hv : v ≠ 0) (e : Preference) :
    code e (u+v*x) < code e (u+v*y) ↔ code e (u+v*A) < code e (u+v*B) := by
  obtain ⟨l,r,c,d,_,_,hne,hv',hz⟩ := first_split v 0 hv
  have he : v = 2^l*(c-d) := by rw [mul_sub,hv']; omega
  have ho : (c-d)%2 = 1 := by omega
  obtain ⟨s,a,b,_,_,hab,ha,hb⟩ := s
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := g
  have hy : ∀ t : ℤ, ((c-d)*t)%2 = t%2 :=
    fun t => by rw [Int.mul_emod,ho,one_mul]; omega
  have move (t : ℤ) : u+v*(2^k*t+s) = 2^(l+k)*((c-d)*t)+(u+v*s) := by
    rw [he,pow_add]; ring
  have hx' : x = 2^k*(a+2*i)+s := by rw [eq_add_of_sub_eq hi,ha]; ring
  have hy' : y = 2^k*(b+2*j)+s := by rw [eq_add_of_sub_eq hj,hb]; ring
  have hd : ((c-d)*(a+2*i))%2 ≠ ((c-d)*(b+2*j))%2 := by rw [hy,hy]; omega
  have hd' : ((c-d)*a)%2 ≠ ((c-d)*b)%2 := by rw [hy,hy]; exact hab
  rw [hx',hy',ha,hb,move,move,move,move,code_split e _ _ hd,code_split e _ _ hd',hy,hy]
  omega

theorem unforked_affine {R : RelationZ} {e : Preference} {D : Set ℤ}
    (h : Completion p n R) (hf : Fold.Agrees p n R e D) (u : ℤ) (hv : v ≠ 0) :
    Unforked (fun x => p (u+v*x)) n := by
  have ha := h.affine u v hv
  have bad {W T k A B} (s : Split k A B) (t : Turn (fun x => p (u+v*x)) n W T k A B)
      (he : code e (u+v*A) < code e (u+v*B)) : False := by
    obtain ⟨x,y,z,_,_,_,hx,hy,hz,hxy,hzx⟩ := t
    have h₁ := (hf _ _ hxy.2.2.2 hxy.2.2.1).mp (ha.demands hxy)
    have h₂ := (hf _ _ hzx.2.2.2 hzx.2.2.1).mp (ha.demands hzx)
    exact (Fold.reverse.mp h₂).2.1 ((map_side s hx hz u hv e).mpr he)
      ((Fold.reverse.mp h₁).1 ((map_side s hx hy u hv e).mpr he))
  rintro W T ⟨k,_,A,B,s,t,t'⟩
  have hn : u+v*A ≠ u+v*B := fun he => s.ne (mul_left_cancel₀ hv (add_left_cancel he))
  exact (code_cases hn e).elim (bad s t) (bad s.symm t')

/-- The constants C are the same in all nondegenerate lattice
coordinates. Only the starting threshold may depend on the clock and
the lattice, not on the cut, its completion, or the number of copies. -/
theorem lattice (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p : Ranking}, Function.Injective p →
      ∀ u v : ℤ, v ≠ 0 → ∃ B, ∀ {n R m : ℕ} {S : RelationZ} {e : Preference} {D : Set ℤ},
        0 < m → B+C*m ≤ R → Covers (fun x => p (u+v*x)) n R →
        Completion p n S → Fold.Agrees p n S e D → Halo (fun x => p (u+v*x)) n k R m C := by
  obtain ⟨C,hC,h⟩ := halo k hk
  refine ⟨C,hC,?_⟩
  intro p hp u v hv
  have hi : Function.Injective (fun x => p (u+v*x)) :=
    fun _ _ he => mul_left_cancel₀ hv (add_left_cancel (hp he))
  obtain ⟨B,hB⟩ := h hi
  refine ⟨B,?_⟩
  intro n R m S e D hm hR hr hs hd
  exact hB hm hR hr ((hs.affine u v hv).closed hi) (unforked_affine hs hd u hv)

end Erdos195.Pivot
