import Erdos195.SurfSizes

/-! # The unrounded aperture and nested common-step packs -/

namespace Erdos195.Surf
open Erdos195.Span Shoal Filter Swell

variable {b h L i j J N M : ℕ} {E : ℝ} {p : Ranking} {Z : Stop} {x y z C a r d : ℤ}

private theorem from_core {D : ℕ}
    (hD : gear (j+i) ≤ D*gear j) (hd : 0 < d) (hM : ∀ x : ℤ, M ≤ x.natAbs → N ≤ p x)
    (w : core (fun x => p ((r+d*a)+d*2^i*x)) gear z (L*D+(r+d*a).natAbs+M+1) j y) :
    wakes p gear r d z L N (i+j) (2^i*y+a) := by
  obtain ⟨hy,hc,hw⟩ := w
  obtain ⟨hs,hx,ht⟩ := normalize_turn (L := L*D) (r := r+d*a) (M := M)
    gentle (by positivity : 0 < d*2^i) hy hc
  unfold wakes
  dsimp only
  rw [show r+d*(2^i*y+a)=(r+d*a)+d*2^i*y by ring,
    show d*(z*2^(i+j))=d*2^i*(z*2^j) by rw [pow_add];ring]
  refine ⟨hs,le_trans ?_ hx,hM _ ht,?_⟩
  · have hh : (gear (i+j):ℤ) ≤ D*(gear j:ℤ) := by rw [Nat.add_comm];exact_mod_cast hD
    rw [Nat.cast_mul,mul_assoc (L:ℤ) D]
    gcongr
  unfold Tide.Desc at *
  ring_nf at hw ⊢
  exact hw

theorem Bureau.cover (v : Bureau b h E) (hp : Function.Injective p)
    (h4 : FourFree p) (r d : ℤ) (hd : 0 < d) :
    cover (2^(h+100)) (wakes p gear r d) := by
  intro L N J
  obtain ⟨M,hM⟩ := radius hp N
  apply Stop.full (j := J) (C := 2^(h+100))
  intro i hi a _
  obtain ⟨D,hD⟩ := gentle.2 i
  have hd' : 0 < d*2^i := by positivity
  apply v.density (L := L*D+(r+d*a).natAbs+M+1) (affine_inj hp (r+d*a) hd'.ne')
    (affine_fourFree h4 (r+d*a) (d*2^i))
  intro z hz j y hh
  exact ⟨i+j,by omega,le_rfl,2^i*y+a,⟨z,hz,from_core (hD j) hd hM hh⟩,by simp⟩

theorem Bureau.uniform (v : Bureau b h E) : Uniform (fun _ => 1) gear (2^(h+100)) := by
  intro p hp h4 r d hd
  obtain ⟨z,hz,ht⟩ := (v.cover hp h4 r d hd).factor (staged p r d)
  exact ⟨z,(mem_keys.mp hz).1,(mem_keys.mp hz).2,ht.strong.thick⟩

theorem strong {r d z : ℤ} (w : Fleet p (fun _ => 1) gear r d z) (hd : 0 < d)
    (ho : z%2 = 1) : Strong (swath p r d z) := by
  intro L N hu
  apply w (wide L d z) N
  simp only [Dues,Surge.Cheap,one_mul]
  apply hu.of_nonneg_of_le (fun _ => by positivity)
  intro j
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply sites_mono
  rintro y ⟨hs,hx,ht,hb⟩
  exact ⟨hs,narrow hd ho hx,ht,hb⟩

def Bundle (p : Ranking) (r d z : ℤ) :=
  ∀ (a : ℤ) (i : ℕ), d ∣ a-r → Strong (swath p a (d*2^i) z)

theorem cylinder : ∃ C : ℤ, 0 < C ∧ ∀ p : Ranking, Function.Injective p → FourFree p →
    ∀ r d : ℤ, 0 < d → ∃ (z a : ℤ) (i : ℕ),
      |z| ≤ C ∧ z%2 = 1 ∧ d ∣ a-r ∧ Bundle p a (d*2^i) z := by
  obtain ⟨b,h,E,v⟩ := bureau
  refine ⟨2^(h+100),by positivity,?_⟩
  intro p hp h4 r d hd
  obtain ⟨z,a,i,hz,ho,ha,hh⟩ := v.uniform.cylinder gentle (fun _ _ _ => le_rfl) hp h4 r d hd
  exact ⟨z,a,i,hz,ho,ha,fun c k hc => strong (hh c k hc) (by positivity) ho⟩

end Erdos195.Surf
