import Erdos195.SurfZoom

/-! # The joint full-measure test on the two original clocks -/

namespace Erdos195.Surf
open Shoal Surge RayMerge Swell

/-- A positive z looks on A. A negative z looks on B, with
reflected relative coordinate and reflected absolute anchor. -/
def duet (A B : Ray) (r d : ℤ) : Chorus := fun z L N j y =>
  if 0 < z then swath (clock A) r d z L N j y
  else swath (clock B) (-1-r) d (-z) L N j (-y)

variable {C r d z x y : ℤ} {b h L N j : ℕ} {E : ℝ} {p : Ranking} {A B : Ray}

private theorem to_swath {M : ℕ} (hm : wide L d z ≤ M)
    (hd : 0 < d) (ho : z%2=1)
    (w : wakes p gear r d z M N j y) : swath p r d z L N j y := by
  obtain ⟨hs,hx,ht,hb⟩ := w
  exact ⟨hs,narrow hd ho (le_trans (by gcongr) hx),ht,hb⟩

private theorem both (ha : Function.Injective A) (hb : Function.Injective B)
    (ht : Same A (right p) ∧ Same B (left p)) (hd : 0 < d) (C : ℤ) (L N : ℕ) :
    ∃ M, ∀ z ∈ keys C, ∀ j y, wakes p gear r d z M 0 j y → duet A B r d z L N j y := by
  classical
  obtain ⟨a,ha'⟩ := Beacon.prior (clock_inj ha) N
  obtain ⟨b,hb'⟩ := Beacon.prior (clock_inj hb) N
  let D := (keys C).sup (wide L d)
  let c := max a b
  refine ⟨D+c.toNat+2,?_⟩
  intro z hz j y hh
  have hw : wide L d z ≤ D := Finset.le_sup hz
  have ho := (mem_keys.mp hz).2
  unfold duet
  split
  · rename_i hn
    have hg : wakes (clock A) (gear) (1*r-0) d (1*z) D N j (1*y) :=
      wake_clock gentle (.inl rfl) (by decide) hd (by simpa only [one_mul] using hn)
        (fun i j => by simpa only [right,add_zero,one_mul] using ht.1 i j)
        (fun x hx => ha' x ((le_max_left a b).trans hx)) hh
    simp only [one_mul,sub_zero] at hg
    exact to_swath hw hd ho hg
  have hg : wakes (clock B) gear (-1*r-1) d (-1*z) D N j (-1*y) :=
    wake_clock gentle (.inr rfl) (by decide) hd (by omega)
      (fun i j => by rw [ht.2];unfold left;rw [show -1*((i:ℤ)+1)= -1-i by ring,
        show -1*((j:ℤ)+1)= -1-j by ring])
      (fun x hx => hb' x ((le_max_right a b).trans hx)) hh
  rw [show (-1:ℤ)*r-1= -1-r by ring,neg_one_mul,neg_one_mul] at hg
  apply to_swath _ hd (by omega) hg
  simpa only [wide,mul_neg,Int.natAbs_neg] using hw

theorem Bureau.duet (v : Bureau b h E)
    (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (r d : ℤ) (hd : 0 < d) : Surf.cover (2^(h+100)) (Surf.duet A B r d) := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  intro L N J
  obtain ⟨M,hm⟩ := both (r := r) ha hb ht hd (2^(h+100)) L N
  apply le_antisymm (Stop.size_le _)
  rw [←v.cover hp h4 r d hd M 0 J]
  refine trace_mono ?_ le_rfl
  rintro j y ⟨z,hz,hh⟩
  exact ⟨z,hz,hm _ hz _ _ hh⟩

theorem staged_duet (A B : Ray) (r d : ℤ) : Staged (duet A B r d) := by
  intro z L N M hl hn j y
  unfold duet
  split
  · exact staged_swath _ _ _ _ _ _ _ hl hn _ _
  exact staged_swath _ _ _ _ _ _ _ hl hn _ _

end Erdos195.Surf
