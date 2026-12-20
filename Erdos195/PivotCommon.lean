import Erdos195.PivotHarvest

/-!
# The same six affine tracks at every selected scale

The two turns may be selected once for the whole orchard, before the
completion is chosen. Only the order of the two centres may vary.
-/

namespace Erdos195.Pivot

open Ray Finset

def Tracks (p : Ranking) (n W k : ℕ) (Z : Set ℕ) (A B : ℤ) :=
  ∃ x y z : Tag W, ∀ T ∈ Z,
    Shell W T (x.point T) ∧ Shell W T (y.point T) ∧ Shell W T (z.point T) ∧
    Face k A (x.point T) ∧ Face k B (y.point T) ∧ Face k B (z.point T) ∧
    Demand p n (x.point T) (y.point T) ∧ Demand p n (z.point T) (x.point T)

variable {p : Ranking} {n W T k m R C : ℕ} {x A B : ℤ}

private theorem to_tag (hk : k < W) (ht : 2^W ∣ T) (h : Shell W T x) (f : Face k A x) :
    ∃ a : Tag W, a.point T = x ∧ ∀ U : ℕ, 2^W ∣ U → Shell W U (a.point U) ∧
      Face k A (a.point U) := by
  obtain ⟨i,u,hi,hu,hu₀,hu₁,rfl⟩ := h
  let a : Tag W := (⟨i,mem_Icc.mpr (by omega)⟩,⟨u.toNat,by omega⟩)
  have he (V : ℕ) : a.point V = i*V+u := by
    change i*V+↑u.toNat = _
    rw [Int.toNat_of_nonneg hu₀]
  have dvd (V : ℕ) (hv : 2^W ∣ V) : (2:ℤ)^(k+1) ∣ (V:ℤ) := by
    exact_mod_cast dvd_trans (pow_dvd_pow 2 hk) hv
  refine ⟨a,he T,?_⟩
  intro U hU
  rw [he U]
  refine ⟨⟨_,_,hi,hu,hu₀,hu₁,rfl⟩,?_⟩
  have hh : Face k A u := by
    apply f.trans
    unfold Face
    rw [show u-(i*T+u) = -(i*T) by ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd _ ht) _)
  exact hh.move (dvd _ hU) _

theorem Turn.tracks {Z : Set ℕ} (h : Turn p n W T k A B) (hk : k < W)
    (ht : 2^W ∣ T) (hz : ∀ U ∈ Z, 2^W ∣ U ∧ SameDemands p n W T U) :
    Tracks p n W k Z A B := by
  obtain ⟨x,y,z,hs,hs',hs'',hf,hf',hf'',h₁,h₂⟩ := h
  obtain ⟨a,ha,ha'⟩ := to_tag hk ht hs hf
  obtain ⟨b,hb,hb'⟩ := to_tag hk ht hs' hf'
  obtain ⟨c,hc,hc'⟩ := to_tag hk ht hs'' hf''
  refine ⟨a,b,c,?_⟩
  intro U hu
  obtain ⟨hU,hD⟩ := hz U hu
  exact ⟨(ha' U hU).1,(hb' U hU).1,(hc' U hU).1,
    (ha' U hU).2,(hb' U hU).2,(hc' U hU).2,
    (hD a b).mp (by rwa [ha,hb]),(hD c a).mp (by rwa [hc,ha])⟩

theorem Orchard.common (h : Orchard p n k R m W C) (hm : 0 < m) (hk : 0 < k) :
    ∃ (d : ℕ) (X : Finset ℕ), 0 < d ∧ d ≤ C ∧ m ≤ #X ∧ Parallel k d X ∧
      (∀ T ∈ Footprint k d X, 2^W ∣ T ∧ W < T ∧ 12*T+W ≤ R ∧ 5*R+W ≤ 60*T+C*m) ∧
      (∀ T ∈ Footprint k d X, ∀ U ∈ Footprint k d X, ∀ x, Shell W T x → Shell W U x → T = U) ∧
      ∃ l < W, ∃ A B, Split l A B ∧ Tracks p n W l (Footprint k d X) A B ∧
        Tracks p n W l (Footprint k d X) B A := by
  obtain ⟨d,X,hd,hc,hx,hp,ha,hb⟩ := h
  obtain ⟨x,hx'⟩ := Finset.card_pos.mp (hm.trans_le hx)
  have ht : x+d*0 ∈ Footprint k d X := ⟨x,hx',0,hk,rfl⟩
  obtain ⟨hm,_,_,_,l,hl,A,B,s,g,g'⟩ := ha _ ht
  have hD (U : ℕ) (hu : U ∈ Footprint k d X) := And.intro (ha _ hu).1 (hb _ ht U hu).1
  refine ⟨d,X,hd,hc,hx,hp,?_,fun T ht U hu => (hb T ht U hu).2,
    l,hl,A,B,s,g.tracks hl hm hD,g'.tracks hl hm hD⟩
  intro T ht
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := ha _ ht
  exact ⟨h₁,h₂,h₃,h₄⟩

end Erdos195.Pivot
