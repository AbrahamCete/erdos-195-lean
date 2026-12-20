import Erdos195.PivotPrice

/-!
# Disjoint grids of obstructions

If the cut does not pay the outer price, a positive fraction of the
tested scales can be organised into parallel progressions of scales.
Their entire demand matrices agree, and no new endpoint belongs to
two different shells. A completion must alternate on every grid.
-/

namespace Erdos195.Pivot

open Finset Ray

def Tag.point {W : ℕ} (a : Tag W) (T : ℕ) : ℤ := a.1.val*T+a.2.val

def SameDemands (p : Ranking) (n W T U : ℕ) := ∀ a b : Tag W,
  Demand p n (a.point T) (b.point T) ↔ Demand p n (a.point U) (b.point U)

def Footprint (k d : ℕ) (X : Finset ℕ) : Set ℕ :=
  {t | ∃ x ∈ X, ∃ j < k, t = x+d*j}

def Orchard (p : Ranking) (n k R m W C : ℕ) :=
  ∃ (d : ℕ) (X : Finset ℕ), 0 < d ∧ d ≤ C ∧ m ≤ #X ∧ Parallel k d X ∧
    (∀ T ∈ Footprint k d X, 2^W ∣ T ∧ W < T ∧ 12*T+W ≤ R ∧ 5*R+W ≤ 60*T+C*m ∧
      Fork p n W T) ∧
    ∀ T ∈ Footprint k d X, ∀ U ∈ Footprint k d X, SameDemands p n W T U ∧
      ∀ x, Shell W T x → Shell W U x → T = U

/-- Two opposed turns force an alternating subsequence of length
four in every completion. Its first and last edges are demands. -/
theorem Fork.alternates {p : Ranking} {n W T : ℕ} {S : RelationZ}
    (h : Fork p n W T) (hs : Completion p n S) :
    ∃ k < W, ∃ A B, Split k A B ∧ ∃ x y z w,
      Shell W T x ∧ Shell W T y ∧ Shell W T z ∧ Shell W T w ∧
      Face k A x ∧ Face k B y ∧ Face k A z ∧ Face k B w ∧
      Demand p n y x ∧ Demand p n w z ∧ S x y ∧ S y z ∧ S z w := by
  obtain ⟨k,hk,A,B,s,⟨a,b,c,ha,hb,hc,fa,fb,fc,dab,dca⟩,
    ⟨u,v,w,hu,hv,hw,fu,fv,fw,duv,dwu⟩⟩ := h
  rcases hs.total (Face.ne s fa fu) with h₁ | h₂
  · exact ⟨k,hk,B,A,s.symm,b,a,u,w,hb,ha,hu,hw,fb,fa,fu,fw,dab,dwu,
      hs.demands dab,h₁,hs.demands dwu⟩
  · exact ⟨k,hk,A,B,s,v,u,a,c,hv,hu,ha,hc,fv,fu,fa,fc,duv,dca,
      hs.demands duv,h₂,hs.demands dca⟩

private theorem shell_unique {W Q T U : ℕ} {x : ℤ} (hq : W < Q)
    (ht : Q ∣ T) (hu : Q ∣ U) (hd : 295*((U:ℤ)-(T:ℤ)).natAbs < T)
    (hx : Shell W T x) (hy : Shell W U x) : T = U := by
  obtain ⟨i,u,hi,_,hu₀,hu₁,rfl⟩ := hx
  obtain ⟨j,v,_,hj,hv₀,hv₁,he⟩ := hy
  have huv : u = v := by
    have hh : (Q:ℤ) ∣ u-v := by
      rw [show u-v = j*U-i*T by omega]
      exact Int.dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast hu : (Q:ℤ) ∣ (U:ℤ)) j)
        (dvd_mul_of_dvd_right (by exact_mod_cast ht : (Q:ℤ) ∣ (T:ℤ)) i)
    by_contra hn
    have := Int.natAbs_le_of_dvd_ne_zero hh (sub_ne_zero.mpr hn)
    omega
  have h : (i-j)*T = j*((U:ℤ)-T) := by rw [sub_mul,mul_sub]; omega
  have hij : i = j := by
    by_contra hn
    have hg := congrArg Int.natAbs h
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at hg
    have ha := Nat.mul_le_mul_right T (show 1 ≤ (i-j).natAbs from by omega)
    have hb := Nat.mul_le_mul_right ((U:ℤ)-(T:ℤ)).natAbs hj
    omega
  subst j
  have hh : i*T = i*U := by omega
  exact_mod_cast mul_left_cancel₀ (by omega : i ≠ 0) hh

def Balanced (k m W C R n : ℕ) (p : Ranking) (X : Finset ℕ) (b d : ℕ) :=
  let Q := 2^W
  0 < d ∧ Q*d ≤ C ∧ m ≤ #X ∧ Parallel k d X ∧
  (∀ z ∈ Footprint k d X, W < Q*(b+z) ∧ 12*(Q*(b+z))+W ≤ R ∧
    5*R+W ≤ 60*(Q*(b+z))+C*m ∧ Fork p n W (Q*(b+z))) ∧
  ∀ z ∈ Footprint k d X, ∀ w ∈ Footprint k d X,
    SameDemands p n W (Q*(b+z)) (Q*(b+w)) ∧
      295*((Q*(b+w):ℕ)-(Q*(b+z):ℕ):ℤ).natAbs < Q*(b+z)

theorem Balanced.pack {k m W C R n b d : ℕ} {p : Ranking} {X : Finset ℕ}
    (h : Balanced k m W C R n p X b d) : Orchard p n k R m W C := by
  let Q := 2^W
  let s := fun z : ℕ => Q*(b+z)
  have hq : W < Q := Nat.lt_two_pow_self
  have hi : Function.Injective s := fun _ _ he =>
    Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q) he)
  have step (x j : ℕ) : s x+Q*d*j = s (x+d*j) := by unfold s; ring
  obtain ⟨hd,hc,hx,hp,ha,hb⟩ := h
  have back (t : ℕ) (ht : t ∈ Footprint k (Q*d) (X.image s)) :
      ∃ z ∈ Footprint k d X, t = s z := by
    obtain ⟨v,hv,j,hj,rfl⟩ := ht
    obtain ⟨x,hh,rfl⟩ := mem_image.mp hv
    exact ⟨_,⟨x,hh,j,hj,rfl⟩,step _ _⟩
  refine ⟨Q*d,X.image s,Nat.mul_pos (by omega) hd,hc,
    by rw [card_image_of_injective _ hi]; exact hx,?_,?_,?_⟩
  · intro a ha' c hc' i j hi' hj he
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ha'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc'
    rw [step,step] at he
    obtain ⟨h₁,h₂⟩ := hp x hx' y hy i j hi' hj (hi he)
    exact ⟨congrArg s h₁,h₂⟩
  · intro T ht
    obtain ⟨z,hz,rfl⟩ := back T ht
    exact ⟨dvd_mul_right _ _,ha z hz⟩
  · intro T ht U hu
    obtain ⟨z,hz,rfl⟩ := back T ht
    obtain ⟨w,hw,rfl⟩ := back U hu
    obtain ⟨hs,hd'⟩ := hb z hz w hw
    exact ⟨hs,fun _ => shell_unique hq (dvd_mul_right _ _) (dvd_mul_right _ _) hd'⟩

end Erdos195.Pivot
