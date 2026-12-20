import Erdos195.PivotHalo
import Erdos195.PivotPack

/-!
# Linear price in forced outer points

For any given length k there is an absolute C. For a late enough
cut covering radius R without an obstructed split, m disjoint
parallel k-term progressions must already occur (as sets) in the band
`5R-Cm ≤ |x| ≤ 25R`, for every positive m with `B+Cm ≤ R`.
-/

namespace Erdos195.Pivot

open Finset

def Halo (p : Ranking) (n k R m C : ℕ) :=
  ∃ (d : ℤ) (X : Finset ℤ), d ≠ 0 ∧ d.natAbs ≤ C ∧ m ≤ #X ∧
    (∀ x ∈ X, ∀ j : ℕ, j < k →
      p (x+d*j) < n ∧ 5*R ≤ (x+d*j).natAbs + C*m ∧ (x+d*j).natAbs ≤ 25*R) ∧
    ∀ x ∈ X, ∀ y ∈ X, ∀ i j : ℕ, i < k → j < k →
      x+d*i = y+d*j → x = y ∧ i = j

def price (W Q L H : ℕ) := 60*(Q*H)+(60*Q+6*W)+(295*Q*L+1)

theorem budget {B W Q L H m R : ℕ} (hq : 0 < Q) (hm : 0 < m)
    (h : 12*B+12*Q+W+1 + price W Q L H*m ≤ R) :
    ∃ b : ℕ, ∀ z < H*m,
      B ≤ Q*(b+z) ∧ 12*(Q*(b+z))+W ≤ R ∧ 5*R+W ≤ 60*(Q*(b+z))+price W Q L H*m := by
  let a := (R-W)/(12*Q)
  have hc : 60*(Q*(H*m))+(60*Q+6*W) ≤ price W Q L H*m := by
    have := Nat.le_mul_of_pos_right (60*Q+6*W) hm
    unfold price
    rw [Nat.add_mul,Nat.add_mul,← Nat.mul_assoc Q,← Nat.mul_assoc 60]
    omega
  have ha : 12*(Q*a)+W ≤ R ∧ R < 12*(Q*a)+12*Q+W := by
    have hy := Nat.mul_div_le (R-W) (12*Q)
    have hz := Nat.lt_mul_div_succ (R-W) (show 0 < 12*Q by omega)
    rw [Nat.mul_add,mul_one] at hz
    rw [← Nat.mul_assoc]
    unfold a
    omega
  refine ⟨a-H*m,?_⟩
  intro z hz
  have hu := Nat.mul_le_mul_left Q hz.le
  rw [Nat.mul_add,Nat.mul_sub]
  omega

variable {p : Ranking} {n k W T R m C : ℕ}

abbrev Tag (W : ℕ) := Columns 295 × Fin W

def FitsTag (p : Ranking) (n T : ℕ) (c : Tag W) :=
  60 ≤ c.1.val.natAbs ∧ p (c.1.val*T+c.2.val) < n

private theorem paint {H : ℕ} {S : ℕ → ℕ} (hw : 0 < W)
    (h : ∀ z < H, Outlier p n W (S z)) :
    ∃ f : ℕ → Tag W, ∀ z < H, FitsTag p n (S z) (f z) := by
  have hh (z : ℕ) : ∃ c : Tag W, z < H → FitsTag p n (S z) c := by
    by_cases hz : z < H
    · obtain ⟨i,u,hi,hu,hu₀,hu₁,hp⟩ := h z hz
      refine ⟨(⟨i,mem_Icc.mpr (by omega)⟩,⟨u.toNat,by omega⟩),fun _ => ⟨hi,?_⟩⟩
      change p (i*S z+↑u.toNat) < n
      rwa [Int.toNat_of_nonneg hu₀]
    · exact ⟨(⟨0,mem_Icc.mpr (by omega)⟩,⟨0,hw⟩),fun t => (hz t).elim⟩
  exact Classical.skolem.mp hh

theorem inflate {H Q b d : ℕ} {c : Tag W} {X : Finset ℕ}
    (hk : 0 < k) (hm : 0 < m) (hq : 0 < Q) (hd : 0 < d) (hc : 295*Q*d ≤ C)
    (hx : m ≤ #X) (hy : Parallel k d X)
    (hr : ∀ z < H, 12*(Q*(b+z))+W ≤ R ∧ 5*R+W ≤ 60*(Q*(b+z))+C*m)
    (hf : ∀ x ∈ X, ∀ j < k, x+d*j < H ∧ FitsTag p n (Q*(b+(x+d*j))) c) :
    Halo p n k R m C := by
  let i := c.1.val
  let u := c.2.val
  let D : ℤ := i*Q*d
  let y (x : ℕ) : ℤ := i*(Q*(b+x):ℕ)+u
  obtain ⟨x₀,h₀⟩ := Finset.card_pos.mp (hm.trans_le hx)
  have hi : 60 ≤ i.natAbs := (hf x₀ h₀ 0 hk).2.1
  have hi' : i.natAbs ≤ 295 := by
    have := mem_Icc.mp c.1.property
    unfold i
    omega
  have hn : i ≠ 0 := by omega
  have hp : (Q:ℤ) ≠ 0 := by omega
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hn hp) (by omega)
  have hD' : D.natAbs ≤ C := by
    unfold D
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_right Q hi')).trans hc
  have hinj : Function.Injective y := by
    intro x z he
    unfold y at he
    simp only [Nat.cast_mul,Nat.cast_add] at he
    have := mul_left_cancel₀ hp (mul_left_cancel₀ hn (add_right_cancel he))
    omega
  have step (x j : ℕ) : y x+D*j = y (x+d*j) := by
    unfold y D
    push_cast
    ring
  refine ⟨D,X.image y,hD,hD',by rw [card_image_of_injective _ hinj]; exact hx,?_,?_⟩
  · intro v hv j hj
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hv
    obtain ⟨hz,_,ho⟩ := hf x hx' j hj
    obtain ⟨ha,hb⟩ := hr _ hz
    have hu : (u:ℤ) < W := by exact_mod_cast c.2.isLt
    obtain ⟨hl,hu'⟩ := outlier_bounds hi hi' (Nat.cast_nonneg u) hu ha
    rw [step]
    unfold y
    exact ⟨ho,by omega,hu'⟩
  · intro v hv w hw i' j hi' hj he
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    rw [step,step] at he
    obtain ⟨h₁,h₂⟩ := hy x hx' z hz i' j hi' hj (hinj he)
    exact ⟨congrArg y h₁,h₂⟩

/-- An asymptotic price at every length, not just for isolated points.
The universal price C does not depend on the ranking. -/
theorem halo (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {p : Ranking}, Function.Injective p →
      ∃ B, ∀ {n R m : ℕ}, 0 < m → B+C*m ≤ R → Covers p n R →
        Closed p n → Unforked p n → Halo p n k R m C := by
  obtain ⟨W,hw,ho⟩ := outliers
  have : Nonempty (Tag W) := ⟨(⟨0,mem_Icc.mpr (by omega)⟩,⟨0,hw⟩)⟩
  obtain ⟨L,H,_,_,hp⟩ := parallel k hk (Tag W)
  let Q : ℕ := 2^W
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨price W Q L H,by unfold price; omega,?_⟩
  intro p hi
  obtain ⟨B,hB⟩ := ho hi
  refine ⟨12*B+12*Q+W+1,?_⟩
  intro n R m hm h hr hc hu
  obtain ⟨b,hb⟩ := budget hq hm h
  have hout (z : ℕ) (hz : z < H*m) : Outlier p n W (Q*(b+z)) :=
    hB (hb _ hz).1 (dvd_mul_right _ _) (hb _ hz).2.1 hr hc hu
  obtain ⟨f,hf⟩ := paint hw hout
  obtain ⟨d,c,X,hd,hdL,hx,hy,hz⟩ := hp m f
  apply inflate (Q := Q) (c := c) hk hm hq hd _ hx hy (fun z hz => (hb z hz).2)
  · intro x hx' j hj
    obtain ⟨h₁,h₂⟩ := hz x hx' j hj
    exact ⟨h₁,h₂ ▸ hf _ h₁⟩
  · have := Nat.mul_le_mul_left (295*Q) hdL
    unfold price
    omega

end Erdos195.Pivot
