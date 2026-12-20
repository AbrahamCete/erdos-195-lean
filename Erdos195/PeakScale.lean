import Erdos195.PeakBalance

/-! # Affine transfer and the first actual binary split -/

open Finset

namespace Erdos195.Peak

def affine (d r x : ℤ) := d*x+r

variable {p : Ranking} {S W : Finset ℤ} {d r : ℤ}

theorem inj (hd : d ≠ 0) (r : ℤ) : Function.Injective (affine d r) :=
  fun _ _ he => mul_left_cancel₀ hd (add_right_cancel he)

theorem transfer (p : Ranking) (hd : d ≠ 0) (r : ℤ) (S : Finset ℤ) :
    #(deficit (p ∘ affine d r) S) ≤ #(deficit p (S.image (affine d r))) := by
  let f := affine d r
  have hf := inj hd r
  have he (x y : ℤ) : 2*f y-f x = f (2*y-x) := by unfold f affine;ring
  apply card_le_card_of_injOn (fun z => (f z.1,f z.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,hp,hn⟩ := mem_deficit.mp h
    change (f x,f y) ∈ deficit p (S.image f)
    refine mem_deficit.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,hp,?_⟩
    rw [he]
    rintro ⟨hz,hl⟩
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hz
    exact hn ⟨hf hz' ▸ hz,hl⟩
  · intro a _ b _ heq
    exact Prod.ext (hf (Prod.mk.inj heq).1) (hf (Prod.mk.inj heq).2)

theorem balanced_child (hp : Function.Injective p)
    (h : Balanced #(lane (lane W 1 r) 2 0) #(lane (lane W 1 r) 2 1)) :
    37*#(lane W 1 r)^2 ≤ 1600*#(deficit p (lane W 1 r)) := by
  let A := lane W 1 r
  let U := A.image (fun x => x/2)
  have he (x : ℤ) (hx : x ∈ A) : affine 2 r (x/2) = x := by
    have := (mem_lane.mp hx).2
    rw [bit_one] at this
    unfold affine
    omega
  have eq : U.image (affine 2 r) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      rw [he z hz]
      exact hz
    · intro hx
      exact mem_image.mpr ⟨x/2,mem_image_of_mem _ hx,he _ hx⟩
  have card : #U = #A := by
    have := card_image_of_injective U (inj (by decide : (2:ℤ) ≠ 0) r)
    rwa [eq,eq_comm] at this
  have bits (i : ℤ) : #(lane U 1 i) = #(lane A 2 i) := by
    unfold U lane
    rw [filter_image]
    simp only [bit_one]
    apply card_image_iff.mpr
    intro x hx y hy hxy
    exact (he _ (mem_filter.mp hx).1).symm.trans
      ((congrArg (affine 2 r) hxy).trans (he _ (mem_filter.mp hy).1))
  have hb : Balanced #(lane U 1 0) #(lane U 1 1) := by rwa [bits,bits]
  have h1 := balanced (hp.comp (inj (by decide : (2:ℤ) ≠ 0) r)) hb
  have h2 := transfer p (by decide : (2:ℤ) ≠ 0) r U
  rw [card] at h1
  rw [eq] at h2
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- Even if every point has the same parity, we may remove the
common dyadic prefix and expose a nontrivial split. -/
theorem normalize (h : 1 < #W) :
    ∃ (S : Finset ℤ) (d r : ℤ), d ≠ 0 ∧ W = S.image (affine d r) ∧
      0 < #(lane S 1 0) ∧ 0 < #(lane S 1 1) := by
  classical
  obtain ⟨x,hx,r,hr,hne⟩ := one_lt_card.mp h
  have hsplit : ∃ k : ℕ, ∃ y ∈ W, ¬ (2:ℤ)^(k+1) ∣ y-r := by
    let n := (x-r).natAbs
    refine ⟨n,x,hx,fun hd => hne (sub_eq_zero.mp ?_)⟩
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_pow,show (2:ℤ).natAbs = 2 by decide]
    exact (Nat.lt_succ_self n).trans (Nat.lt_pow_self (by decide))
  let k := Nat.find hsplit
  let d : ℤ := 2^k
  have hd : d ≠ 0 := by unfold d;positivity
  have div (y : ℤ) (hy : y ∈ W) : d ∣ y-r := by
    unfold d
    cases hk : k with
    | zero => rw [pow_zero];exact one_dvd _
    | succ i =>
      have hh : i < Nat.find hsplit := by change i < k;omega
      exact of_not_not fun h' => Nat.find_min hsplit hh ⟨y,hy,h'⟩
  let S := W.image (fun y => (y-r)/d)
  have left (y : ℤ) (hy : y ∈ W) : affine d r ((y-r)/d) = y := by
    rw [affine,Int.mul_ediv_cancel' (div y hy)]
    omega
  refine ⟨S,d,r,hd,?_,?_,?_⟩
  · ext y
    constructor
    · intro hy
      exact mem_image.mpr ⟨(y-r)/d,mem_image_of_mem _ hy,left _ hy⟩
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      rw [left a ha]
      exact ha
  · exact card_pos.mpr ⟨(r-r)/d,mem_lane.mpr
      ⟨mem_image_of_mem _ hr,by simp [bit]⟩⟩
  · obtain ⟨y,hy,hn⟩ := Nat.find_spec hsplit
    have hy' : (y-r)/d%2 ≠ 0 := by
      intro hh
      obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr hh
      apply hn
      rw [pow_succ]
      change d*2 ∣ y-r
      exact ⟨u,by rw [mul_assoc,← hu,Int.mul_ediv_cancel' (div y hy)]⟩
    exact card_pos.mpr ⟨(y-r)/d,mem_lane.mpr
      ⟨mem_image_of_mem _ hy,by rw [bit_one];omega⟩⟩

end Erdos195.Peak
