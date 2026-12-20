import Erdos195.TidePack
import Erdos195.LocalSandwich

/-!
# Directional pressure in an arbitrary integer ranking

A node is charged at most once, no matter how many rising triples or
falling fours it contains. The seven-level restriction on its step
prevents charging an arbitrarily long chain of ancestors for the same
progression.
-/

namespace Erdos195.Flood
open Tide Direction Finset

def DownFour (p : Ranking) (x d : ℤ) :=
  p (x+3*d) < p (x+2*d) ∧ p (x+2*d) < p (x+d) ∧ p (x+d) < p x

def Offence (w : Board) (x d : ℤ) := w.lo ≤ x ∧
  ((x+2*d ≤ w.hi ∧ Asc w.p x d) ∨ (x+3*d ≤ w.hi ∧ DownFour w.p x d))

def Wet (w : Board) := ∃ x d, 0 < d ∧ d%128 ≠ 0 ∧ Offence w x d

variable {w : Board} {a S T : ℕ}

theorem clear (hp : Function.Injective w.p) (h : ¬ Wet w) (a : ℤ) :
    Tier (fun i j => w.p (a+j) < w.p (a+i)) (w.lo-a) (w.hi-a) := by
  refine ⟨⟨fun h₁ => (not_lt.mpr h₁.le),fun h₁ h₂ => h₂.trans h₁,
    fun hn => lt_or_gt_of_ne (hp.ne (fun e => hn (add_left_cancel e.symm)))⟩,?_,?_⟩
  · intro x d hx hd he ht h₁ h₂
    exact h ⟨a+x,d,hd,he,by omega,.inl ⟨by omega,by
      unfold Asc; simp only [add_assoc]; exact ⟨h₂,h₁⟩⟩⟩
  · intro x d hx hd he ht h₁ h₂ h₃
    exact h ⟨a+x,d,hd,he,by omega,.inr ⟨by omega,by
      unfold DownFour; simp only [add_assoc]; exact ⟨h₃,h₂,h₁⟩⟩⟩

theorem crossing (hp : Function.Injective w.p) (fit : Fit w a S)
    (he : (S:ℤ)%2 = 0) (both : Both w a S T) : Wet w := by
  by_contra ht
  obtain ⟨x,y,hx,hx',hy,hy',e,lx,ly⟩ := both
  obtain ⟨hl,hu⟩ := fit
  obtain ⟨j,A,hj,hj',ini,s⟩ := tier_sandwich (clear hp ht a) (M := 2*S)
    (by omega) (by omega) (by omega)
  have impossible (u v : ℤ) (hu₀ : a ≤ u) (hu₁ : u < (a:ℤ)+S)
      (hv₀ : a ≤ v) (hv₁ : v < (a:ℤ)+S) (hu' : (u-a)%2 = j) (hv' : (v-a)%2 ≠ j)
      (lu : Lost w.p T S u) (lv : Lost w.p T S v) : False := by
    have ha := s (u+S-a) (v-a) (by omega) (by omega) (by omega)
      (by omega) (by omega) hv'
    have hb := s (u-a) (v+S-a) (by omega) (by omega) (by omega)
      (by omega) hu' (by omega)
    simp only [show ∀ z : ℤ, (a:ℤ)+(z-a) = z from fun z => by omega] at ha hb
    have h₀ : A (u+S-a) := ha.mp (lv.1.trans_le lu.2)
    have h₁ := hb.mpr (ini _ _ (by omega) h₀)
    exact (not_lt.mpr lv.2) (h₁.trans lu.1)
  by_cases he' : (x-a)%2 = j
  · exact impossible x y hx hx' hy hy' he' (by omega) lx ly
  · exact impossible y x hy hy' hx hx' (by omega) he' ly lx

open scoped Classical in
noncomputable def spots (w : Board) : ℕ → Finset ℤ
  | 0 => if Wet w then {0} else ∅
  | n+1 => (spots (w.down 0) n).image (fun i => 2*i) ∪
      (spots (w.down 1) n).image (fun i => 2*i+1)

theorem split (w : Board) (n : ℕ) :
    (spots w (n+1)).card = (spots (w.down 0) n).card + (spots (w.down 1) n).card := by
  rw [spots,card_union_of_disjoint,card_image_of_injective,card_image_of_injective]
  · intro i j h; dsimp only at h; omega
  · intro i j h; dsimp only at h; omega
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    obtain ⟨j,_,hj⟩ := mem_image.mp hy
    omega

noncomputable def pressure (w : Board) (m : ℕ) :=
  ∑ j ∈ range m, (spots w j).card

theorem step (w : Board) (m : ℕ) :
    pressure w (m+1) =
    pressure (w.down 0) m + pressure (w.down 1) m + (spots w 0).card := by
  simp only [pressure,sum_range_succ',split,sum_add_distrib]

theorem rule : Rule (fun w => Function.Injective w.p) pressure where
  down _ hi r _ _ := child_inj hi r
  sum w m := by rw [step]; omega
  pay w m n a T _ hp fit both := by
    have hh := crossing hp fit (by rw [pow_succ',Nat.cast_mul,Nat.cast_ofNat]; omega) both
    rw [step,spots,ite_eq_left hh,card_singleton]; omega

end Erdos195.Flood
