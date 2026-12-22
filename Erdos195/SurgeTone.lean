import Erdos195.SurgePrice
import Erdos195.BeaconCadence

/-! # One absolute comparison margin on all fixed dyadic meshes -/

namespace Erdos195.Surge
open Beacon Chord Tide

variable {p : Ranking} {x y : ℤ}

private theorem horizon {G : ℤ} (hg : 1 ≤ G) :
    ∃ n : ℕ, G ≤ (2:ℤ)^(2^n:ℕ) ∧ ∀ j < n, (2:ℤ)^(2^j:ℕ) ≤ G := by
  let m := Nat.log 2 G.toNat
  let n := Nat.clog 2 (m+1)
  have he : G = (G.toNat : ℤ) := by omega
  have ha : G.toNat < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hb : 2^m ≤ G.toNat := Nat.pow_log_le_self _ (by omega)
  refine ⟨n,?_,?_⟩
  · have h := ha.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_pow_clog (by decide : 1 < 2) (m+1)))
    rw [he]
    exact_mod_cast h
  · intro j hj
    have hu : 2^j ≤ m := le_of_not_gt fun h => hj.not_ge (Nat.clog_le_of_le_pow h)
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans hb
    rw [he]
    exact_mod_cast h

theorem Fades.flat (h : Fades p) :
    ∃ T : ℤ, ∀ L U, T ≤ L → Flat p L U 2 := by
  obtain ⟨T,ht⟩ := h.uniform 1
  refine ⟨T,fun L U hl => flat_of (fun z hz => ?_) (fun z hz => ?_)⟩
  · simpa only [pow_zero] using ht 0 (by decide) z (hl.trans hz.1)
  · simpa only [pow_one] using ht 1 le_rfl z (hl.trans hz.1)

/-- The four-term assumption is only needed on sufficiently late boards. -/
def TailFree (p : Ranking) :=
  ∃ T : ℤ, ∀ L U, T ≤ L → (Board.mk p L U).Sealed

theorem global_tail (h : FourFree p) : TailFree p :=
  ⟨0,fun _ _ _ a b _ _ => h a b⟩

theorem TailFree.down (h : TailFree p) (r : ℤ) : TailFree (child p r) := by
  obtain ⟨T,ht⟩ := h
  refine ⟨T-r+|T|+|r|,fun L U hl => ?_⟩
  have h₀ : T ≤ 2*L+r := by simp only [abs_eq_max_neg] at hl; omega
  have he := (ht (2*L+r) (2*U+r) h₀).down r
  simpa only [Board.down,show (2*L+r+1-r)/2=L by omega,show (2*U+r-r)/2=U by omega] using he

def margin : ℤ := 524288

theorem Quiet.direct (h : Quiet p) (hp : Function.Injective p) (h4 : TailFree p) :
    ∃ T : ℤ, ∀ x y, T + margin*|y-x| ≤ x → (y-x)%2 = 1 → Fast p 1 x → p x < p y := by
  obtain ⟨A,ha⟩ := h.light
  obtain ⟨B,hb⟩ := h.fades.flat
  obtain ⟨C,hc⟩ := h4
  refine ⟨max 1 (max A (max B C)),fun x y hx ho hf => ?_⟩
  let G := |y-x|
  let L := x-131072*G
  let U := x+131072*G
  have hg : 1 ≤ G := by unfold G; rw [abs_eq_max_neg]; omega
  obtain ⟨n,hn,hs⟩ := horizon hg
  change _ + 524288*G ≤ _ at hx
  have h₀ : A ≤ L ∧ B ≤ L ∧ C ≤ L ∧ G ≤ L ∧ U ≤ 2*L := by unfold L U; omega
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h₀
  have he := ha L U h₁ h₅ n (fun j hj => (hs j hj).trans h₄)
  have hr := reach (w := ⟨p,L,U⟩) (P := 8) hp (hc L U h₃) hg
    (by decide : (1:ℤ) ≤ 2) (n := n) (by linarith) (by norm_num; linarith)
  exact hr x y ho le_rfl le_rfl le_rfl (hb L U h₂) hf

theorem Quiet.unit (h : Quiet p) (hp : Function.Injective p) (h4 : TailFree p) :
    ∃ T : ℤ, Tone p 1 T margin := by
  obtain ⟨A,ha⟩ := h.fades.flat
  obtain ⟨B,hb⟩ := h.direct hp h4
  let T := max A B
  have phase (x y z : ℤ) (hx : T ≤ x) (hy : T ≤ y) (e : y=x+1*z) :=
    (ha T (max x y) (le_max_left _ _)).phase (by decide : (0:ℤ)<1) one (by decide)
      ⟨hx,le_max_left _ _⟩ ⟨hy,le_max_right _ _⟩ e
  refine ⟨T,phase,?_⟩
  intro x y z hx hy he ho
  have hn : 0 ≤ margin*|y-x| := mul_nonneg (by decide) (abs_nonneg _)
  have hf := phase x y z (by omega) (by omega) he
  rw [ite_eq_right (by omega : ¬z%2=0)] at hf
  have hT : B ≤ T := le_max_right _ _
  rw [one_mul] at he
  constructor
  · intro lt
    by_contra e
    exact lt.not_ge (hb y x (by rw [abs_sub_comm]; omega) (by omega) (hf.mpr e)).le
  · exact hb x y (by omega) (by omega)

theorem tone (h : AtNodes Quiet p) (hp : Function.Injective p) (h4 : TailFree p) (n : ℕ) :
    ∃ T : ℤ, Tone p (2^n) T margin := by
  induction n generalizing p with
  | zero => rw [pow_zero]; exact h.root.unit hp h4
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih (h.descend 0) (child_inj hp 0) (h4.down 0)
    obtain ⟨B,hB⟩ := ih (h.descend 1) (child_inj hp 1) (h4.down 1)
    rw [pow_succ']
    refine ⟨2*max A B+1,Tone.up ?_⟩
    intro j hj hj'
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact hA.weaken (le_max_left _ _)
    · exact hB.weaken (le_max_right _ _)

end Erdos195.Surge
