import Erdos195.EventHeavy
import Erdos195.MirrorLinear

/-!
# A two-thirds law for poor reflection centres

The disjoint event strips reduce the exponent in the size of the sample
from log₉ 6 to 2/3. Both the unscaled cubic inequality and the sharper
constants at exact geometric scales are proved below.
-/

open Finset

namespace Erdos195.Event

theorem Moves.signed_cube {p : Ranking} {W H E : Finset ℤ} {d : ℤ → ℤ}
    (h : Moves p W H 1 d) (hp : Function.Injective p)
    (h4 : Valid p W H) (hd : ∀ t ∈ H, d t ≠ 0)
    (hE : E.Nonempty) (sub : E ⊆ W) (he : ∀ x ∈ E, ∀ t ∈ H, p x < p t)
    {t : ℕ} (ht : 0 < t) (hn : #(W \ E) ≤ t^3) :
    #H ≤ 124*t^2 := by
  obtain ⟨σ,J,hs,hJ,hj,hpos⟩ := choose_sign hd
  obtain ⟨x,hx,hend⟩ := exists_max_image E (fun y => σ*y) hE
  have move : Moves p W J σ (fun z => σ*d z) := by
    intro z hz y hy hh
    simpa only [← mul_assoc,hs] using h.restrict hJ z hz y hy hh
  have hh := move.cube hp (h4.sub Subset.rfl hJ) (by intro h0;rw [h0] at hs;omega)
    hpos (sub hx) (fun z hz => he x hx z (hJ hz)) hend ht hn
  omega

end Erdos195.Event

namespace Erdos195.Mirror

open Runs

variable {p : Ranking} {B W E : Finset ℤ} {m k N O t : ℕ}

/-- An arbitrary seed and at most t³ additions to the sample. -/
theorem perfect_cube (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (hE : E.Nonempty) (he : ∀ b ∈ B, E ⊆ earlier p W b)
    (hm : ∀ b ∈ B, loss (earlier p W b) b = ∅)
    (ht : 0 < t) (hc : #(W \ E) ≤ t^3) :
    #B ≤ 124*t^2+1 := by
  rcases B.eq_empty_or_nonempty with h0 | h0
  · simp [h0]
  obtain ⟨l,hl,hmax⟩ := exists_max_image B p h0
  obtain ⟨d,hd,h⟩ := successive hp hl hmax hm
  have hi (x : ℤ) (hx : x ∈ E) (z : ℤ) (hz : z ∈ B.erase l) :
      p x < p z := (mem_earlier.mp (he z (mem_of_mem_erase hz) hx)).2
  have gap : #(earlier p W l \ E) ≤ t^3 := by
    refine le_trans (card_le_card ?_) hc
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_earlier.mp hx1).1,hx2⟩
  have hh := h.signed_cube hp (h4.sub (filter_subset _ _) (erase_subset _ _)) hd
    hE (he _ hl) hi ht gap
  rw [card_erase_of_mem hl] at hh
  omega

theorem cube_scale (hp : Function.Injective p) : Scale p 8 4 125 59000 := by
  refine ⟨by decide,by decide,by decide,?_,by decide⟩
  intro i W' B' E' h4 hE he hm hc
  have eq (a : ℕ) : (2^i)^a = (2^a)^i := by rw [← pow_mul, mul_comm, pow_mul]
  have h := perfect_cube hp h4 hE he hm (by positivity : 0 < 2^i)
    (by rw [eq]; exact hc)
  rw [eq] at h
  change #B' ≤ 124*4^i+1 at h
  have : 0 < 4^i := by positivity
  omega

theorem cube_window (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (sub : B ⊆ W) (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : N ≤ m*8^k) :
    #B ≤ 103008*m*4^k :=
  finite_window_at (cube_scale hp) hp h4 sub ht hm hl hn

theorem cube_sample (hp : Function.Injective p) (h4 : Climb.Clean p W)
    (sub : B ⊆ W) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m)
    (hn : #W ≤ m*8^k) :
    #B ≤ 59008*m*4^k :=
  finite_at (cube_scale hp) hp h4 sub hm hl hn

theorem cube_visits (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(arms hp 1 0 b) ≤ m)
    (hn : N ≤ m*8^k) :
    #B ≤ 103008*m*4^k := by
  let W := sample hp (O+N) 1 0 0
  have sub : B ⊆ W := fun b hb => mem_filter.mpr
    ⟨mem_old.mpr (ht b hb).2,Or.inl (one_dvd _)⟩
  apply cube_window hp (Event.Valid.of_free h4) sub ht hm _ hn
  intro b hb
  unfold W
  rw [sample_eq hp (ht b hb).2 (one_dvd _),loss_eq]
  exact hl b hb

private theorem round {b C : ℕ} (hc : 0 < C) (hm : 0 < m) (hb : b ≤ N)
    (h : ∀ k : ℕ, N ≤ m*8^k → b ≤ C*m*4^k) :
    b^3 ≤ (4*C)^3*m*N^2 := by
  suffices hh : ∀ k : ℕ, N ≤ m*8^k → b^3 ≤ (4*C)^3*m*N^2 by
    apply hh N
    exact (Nat.lt_pow_self (by decide : 1 < 8)).le.trans (Nat.le_mul_of_pos_left _ hm)
  intro k
  induction k with
  | zero =>
    intro he
    rw [pow_zero,mul_one] at he
    have hu : N ≤ (4*C)^3*m := he.trans (Nat.le_mul_of_pos_left _ (by positivity))
    calc
      b^3 ≤ N^3 := Nat.pow_le_pow_left hb _
      _ = N*N^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hu
  | succ k ih =>
    intro he
    rcases le_or_gt N (m*8^k) with hs | hs
    · exact ih hs
    have eq : (4^k)^3 = (8^k)^2 := by
      rw [← pow_mul,mul_comm k 3,pow_mul,← pow_mul 8,mul_comm k 2,pow_mul]
      rfl
    calc
      b^3 ≤ (C*m*4^(k+1))^3 := Nat.pow_le_pow_left (h _ he) _
      _ = (4*C)^3*m*(m*8^k)^2 := by rw [pow_succ 4,mul_pow, mul_pow (4^k),eq]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs.le _)

/-- Finite unconditional two-thirds law. Missing reflected endpoints count
as defects, whether or not they are ever in W. -/
theorem cubic_sample (hp : Function.Injective p) (h4 : Climb.Clean p W)
    (sub : B ⊆ W) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m) :
    #B^3 ≤ 236032^3*m*#W^2 :=
  round (C := 59008) (by decide) hm (card_le_card sub)
    (fun _ => cube_sample hp h4 sub hm hl)

/-- Uniform in the location of the time window. -/
theorem cubic_window (hp : Function.Injective p) (h4 : Event.Valid p W B)
    (sub : B ⊆ W) (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(loss (earlier p W b) b) ≤ m) :
    #B^3 ≤ 412032^3*m*N^2 :=
  round (C := 103008) (by decide) hm (During.size hp ht)
    (fun _ => cube_window hp h4 sub ht hm hl)

/-- Every visit b in B has at most m ordered triples centred there. -/
theorem cubic (hp : Function.Injective p) (h4 : FourFree p)
    (ht : During p O N B) (hm : 0 < m)
    (hl : ∀ b ∈ B, #(arms hp 1 0 b) ≤ m) :
    #B^3 ≤ 412032^3*m*N^2 :=
  round (C := 103008) (by decide) hm (During.size hp ht)
    (fun _ => cube_visits hp h4 ht hm hl)

end Erdos195.Mirror
