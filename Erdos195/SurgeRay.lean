import Erdos195.SurgeBurst
import Erdos195.SurgeChannel
import Erdos195.RayMerge

/-! # The estimates depend only on the two internal orders -/

namespace Erdos195.Surge
open RayMerge Beacon Chord Tide

/-- Auxiliary negative indices cannot affect any conclusion: all the
packet and cadence assertions concern arbitrarily late positive tails. -/
def clock (A : Ray) : Ranking :=
  fun i => if 0 ≤ i then 2*A i.toNat else 2*i.natAbs+1

variable {A B : Ray} {p q : Ranking}

theorem clock_eq (A : Ray) (x : ℕ) : clock A x = 2*A x := by simp [clock]

theorem clock_inj (ha : Function.Injective A) : Function.Injective (clock A) := by
  intro i j he
  unfold clock at he
  split_ifs at he
  · have := ha (show A i.toNat = A j.toNat by omega)
    omega
  all_goals omega

theorem clock_free (ha : RayMerge.Clean A) : TailFree (clock A) := by
  refine ⟨0,fun L U hl a b h₁ h₂ hab hbc hcd => ?_⟩
  have he : 0 ≤ a := hl.trans h₁.1
  have hf : 0 ≤ 3*b-2*a := hl.trans h₂.1
  change clock A a < clock A b at hab
  change clock A b < clock A (2*b-a) at hbc
  change clock A (2*b-a) < clock A (3*b-2*a) at hcd
  simp only [clock,ite_eq_left he,ite_eq_left hf,ite_eq_left (show 0 ≤ b by omega),
    ite_eq_left (show 0 ≤ 2*b-a by omega)] at hab hbc hcd
  exact ha a.toNat b.toNat (2*b-a).toNat (3*b-2*a).toNat
    (by omega) (by omega) (by omega) (by omega) (by omega)

theorem TailFree.sub (h : TailFree p) (k : ℕ) (r : ℤ) : TailFree (zoom p k r) := by
  induction k with
  | zero =>
    obtain ⟨T,ht⟩ := h
    refine ⟨T-r,fun L U hl a b h₁ h₂ => ?_⟩
    have hh := ht (L+r) (U+r) (by omega) (a+r) (b+r)
    simp only [Band] at h₁ h₂
    simp only [Band,zoom,pow_zero,one_mul] at hh ⊢
    rw [show 2*(b+r)-(a+r) = 2*b-a+r by omega,
      show 3*(b+r)-2*(a+r) = 3*b-2*a+r by omega] at hh
    exact hh ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
  | succ k ih =>
    rw [show zoom p (k+1) r = child (zoom p k r) 0 by
      funext a; unfold zoom child; congr 1; ring]
    exact ih.down 0

theorem Calm.ray (h : Calm p) (hp : Function.Injective p) (h4 : TailFree p) :
    AtNodes Cadence p :=
  fun k r => Calm.rhythm (restrict h k r) (zoom_inj hp _ _) (h4.sub k r)

def RayStorm (A : Ray) := Storm (clock A)

theorem open_ray (ha : Function.Injective A) (hc : RayMerge.Clean A) :
    RayStorm A ∨ AtNodes Cadence (clock A) := by
  rcases calm_or_storm (clock_inj ha) with h|h
  · exact .inr (h.ray (clock_inj ha) (clock_free hc))
  · exact .inl h

/-- No hypothesis on the other ray. -/
theorem ray (ha : Function.Injective A) (hc : RayMerge.Clean A) :
    RayStorm A ∨ ∃ r, Escape.Limit A r := by
  exact (open_ray ha hc).imp_right fun h => (funnel (clock_inj ha) h).limit (clock_eq A)

/-- A clean permutation not escaping linearly in either time direction
must have a storm. -/
theorem density {f : ℕ ≃ ℕ} (h : RayMerge.Clean f.symm) :
    RayStorm f.symm ∨ (Escape.Escapes f ∧ Escape.Escapes f.symm ∧
      ∃! r, Escape.Limit f.symm r ∧ Escape.Concentrated f r) := by
  rcases ray f.symm.injective h with h|⟨r,hr⟩
  · exact .inl h
  have hh : Escape.Canopy f.symm := .one hr
  exact .inr ⟨hh.inverse,hh.rank,r,⟨hr,hr.density⟩,fun _ e => hr.unique e.1⟩

/-- The order on the positive tail transfers the quantitative hypothesis;
no uniform bounds on the actual time stamps are needed. -/
theorem Quiet.transfer (hq : Quiet q) (L : ℤ)
    (e : ∀ x y, L ≤ x → L ≤ y → (p x < p y ↔ q x < q y)) : Quiet p := by
  have ht (x d : ℤ) (hx : L ≤ x) (hd : 0 < d) (h : Turn p d x) : Turn q d x := by
    unfold Turn Fast at h ⊢
    rwa [e _ _ hx (by omega),e _ _ (by omega) (by omega)] at h
  constructor
  · intro j
    obtain ⟨T,hT⟩ := hq.fades j
    exact ⟨max L T,fun x hx he => hT x (by omega) (ht x _ (by omega) (by positivity) he)⟩
  · obtain ⟨a,hs,T,hT⟩ := hq.cap
    refine ⟨a,hs,max L T,fun X hx j hj => ?_⟩
    refine lt_of_le_of_lt (Finset.card_le_card ?_) (hT X (by omega) j hj)
    intro x h
    obtain ⟨hb,he⟩ := (Board.mem _ _ _).mp h
    exact (Board.mem _ _ _).mpr ⟨hb,ht x _ (le_trans (by omega : L ≤ X) hb.1)
      (by positivity) he⟩

theorem Calm.transfer (h : Calm q) (c L : ℤ)
    (e : ∀ x y, L ≤ x → L ≤ y → (p x < p y ↔ q (x+c) < q (y+c))) : Calm p := by
  intro k r
  refine (h k (r+c)).transfer (max 0 (L-r)) ?_
  intro x y hx hy
  have hs : (1:ℤ) ≤ 2^k := one_le_pow₀ (by decide)
  have := le_mul_of_one_le_left (by omega : 0 ≤ x) hs
  have := le_mul_of_one_le_left (by omega : 0 ≤ y) hs
  have : L-r ≤ x := by omega
  have : L-r ≤ y := by omega
  simpa only [zoom,add_assoc] using e (2^k*x+r) (2^k*y+r) (by omega) (by omega)

theorem tracks (ht : Tracks A B p) (a : Calm (clock A)) (b : Calm (clock B)) :
    Calm p ∧ Calm (rev p) := by
  constructor
  · refine a.transfer 0 0 ?_
    intro x y hx hy
    have he := ht.1 x.toNat y.toNat
    simp only [right,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] at he
    simp only [add_zero,clock,ite_eq_left hx,ite_eq_left hy]
    omega
  · refine b.transfer (-1) 1 ?_
    intro x y hx hy
    have he := ht.2 (x-1).toNat (y-1).toNat
    unfold left at he
    rw [show -1-((x-1).toNat:ℤ) = -x by omega,
      show -1-((y-1).toNat:ℤ) = -y by omega] at he
    simp only [rev,clock,ite_eq_left (show 0 ≤ x+ -1 by omega),ite_eq_left (show 0 ≤ y+ -1 by omega)]
    rw [← sub_eq_add_neg,← sub_eq_add_neg]
    omega

end Erdos195.Surge
