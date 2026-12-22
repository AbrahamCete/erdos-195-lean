import Erdos195.BillowSweep

/-!
# Paying for a shift loss with a vertex cover

The tariff is per vertex, not per position of the witnessing triple.
It works for every shift with enough lost sites.
-/

namespace Erdos195.Billow

open Outward Finset

variable {p : Ranking} {x h m X a z L u d v H j T P B : ℕ} {V : Finset ℕ}

/-- The permitted step multipliers on one sublattice. -/
def steps (m h : ℕ) := (Icc 1 (262144*m)).image fun q => q*h

theorem steps_bound : (steps m h).card ≤ 262144*m := by
  apply le_trans card_image_le
  rw [Nat.card_Icc]
  omega

theorem Frame.charged (f : Frame X a z L) (hh : 0 < h) (hm : 0 < m)
    (step : m*h ≤ 2*L)
    (cover : Cover (fun i => p i) X z L (steps m h) V) (T : ℕ) :
    (alarms p T a L m h).card ≤ 1048576*m * V.card := by
  classical
  apply le_trans (b := (V.biUnion (sources m h)).card) _ (total fun v _ => sources_card hm h v)
  apply card_le_card
  intro x hx
  obtain ⟨lx,s⟩ := mem_filter.mp hx
  obtain ⟨⟨ax,xe⟩,_⟩ := mem_loss.mp lx
  obtain ⟨q,hq,u,fire,pay⟩ := f.shot ax xe hh step s
  obtain ⟨v,hv,mv⟩ := cover _ (mem_image_of_mem (fun q => q*h) hq) u fire
  exact mem_biUnion.mpr ⟨v,mv,pay v hv⟩

private theorem bill {n c : ℕ} (e : m*H = L) (b : m = 64*P*B)
    (losses : L < 2*(4*P*B)*n) (bound : n ≤ 1048576*m*c + 3*H) :
    L < 2^30 * P^2 * B^2 * c := by
  have g := losses.trans_le (Nat.mul_le_mul_left _ bound)
  rw [← e,b] at g ⊢
  linarith only [g,show 0 ≤ P*B*H from Nat.zero_le _]

/-- Every cover of the permitted family must be large. -/
theorem Frame.bill (f : Frame X a z L) (hp : Function.Injective p) (against : Against p)
    (hh : 0 < h) (hh' : h ≤ 2*H) (hm : m = 2^j) (e : m*H = L) (b : m = 64*P*B)
    (losses : L < 2*(4*P*B)*(loss p T a L (m*h)).card)
    (cover : Cover (fun i => p i) X z L (steps m h) V) :
    L < 2^30 * P^2 * B^2 * V.card := by
  have step : m*h ≤ 2*L := by
    apply le_trans (Nat.mul_le_mul_left m hh')
    rw [← e]; exact le_of_eq (by ring)
  have ha : 262144*m*h ≤ a := by
    rw [Nat.mul_assoc]
    have := f.lower
    have := f.small
    omega
  have c := f.charged hh (by rw [hm]; positivity) step cover T
  apply Erdos195.Billow.bill e b losses
  exact le_trans (bins hp against hh hh' ha hm e) (Nat.add_le_add_right c _)


/-- The selected sublattice works before any vertices are deleted. -/
def Rich (w : ℕ → ℕ) (X z L P B h : ℕ) :=
  ∀ E : Finset ℕ, 2^32 * P^3 * B^2 * E.card ≤ X →
    ∃ S, Volley w X z L (steps (64*P*B) h) E S ∧ X < 2^32 * P^3 * B^2 * S.card

theorem Frame.rich (f : Frame X a z L) (hp : Function.Injective p) (against : Against p)
    (hh : 0 < h) (hh' : h ≤ 2*H) (hm : m = 2^j) (e : m*H = L) (b : m = 64*P*B)
    (losses : L < 2*(4*P*B)*(loss p T a L (m*h)).card)
    (eq : P*L = X) (pos : 0 < P) : Rich (fun i => p i) X z L P B h := by
  intro E he
  rw [← b]
  obtain ⟨S,hs,V,cover,pay⟩ := sweep (fun i => p i) X z L (steps m h) E
  refine ⟨S,hs,?_⟩
  have g := f.bill hp against hh hh' hm e b losses cover
  have bound := Nat.mul_lt_mul_of_pos_left
    (g.trans_le (Nat.mul_le_mul_left _ pay)) pos
  rw [eq] at bound
  linarith only [bound,he]

/-- Every cyclic shift through H has a rich representative:
either the shift itself or one extension by the full row. -/
theorem Frame.service (f : Frame X a z L) (hp : Function.Injective p) (against : Against p)
    (drop : Falls p T a L (4*P*B)) (hm : 64*P*B = 2^j)
    (e : 64*P*B*H = L) (eq : P*L = X) (pos : 0 < P) (hu : 0 < u) (hu' : u ≤ H) :
    ∃ h, (h = u ∨ h = H+u) ∧ Rich (fun i => p i) X z L P B h := by
  obtain ⟨h,hh,losses⟩ := drop.shift e hu'
  exact ⟨h,hh,f.rich hp against (by omega) (by omega) hm e rfl losses eq pos⟩

end Erdos195.Billow
