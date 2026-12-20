import Erdos195.MirrorAll

/-! # Triple centres in every symmetric step residue class -/

open Finset

namespace Erdos195.Mirror

/-- A symmetric residue restriction on the signed step. -/
def Allowed (d h x : ℤ) := d ∣ x-h ∨ d ∣ x+h

instance (d h x : ℤ) : Decidable (Allowed d h x) := by
  unfold Allowed
  infer_instance

variable {p : Ranking} {x a b r h d : ℤ} {N m : ℕ}

theorem Allowed.neg (hx : Allowed d h x) : Allowed d h (-x) := by
  rcases hx with hx | hx
  · right
    rw [show -x+h = -(x-h) by omega]
    exact dvd_neg.mpr hx
  · left
    rw [show -x-h = -(x+h) by omega]
    exact dvd_neg.mpr hx

theorem Allowed.shift (hr : d ∣ b-r) : Allowed d h (a-r) ↔ Allowed d h (a-b) := by
  constructor
  · rintro (ha|ha)
    · left
      rw [show a-b-h = (a-r-h)-(b-r) by omega]
      exact dvd_sub ha hr
    · right
      rw [show a-b+h = (a-r+h)-(b-r) by omega]
      exact dvd_sub ha hr
  · rintro (ha|ha)
    · left
      rw [show a-r-h = (a-b-h)+(b-r) by omega]
      exact dvd_add ha hr
    · right
      rw [show a-r+h = (a-b+h)+(b-r) by omega]
      exact dvd_add ha hr

noncomputable def old (hp : Function.Injective p) (N : ℕ) :=
  (finite_pre hp N).toFinset

/-- The earlier candidates, and the actual starts of ordered triples
centred at b, respectively. -/
noncomputable def candidates (hp : Function.Injective p) (d h b : ℤ) :=
  (old hp (p b)).filter (fun a => Allowed d h (a-b))

noncomputable def arms (hp : Function.Injective p) (d h b : ℤ) :=
  (candidates hp d h b).filter (fun a => p b < p (2*b-a))

noncomputable def sample (hp : Function.Injective p) (N : ℕ) (d h r : ℤ) :=
  (old hp N).filter (fun a => Allowed d h (a-r))

theorem mem_old {hp : Function.Injective p} : x ∈ old hp N ↔ p x < N :=
  (finite_pre hp _).mem_toFinset

theorem old_le (hp : Function.Injective p) (N : ℕ) : #(old hp N) ≤ N := by
  apply le_trans _ (card_range N).le
  apply card_le_card_of_injOn p _ hp.injOn
  intro x hx
  exact mem_range.mpr (mem_old.mp hx)

theorem mem_candidates {hp : Function.Injective p} :
    a ∈ candidates hp d h b ↔ p a < p b ∧ Allowed d h (a-b) := by
  simp only [candidates,mem_filter,mem_old]

theorem mem_arms {hp : Function.Injective p} :
    a ∈ arms hp d h b ↔ p a < p b ∧ p b < p (2*b-a) ∧ Allowed d h (b-a) := by
  rw [show b-a = -(a-b) by omega]
  have hh : Allowed d h (-(a-b)) ↔ Allowed d h (a-b) :=
    ⟨fun h => by simpa using h.neg,Allowed.neg⟩
  simp only [hh,arms,mem_filter,mem_candidates]
  tauto

theorem sample_eq (hp : Function.Injective p) (hb : p b < N) (hr : d ∣ b-r) :
    earlier p (sample hp N d h r) b = candidates hp d h b := by
  ext a
  simp only [mem_earlier,sample,mem_filter,mem_old,Allowed.shift hr,mem_candidates]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hb,h.2⟩,h.1⟩⟩

theorem loss_eq (hp : Function.Injective p) (d h b : ℤ) :
    loss (candidates hp d h b) b = arms hp d h b := by
  ext a
  simp only [mem_loss,arms,mem_filter,mem_candidates]
  refine and_congr_right (fun ha => ?_)
  have ne : p (2*b-a) ≠ p b := hp.ne (fun he => ha.1.ne (congrArg p (by omega)))
  have ok : Allowed d h (2*b-a-b) := by
    rw [show 2*b-a-b = -(a-b) by omega]
    exact ha.2.neg
  rw [and_iff_left ok]
  omega

/-- Either there are many arms at the centre or the supply of earlier eligible
points is so small that every one of them supplies a triple. -/
theorem one_residue {B : Finset ℤ} (hp : Function.Injective p) (h4 : FourFree p)
    (ht : ∀ b ∈ B, p b < N) (hd : ∀ b ∈ B, d ∣ b-r)
    (hl : ∀ b ∈ B, #(arms hp d h b) ≤ m)
    (hr : ∀ b ∈ B, #(arms hp d h b) < #(candidates hp d h b))
    (hm : 6 ≤ m) (hn : 3^(150*m) ≤ N) : m*#B ≤ 4*N := by
  have cap : #(sample hp N d h r) ≤ N := (card_filter_le _ _).trans (old_le hp N)
  apply all_or_many hp h4 ht cap _ _ hm hn
  · intro b hb
    rw [sample_eq hp (ht b hb) (hd b hb),loss_eq]
    exact hl b hb
  · intro b hb
    rw [sample_eq hp (ht b hb) (hd b hb),loss_eq]
    exact hr b hb

end Erdos195.Mirror
