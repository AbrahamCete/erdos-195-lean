import Erdos195.EventStripe

/-!
# Distribution of multiplicities

At height s the rectangular estimate bounds the number of distinct
magnitudes occurring more than s times. Sum over dyadic height bands
to bound the actual number of events in those fibres.
-/

open Finset

namespace Erdos195.Event

variable {p : Ranking} {W H E : Finset ℤ} {σ x : ℤ} {g : ℤ → ℤ} {s N : ℕ}

def heavy (H : Finset ℤ) (g : ℤ → ℤ) (s : ℕ) : Finset ℤ :=
  H.filter fun a => s < #(fibre H g (g a))

theorem mem_heavy {a : ℤ} : a ∈ heavy H g s ↔ a ∈ H ∧ s < #(fibre H g (g a)) :=
  mem_filter

theorem Moves.distribution (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hs : σ ≠ 0) (hg : ∀ z ∈ H, 0 < g z)
    (hx : x ∈ W) (he : ∀ z ∈ H, p x < p z) (hend : ∀ y ∈ E, σ*y ≤ σ*x)
    (s : ℕ) :
    #((heavy H g s).image g) * s^2 ≤ 4096 * #(W \ E) := by
  let V := (heavy H g s).image g
  rcases V.eq_empty_or_nonempty with h0 | h0
  · change #V * _ ≤ _
    simp [h0]
  obtain ⟨u,hu,hu'⟩ := exists_max_image V id h0
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  have hh := h.rectangle hp h4 hs hg hx he hend (mem_heavy.mp ha).2
    (image_mono g (filter_subset _ H)) (V := V) hu'
  calc
    #V*s^2 ≤ #V*((s^2/4096+1)*4096) := Nat.mul_le_mul_left _ (by omega)
    _ = 4096*(#V*(s^2/4096+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hh

private theorem double_band (H : Finset ℤ) (g : ℤ → ℤ) (s : ℕ) :
    #(heavy H g s) ≤ #((heavy H g s).image g)*(2*s) + #(heavy H g (2*s)) := by
  let A := heavy H g s
  let B := heavy H g (2*s)
  let F (v : ℤ) := fibre (A \ B) g v
  have cov (a : ℤ) (ha : a ∈ A \ B) : ∃ v ∈ A.image g, a ∈ F v :=
    ⟨g a,mem_image_of_mem g (mem_sdiff.mp ha).1,mem_fibre.mpr ⟨ha,rfl⟩⟩
  have count (v : ℤ) (_ : v ∈ A.image g) : 1*#(F v) ≤ 2*s := by
    rw [one_mul]
    rcases (F v).eq_empty_or_nonempty with h0 | ⟨a,ha⟩
    · simp [h0]
    obtain ⟨ha0,rfl⟩ := mem_fibre.mp ha
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ha0
    have hu : #(fibre H g (g a)) ≤ 2*s :=
      le_of_not_gt fun h' => h2 (mem_heavy.mpr ⟨(mem_heavy.mp h1).1,h'⟩)
    have sub : A \ B ⊆ H := sdiff_subset.trans (filter_subset _ _)
    exact (card_le_card (filter_subset_filter _ sub)).trans hu
  have h := Runs.union_price F cov count
  rw [one_mul] at h
  have sub : B ⊆ A := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_heavy.mp ha
    exact mem_heavy.mpr ⟨ha,by omega⟩
  exact (card_sdiff_add_card_eq_card sub).symm.le.trans (Nat.add_le_add_right h _)

theorem tail
    (hd : ∀ s, #((heavy H g s).image g)*s^2 ≤ 4096*N) (hs : 0 < s) :
    s*#(heavy H g s) ≤ 16384*N := by
  suffices hh : ∀ n : ℕ, ∀ s : ℕ, #H ≤ n+s → 0 < s →
      s*#(heavy H g s) ≤ 16384*N from hh (#H) s (by omega) hs
  intro n
  induction n with
  | zero =>
    intro t ht _
    have h0 : heavy H g t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have := (mem_heavy.mp ha).2
      have : #(fibre H g (g a)) ≤ #H := card_filter_le _ _
      omega
    simp [h0]
  | succ n ih =>
    intro t ht hh
    have hi := ih (2*t) (by omega) (by omega)
    have hx := Nat.mul_le_mul_left t (double_band H g t)
    nlinarith only [hi,hx,hd t]

/-- At most 62 t² events can copy a single extreme point into at most
t³ new positions. The inequality is uniform in the old seed. -/
theorem Moves.cube (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hs : σ ≠ 0) (hg : ∀ z ∈ H, 0 < g z)
    (hx : x ∈ W) (he : ∀ z ∈ H, p x < p z) (hend : ∀ y ∈ E, σ*y ≤ σ*x)
    {t : ℕ} (ht : 0 < t) (hn : #(W \ E) ≤ t^3) :
    #H ≤ 62*t^2 := by
  let s := 1024*t
  let A := heavy H g s
  have hhi : #A ≤ 16*t^2 := by
    have hh := tail (h.distribution hp h4 hs hg hx he hend)
      (by unfold s; omega : 0 < s)
    apply Nat.le_of_mul_le_mul_left _ (by unfold s; omega : 0 < s)
    have hh' : s*#A ≤ 16384*t^3 := hh.trans (Nat.mul_le_mul_left _ hn)
    exact hh'.trans (by unfold s; exact le_of_eq (by ring))
  have sub : H \ A ⊆ H := sdiff_subset
  have hg' := fun a (ha : a ∈ H \ A) => hg a (sub ha)
  have hlo : #(H \ A) ≤ 46*t^2 := by
    have hm (v : ℤ) (hv : v ∈ (H \ A).image g) :
        #((H \ A).filter fun z => g z = v) ≤ s := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      have hu : #(fibre H g (g a)) ≤ s := le_of_not_gt fun hh =>
        (mem_sdiff.mp ha).2 (mem_heavy.mpr ⟨sub ha,hh⟩)
      exact (card_le_card (filter_subset_filter _ sub)).trans hu
    have hh := square hg' hm
    have hh' := (h.restrict sub).pay hp hs hg' hx (fun z hz => he z (sub hz)) hend
    have hx' := hh.trans (Nat.mul_le_mul_left _ (hh'.trans (Nat.add_le_add_right hn 1)))
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    unfold s at hx'
    nlinarith only [hx', Nat.zero_le (t^4)]
  have heq := card_sdiff_add_card_eq_card (show A ⊆ H from filter_subset _ _)
  omega

end Erdos195.Event
