import Erdos195.MirrorTones

/-!
# Two-colour reference sets

For fixed doubled-centre label r, palette entry a selects the residues
a and r−a, a reflection-invariant set. Every point belongs to at most
two such selections, even if a residue is fixed by the reflection.
-/

open Finset

namespace Erdos195.Mirror

def Selects (d r a y : ℤ) := y%d = a ∨ (r-y)%d = a

instance (d r a y : ℤ) : Decidable (Selects d r a y) := by
  unfold Selects
  infer_instance

def band (S : Finset ℤ) (d r a : ℤ) := S.filter (Selects d r a)

variable {p : Ranking} {S T E W : Finset ℤ} {d r b a y : ℤ} {m k : ℕ}

theorem mem_band : y ∈ band S d r a ↔ y ∈ S ∧ Selects d r a y := mem_filter

theorem band_seed (ha : a ∈ palette E d) (r : ℤ) : (band E d r a).Nonempty := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  exact ⟨x,mem_band.mpr ⟨hx,Or.inl rfl⟩⟩

theorem band_gap (W E : Finset ℤ) (d r a : ℤ) :
    band W d r a \ band E d r a = band (W \ E) d r a := by
  ext x
  simp only [mem_sdiff,mem_band]
  tauto

theorem band_earlier (he : E ⊆ earlier p W b) (d r a : ℤ) :
    band E d r a ⊆ earlier p (band W d r a) b := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_band.mp hx
  obtain ⟨h1,h2⟩ := mem_earlier.mp (he hx)
  exact mem_earlier.mpr ⟨mem_band.mpr ⟨h1,hx'⟩,h2⟩

theorem band_intact (hr : (2*b)%d = r)
    (h : band (loss (earlier p W b) b) d r a = ∅) :
    loss (earlier p (band W d r a) b) b = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hn⟩ := mem_loss.mp hx
  obtain ⟨hx,ht⟩ := mem_earlier.mp hx
  obtain ⟨hx,hx'⟩ := mem_band.mp hx
  have hh : 2*b-x ∈ earlier p W b := by
    by_contra hf
    have hg : x ∈ band (loss (earlier p W b) b) d r a := mem_band.mpr
      ⟨mem_loss.mpr ⟨mem_earlier.mpr ⟨hx,ht⟩,hf⟩,hx'⟩
    rw [h] at hg
    exact notMem_empty _ hg
  have hr' : Selects d r a (2*b-x) := by
    unfold Selects
    rw [reflected hr,from_tone hr]
    exact Or.symm hx'
  obtain ⟨hh1,hh2⟩ := mem_earlier.mp hh
  exact hn (mem_earlier.mpr ⟨mem_band.mpr ⟨hh1,hr'⟩,hh2⟩)

theorem band_load (h : ∀ a ∈ T, m ≤ #(band S d r a)) :
    #T*m ≤ #S*2 := by
  apply double_count (Selects d r) h
  intro x _
  have sub : T.filter (fun a => Selects d r a x) ⊆ {x%d,(r-x)%d} := by
    intro a ha
    obtain ⟨_,h'⟩ := mem_filter.mp ha
    simp only [mem_insert,mem_singleton]
    exact h'.imp Eq.symm Eq.symm
  have := (card_le_card sub).trans (card_insert_le _ _)
  rwa [card_singleton] at this

theorem good_bands_at {q : ℕ} (hq : 0 < q) (T : Finset ℤ) (d r : ℤ) (ht : 8*m ≤ #T)
    (hw : #S ≤ m*q) (hl : #E ≤ m) :
    #T ≤ 2*#(T.filter fun a => #(band S d r a) ≤ q ∧ band E d r a = ∅) := by
  let L := T.filter fun a => #(band S d r a) > q
  let H := T.filter fun a => band E d r a ≠ ∅
  let G := T.filter fun a => #(band S d r a) ≤ q ∧ band E d r a = ∅
  have hL : #L ≤ 2*m := by
    have hb := band_load (T := L) (S := S) (d := d) (r := r) (m := q)
      (fun a ha => (mem_filter.mp ha).2.le)
    apply Nat.le_of_mul_le_mul_right _ hq
    nlinarith only [hb,hw]
  have hH : #H ≤ 2*m := by
    have hb := band_load (T := H) (S := E) (d := d) (r := r) (m := 1)
      (fun a ha => card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_filter.mp ha).2))
    omega
  have sub : T ⊆ G ∪ L ∪ H := by
    intro a ha
    by_cases h : band E d r a = ∅
    · apply mem_union_left
      rcases le_or_gt #(band S d r a) (q) with hh | hh
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,hh,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ha,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le G L
  change #T ≤ 2*#G
  omega

theorem good_bands (T : Finset ℤ) (d r : ℤ) (ht : 8*m ≤ #T)
    (hw : #S ≤ m*9^k) (hl : #E ≤ m) :
    #T ≤ 2*#(T.filter fun a => #(band S d r a) ≤ 9^k ∧ band E d r a = ∅) :=
  good_bands_at (by positivity) T d r ht hw hl

end Erdos195.Mirror
