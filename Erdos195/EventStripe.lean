import Erdos195.EventMove
import Erdos195.Shortcut

/-!
# Rectangles from repeated events

A repeated displacement of multiplicity r fills a long arithmetic walk.
For *every* event of magnitude v, we can shift such a walk by v, either
before or after the longer part of the r occurrences. Distinct v between
1 and the repeated magnitude give disjoint walks, even if they are
interleaved with those occurrences in a completely arbitrary order.
-/

open Finset

namespace Erdos195.Event

open Runs

variable {p : Ranking} {W H J E : Finset ℤ} {σ x d u t : ℤ} {g : ℤ → ℤ} {s : ℕ}

/-- Walk to the first gap, tracking the levels of the equal displacements. -/
theorem Moves.walk (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hd : d ≠ 0) (same : ∀ t ∈ H, σ*g t = d)
    (hx : x ∈ W) (he : ∀ t ∈ H, p x < p t) :
    ∃ n : ℕ, #H^2 ≤ 1024*n ∧ ∀ i : ℕ, i ≤ n → x+d*i ∈ W := by
  obtain ⟨e,he',n,_,hxn,reach⟩ := reaches hd hx
  have chain (i : ℕ) (hi : i ≤ n) : x+d*i ∈ W := by
    rw [hxn,show e-d*(n:ℤ)+d*i = e+d*((i:ℤ)-n) by ring]
    exact reach _ (by omega) (by omega)
  have hi : level p H x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht1,ht2⟩ := mem_past.mp ht
    exact (he t ht1).not_ge ht2
  have hf : #H ≤ level p H (x+d*n) := by
    rw [hxn,sub_add_cancel]
    apply card_le_card
    intro t ht
    refine mem_past.mpr ⟨ht,le_of_not_gt (fun hl => ?_)⟩
    have hh := (h t ht _ (mem_rim.mp he').1 hl).1
    rw [same t ht] at hh
    exact (mem_rim.mp he').2 hh
  have slow : Climb.Slow (level p H) W x d n :=
    ⟨fun i hi => h.unit hp same (chain i hi.le),chain⟩
  have hsq := slow.square (level_free h4)
  rw [hi,Nat.sub_zero] at hsq
  exact ⟨n,(Nat.pow_le_pow_left hf 2).trans hsq,chain⟩

theorem Moves.before (h : Moves p W H σ g) (ht : t ∈ H) (sub : J ⊆ H)
    (hb : ∀ z ∈ J, p z < p t) :
    Moves p (W.filter fun y => p y < p t) J σ g := by
  intro z hz y hy hlt
  obtain ⟨hy',hu⟩ := h z (sub hz) y (mem_filter.mp hy).1 hlt
  exact ⟨mem_filter.mpr ⟨hy',hu t ht (hb _ hz)⟩,fun a ha => hu a (sub ha)⟩

def fibre (H : Finset ℤ) (g : ℤ → ℤ) (u : ℤ) : Finset ℤ :=
  H.filter fun a => g a = u

theorem mem_fibre : t ∈ fibre H g u ↔ t ∈ H ∧ g t = u := mem_filter

private theorem pieces (hp : Function.Injective p) (J : Finset ℤ) (t : ℤ) :
    #J ≤ #(J.filter fun z => p z < p t) + #(J.filter fun z => p t < p z) + 1 := by
  let A := J.filter fun z => p z < p t
  let B := J.filter fun z => p t < p z
  have sub : J ⊆ insert t (A ∪ B) := by
    intro z hz
    rcases lt_trichotomy (p z) (p t) with ha | he | hb
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hz,ha⟩))
    · exact mem_insert.mpr (.inl (hp he))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hz,hb⟩))
  exact (card_le_card sub).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))

private theorem enough {a n : ℕ} (hm : s ≤ 2*a) (hs : a^2 ≤ 1024*n) :
    s^2/4096 ≤ n := by
  have : s^2 ≤ 4096*n := by nlinarith only [Nat.pow_le_pow_left hm 2,hs]
  omega

/-- A whole shifted strip, with a length independent of the chosen event t. -/
theorem Moves.stripe (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hd : σ*u ≠ 0)
    (hx : x ∈ W) (he : ∀ z ∈ H, p x < p z)
    (hm : s < #(fibre H g u)) (ht : t ∈ H) :
    ∀ i : ℕ, i ≤ s^2/4096 → x+σ*(g t+u*i) ∈ W := by
  let F := fibre H g u
  let A := F.filter fun z => p z < p t
  let B := F.filter fun z => p t < p z
  have ha : A ⊆ H := (filter_subset _ F).trans (filter_subset _ _)
  have hb : B ⊆ H := (filter_subset _ F).trans (filter_subset _ _)
  have hm' : s ≤ #A + #B := by
    have : #F ≤ #A + #B + 1 := pieces hp F t
    change s < #F at hm
    omega
  intro i hi
  by_cases hA : s ≤ 2*#A
  · have h' := h.before ht ha (fun _ hz => (mem_filter.mp hz).2)
    obtain ⟨n,hsq,hw⟩ := h'.walk hp (h4.sub (filter_subset _ _) ha) hd
      (fun z hz => by rw [(mem_fibre.mp (mem_filter.mp hz).1).2])
      (mem_filter.mpr ⟨hx,he _ ht⟩) (fun z hz => he z (ha hz))
    obtain ⟨hy,hl⟩ := mem_filter.mp (hw i (hi.trans (enough hA hsq)))
    rw [show x+σ*(g t+u*i) = x+σ*u*i+σ*g t by ring]
    exact (h t ht _ hy hl).1
  · obtain ⟨hy,hz⟩ := h t ht x hx (he t ht)
    obtain ⟨n,hsq,hw⟩ := (h.restrict hb).walk hp (h4.sub Subset.rfl hb) hd
      (fun z hv => by rw [(mem_fibre.mp (mem_filter.mp hv).1).2])
      hy (fun z hv => hz _ (hb hv) (mem_filter.mp hv).2)
    rw [show x+σ*(g t+u*i) = x+σ*g t+σ*u*i by ring]
    exact hw i (hi.trans (enough (by omega : s ≤ 2*#B) hsq))

/-- Multiplicity controls the number of smaller distinct displacements.
Only fresh points outside the old seed need to be counted. -/
theorem Moves.rectangle (h : Moves p W H σ g) (hp : Function.Injective p)
    (h4 : Valid p W H) (hs : σ ≠ 0) (hg : ∀ z ∈ H, 0 < g z)
    (hx : x ∈ W) (he : ∀ z ∈ H, p x < p z) (hend : ∀ y ∈ E, σ*y ≤ σ*x)
    (hm : s < #(fibre H g u)) {V : Finset ℤ}
    (hv : V ⊆ H.image g) (hu : ∀ v ∈ V, v ≤ u) :
    #V * (s^2/4096+1) ≤ #(W \ E) := by
  obtain ⟨a,ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hm)
  obtain ⟨ha0,rfl⟩ := mem_fibre.mp ha
  have hpos := hg a ha0
  have vpos (v : ℤ) (h' : v ∈ V) : 0 < v := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hv h')
    exact hg z hz
  rw [← card_range (s^2/4096+1), ← card_product]
  apply card_le_card_of_injOn (fun z : ℤ × ℕ => x+σ*(z.1+g a*z.2))
  · rintro ⟨v,i⟩ hvi
    obtain ⟨hv',hi⟩ := mem_product.mp hvi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hv hv')
    have hi' := mem_range.mp hi
    have hin := h.stripe hp h4 (mul_ne_zero hs hpos.ne') hx he hm ht i (by omega)
    refine mem_sdiff.mpr ⟨hin,?_⟩
    intro hh
    have ht' := hg t ht
    have ha' := mul_pos (mul_self_pos.mpr hs) (add_pos_of_pos_of_nonneg ht'
      (mul_nonneg hpos.le (Int.natCast_nonneg i)))
    have hh' : σ*(x+σ*(g t+g a*i)) ≤ σ*x := hend _ hh
    linarith
  · rintro ⟨v,i⟩ hvi ⟨w,j⟩ hwj heq
    have hv' : v ∈ V := (mem_product.mp hvi).1
    have hw' : w ∈ V := (mem_product.mp hwj).1
    have h1 := vpos v hv'
    have h2 := vpos w hw'
    have h3 := hu v hv'
    have h4' := hu w hw'
    have hh : v+g a*i = w+g a*j := mul_left_cancel₀ hs (add_left_cancel heq)
    have hmod := congrArg (fun z => (z-1)%g a) hh
    rw [show v+g a*i-1 = v-1+g a*i by ring,
        show w+g a*j-1 = w-1+g a*j by ring,
        Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (by omega : 0 ≤ v-1) (by omega : v-1 < g a),
        Int.emod_eq_of_lt (by omega : 0 ≤ w-1) (by omega : w-1 < g a)] at hmod
    obtain rfl : v = w := by omega
    obtain rfl : i = j := Int.ofNat_inj.mp (mul_left_cancel₀ hpos.ne' (add_left_cancel hh))
    rfl

end Erdos195.Event
