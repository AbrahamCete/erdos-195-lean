import Erdos195.Prefix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-! # Finite populations, outliers, and quantiles -/

namespace Erdos195.Torrent

open Finset

def Many (n : ℕ) (Q : ℤ → Prop) : Prop :=
  ∃ A : Finset ℤ, n ≤ A.card ∧ ∀ x ∈ A, Q x

def Few (n : ℕ) (Q : ℤ → Prop) : Prop := ¬ Many (n+1) Q

variable {Q R S : ℤ → Prop} {n m k : ℕ}

theorem Many.take (h : Many n Q) (hm : m ≤ n) :
    ∃ A : Finset ℤ, A.card = m ∧ ∀ x ∈ A, Q x := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (hm.trans ha)
  exact ⟨B,hb,fun x hx => hA x (hB hx)⟩

theorem Many.sample (h : Many n Q) (hn : 0 < n) : ∃ x, Q x := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (hn.trans_le ha)
  exact ⟨x,hA x hx⟩

theorem Many.weaken (h : Many n Q) (hm : m ≤ n) : Many m Q := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨A,hm.trans ha,hA⟩

theorem Many.mono (h : Many n Q) (f : ∀ x, Q x → R x) : Many n R := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨A,ha,fun x hx => f x (hA x hx)⟩

theorem Few.mono (h : Few n Q) (f : ∀ x, R x → Q x) : Few n R :=
  fun h' => h (h'.mono f)

theorem Few.bound (h : Few n Q) (A : Finset ℤ) (hA : ∀ x ∈ A, Q x) :
    A.card ≤ n := le_of_not_gt (fun hm => h ⟨A,hm,hA⟩)

theorem Many.map (h : Many n Q) (u : ℤ → ℤ)
    (hu : ∀ x y, Q x → Q y → u x = u y → x = y)
    (f : ∀ x, Q x → R (u x)) : Many n R := by
  obtain ⟨A,ha,hA⟩ := h
  have hi : Set.InjOn u ↑A := fun x hx y hy => hu x y (hA x hx) (hA y hy)
  refine ⟨A.image u,by rwa [card_image_of_injOn hi],?_⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact f x (hA x hx)

theorem Many.combine (h : Many n Q) (h' : Many m R)
    (hd : ∀ x, Q x → R x → False) (hq : ∀ x, Q x → S x) (hr : ∀ x, R x → S x) :
    Many (n+m) S := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := h'
  have dd : Disjoint A B := disjoint_left.mpr (fun x hx hy => hd x (hA x hx) (hB x hy))
  refine ⟨A ∪ B,by rw [card_union_of_disjoint dd]; omega,?_⟩
  intro z hz
  exact (mem_union.mp hz).elim (fun ha => hq z (hA z ha)) (fun hb => hr z (hB z hb))

theorem Many.either (h : Many n Q) (hk : k+m ≤ n)
    (f : ∀ x, Q x → R x ∨ S x) : Many k R ∨ Many m S := by
  classical
  obtain ⟨A,ha,hA⟩ := h
  have := card_filter_add_card_filter_not (s := A) R
  by_cases hr : k ≤ #(A.filter R)
  · exact .inl ⟨_,hr,fun _ hx => (mem_filter.mp hx).2⟩
  · refine .inr ⟨A.filter fun x => ¬ R x,by omega,?_⟩
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    exact (f x (hA x hx)).resolve_left hn

theorem Many.drop (h : Many n Q) (hr : Few k R) (hm : k+m ≤ n)
    (f : ∀ x, Q x → ¬ R x → S x) : Many m S := by
  classical
  obtain ⟨A,ha,hA⟩ := h
  have := card_filter_add_card_filter_not (s := A) R
  have := hr.bound (A.filter R) (fun _ hx => (mem_filter.mp hx).2)
  refine ⟨A.filter fun x => ¬ R x,by omega,?_⟩
  intro x hx
  exact f x (hA x (mem_filter.mp hx).1) (mem_filter.mp hx).2

theorem Few.preimage (h : Few n Q) (u : ℤ → ℤ) (hu : Function.Injective u) :
    Few n (fun x => Q (u x)) :=
  fun h' => h (h'.map u (fun _ _ _ _ he => hu he) (fun _ hx => hx))

theorem Many.slice (h : Many n Q) (hm : 32*m ≤ n) (hp : 0 < m) :
    ∃ r : ℤ, Many m (fun x => Q x ∧ x%32 = r%32) := by
  classical
  obtain ⟨A,ha,hA⟩ := h
  let T := range 32
  let u (x : ℤ) := (x%32).toNat
  have he : Set.MapsTo u ↑A ↑T := fun x _ => mem_range.mpr (by unfold u; omega)
  by_contra! h
  have hc : ∀ r ∈ T, #{x ∈ A | u x = r} ≤ m-1 := by
    intro r _
    by_contra! hn
    refine h r ⟨A.filter (fun x => u x = r),by omega,?_⟩
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact ⟨hA x hx,by unfold u at hh; omega⟩
  have hb := sum_le_sum hc
  rw [← card_eq_sum_card_fiberwise he,sum_const,smul_eq_mul] at hb
  unfold T at hb
  rw [card_range] at hb
  omega

/-- Separate two disjoint batches by their integer values. -/
theorem Many.split (h : Many n Q) (hm : k+m ≤ n) (hp : 0 < k) :
    ∃ c : ℤ, Many k (fun x => Q x ∧ x ≤ c) ∧ Many m (fun x => Q x ∧ c < x) := by
  obtain ⟨A,ha,hA⟩ := h.take hm
  let w := A.orderEmbOfFin ha
  let i : Fin (k+m) := ⟨k-1,by omega⟩
  let u : Fin k → ℤ := fun t => w ⟨t,by omega⟩
  let v : Fin m → ℤ := fun t => w ⟨k+t,by omega⟩
  have hu : Function.Injective u := by
    intro x y he
    have h' := congrArg Fin.val (w.injective he)
    exact Fin.ext h'
  have hv : Function.Injective v := by
    intro x y he
    have := congrArg Fin.val (w.injective he)
    simp only [Nat.add_right_inj] at this
    exact Fin.ext this
  refine ⟨w i,⟨univ.image u,by rw [card_image_of_injective _ hu,card_fin],?_⟩,
    ⟨univ.image v,by rw [card_image_of_injective _ hv,card_fin],?_⟩⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨hA _ (A.orderEmbOfFin_mem ha _),w.monotone (by
      change j.val ≤ k-1
      omega)⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨hA _ (A.orderEmbOfFin_mem ha _),w.strictMono (by
      change k-1 < k+j.val
      omega)⟩

/-- Upper quantile: plentiful at the threshold, few strictly above. -/
theorem Many.peak {u : ℤ → ℕ} (h : Many n (fun x => Q x ∧ k ≤ u x))
    (hf : {x | Q x}.Finite) (hu : 0 < n) :
    ∃ L ≥ k, Many n (fun x => Q x ∧ L ≤ u x) ∧ Few n (fun x => Q x ∧ L < u x) := by
  classical
  have ex : ∃ L, Few n (fun x => Q x ∧ L < u x) := by
    refine ⟨hf.toFinset.sup u,?_⟩
    intro hh
    obtain ⟨x,hx,he⟩ := hh.sample (by omega)
    exact he.not_ge (le_sup (f := u) (hf.mem_toFinset.mpr hx))
  let L := Nat.find ex
  have hl : Few n (fun x => Q x ∧ L < u x) := Nat.find_spec ex
  rcases le_total L k with hle | hle
  · exact ⟨k,le_rfl,h,hl.mono (by intro x hx; exact ⟨hx.1,by omega⟩)⟩
  · refine ⟨L,hle,?_,hl⟩
    by_cases he : L = 0
    · exact h.mono (fun _ hx => ⟨hx.1,by omega⟩)
    have h' : ¬ Few n (fun x => Q x ∧ L-1 < u x) :=
      Nat.find_min ex (show L-1 < Nat.find ex by change L-1 < L; omega)
    exact ((not_not.mp h').weaken (Nat.le_succ n)).mono (fun _ hx => ⟨hx.1,by omega⟩)

end Erdos195.Torrent
