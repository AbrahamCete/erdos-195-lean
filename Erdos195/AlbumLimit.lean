import Erdos195.AlbumFill
import Mathlib.Order.OrderIsoNat

/-! # From nested finite words to a permutation with a prescribed signal -/

namespace Erdos195.Album

variable {s : Signal} {p q : ℕ → ℕ}

def Stable (s : Signal) (p : ℕ → ℕ) :=
  ∀ N : ℕ, ∃ w, Tree s w ∧ Full w N ∧ ∀ x, w.has x → w.time x = p x

private def Stage (s : Signal) (n : ℕ) :=
  {w : Word // Tree s w ∧ Full w (n+1)}

private theorem advance (n : ℕ) (u : Stage s n) :
    ∃ v : Stage s (n+1), Ext u.val v.val := by
  obtain ⟨v,hv,he,hc⟩ := u.property.1.rich (n+1+1)
  exact ⟨⟨v,hv,hc⟩,he⟩

private noncomputable def stages (s : Signal) (n : ℕ) : Stage s n :=
  Nat.rec (motive := Stage s)
    ⟨atom,.single (fun _ => Iff.rfl),fun x hx => (show x = 0 by change x < 0+1 at hx; omega)⟩
    (fun n u => (advance n u).choose) n

private theorem chain (s : Signal) {m n : ℕ} (hm : m ≤ n) :
    Ext (stages s m).val (stages s n).val := by
  induction n, hm using Nat.le_induction with
  | base => exact Ext.refl _
  | succ n _ ih => exact ih.trans (advance n (stages s n)).choose_spec

theorem limit (s : Signal) : ∃ p, Stable s p ∧ p 0 = 0 := by
  let p := fun x => (stages s x).val.time x
  refine ⟨p,fun n => ⟨_,(stages s n).property.1,
    fun x hx => (stages s n).property.2 x (by omega),fun x hx => ?_⟩,rfl⟩
  rcases le_total n x with hn|hn
  · exact ((chain s hn).same hx).symm
  exact (chain s hn).same ((stages s x).property.2 x (Nat.lt_succ_self x))

theorem Stable.injective (h : Stable s p) : Function.Injective p := by
  intro x y he
  obtain ⟨w,_,hw,hg⟩ := h (x+y+1)
  have hx := hw x (by omega)
  have hy := hw y (by omega)
  exact w.inj hx hy (by rw [hg x hx,hg y hy,he])

theorem Stable.next (h : Stable s p) :
    Stable s.next (fun x => p (2*x+s.head)) := by
  intro n
  obtain ⟨w,ht,hw,hg⟩ := h (2*n+2)
  have hj : s.head ≤ 1 := s.bit 0
  refine ⟨w.pull s.head,?_,fun x hx => hw _ (by omega),fun x hx => hg _ hx⟩
  cases ht with
  | single e => have := (e 1).mp (hw 1 (by omega)); omega
  | fork _ f _ => exact f

theorem Stable.delay (h : Stable s p) (b : ℕ) (hb : b%2 ≠ s.head)
    (hn : 0 < b) (he : p s.head < p b) : p (b+1) < p b := by
  obtain ⟨w,ht,hw,hg⟩ := h (b+3)
  have hj : s.head ≤ 1 := s.bit 0
  have hm := hw b (by omega)
  rw [← hg b hm,← hg s.head (hw _ (by omega))] at he
  rcases ht.guard b hm hb with hq|hq
  · exact (lt_asymm he ((hq b le_rfl hb).2 s.head (hw _ (by omega)) (by omega))).elim
  rw [← hg (b+1) (hw _ (by omega)),← hg b hm]
  exact (hq (b+1) (by omega) (by omega)).2

theorem Stable.forward (h : Stable s p) (a t : ℕ) (ht : 0 < t) :
    p a < p (a+t) → p (a+t) < p (a+2*t) → p (a+2*t) < p (a+3*t) → False := by
  obtain ⟨w,hw,hc,he⟩ := h (a+3*t+1)
  have h₀ := hc a (by omega)
  have h₁ := hc (a+t) (by omega)
  have h₂ := hc (a+2*t) (by omega)
  have h₃ := hc (a+3*t) (by omega)
  have hh := hw.safe.2 a t ht h₀ h₁ h₂ h₃
  rwa [he _ h₀,he _ h₁,he _ h₂,he _ h₃] at hh

theorem Stable.backward (h : Stable s p) (a t : ℕ) (ht : 0 < t) :
    p (a+2*t) < p (a+t) → p (a+t) < p a → False := by
  obtain ⟨w,hw,hc,he⟩ := h (a+2*t+1)
  have h₀ := hc a (by omega)
  have h₁ := hc (a+t) (by omega)
  have h₂ := hc (a+2*t) (by omega)
  have hh := hw.safe.1 a t ht h₀ h₁ h₂
  rwa [he _ h₀,he _ h₁,he _ h₂] at hh

theorem Stable.relabel (h : Stable s p) (e : ∀ x y, p x < p y ↔ q x < q y) : Stable s q := by
  intro n
  obtain ⟨w,hw,hc,he⟩ := h n
  have hi : Function.Injective q := by
    intro x y eq
    apply h.injective
    by_contra hn
    rcases lt_or_gt_of_ne hn with ha|ha
    · exact (e x y).mp ha |>.ne <| eq
    exact (e y x).mp ha |>.ne <| eq.symm
  let v : Word := {
    has := w.has
    time := q
    height := w.height
    cap := (Finset.range (w.height+1)).sup q
    space := fun hx => w.space hx
    bound := fun hx => Finset.le_sup (f := q) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (w.space hx)))
    inj := fun _ _ he => hi he }
  refine ⟨v,hw.copy ⟨fun _ => Iff.rfl,?_⟩,hc,fun _ _ => rfl⟩
  intro x y hx hy
  rw [he x hx,he y hy]
  exact e x y

theorem permutation (s : Signal) : ∃ f : ℕ ≃ ℕ, Stable s f.symm ∧ f 0 = 0 := by
  obtain ⟨p,hp,hz⟩ := limit s
  have hi := hp.injective
  let : Infinite (Set.range p) := (Set.infinite_range_of_injective hi).to_subtype
  let g := Nat.Subtype.orderIsoOfNat (Set.range p)
  let e := Equiv.ofInjective p hi
  let f := g.toEquiv.trans e.symm
  have he (k : ℕ) : p (f k) = (g k).val :=
    congrArg Subtype.val (e.apply_symm_apply (g k))
  have hg (x y : ℕ) : p x < p y ↔ f.symm x < f.symm y := by
    conv_rhs => rw [← g.lt_iff_lt]
    change p x < p y ↔ (g (f.symm x)).val < (g (f.symm y)).val
    rw [← he,← he,f.apply_symm_apply,f.apply_symm_apply]
  refine ⟨f,hp.relabel hg,?_⟩
  have ha : f.symm 0 = 0 := by
    by_contra hn
    have hh : f.symm (f 0) < f.symm 0 := by rw [f.symm_apply_apply]; omega
    have := (hg _ _).mpr hh
    omega
  simpa using congrArg f ha.symm

end Erdos195.Album
