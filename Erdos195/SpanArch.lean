import Erdos195.SpanStep

/-! # The sampling requirements of the eight-pair obstruction

The two phases of the argument are independent. In the first, motion is
only needed near a designated set of sample rows and down to 12 bits.
In the second, the row used to read a mark need not attain the
corresponding count exactly at the principal threshold: a nearby count
and a second threshold on this very row suffice.
-/

namespace Erdos195.Span
open Finset

structure Arch (p : Clock) (m n : ℤ) (g : ℤ → Prop) : Prop where
  width : Dy m
  len : 0 ≤ n
  inj : Function.Injective p
  free : ∀ {a b c e}, Inside m n a → Inside m n b → Inside m n c → Inside m n e →
    a+c = 2*b → b+e = 2*c → p a < p b → p b < p c → p c < p e → False
  glide : ∀ {d x y u v i h}, g i → i*m-32*m ≤ h → h ≤ i*m-31*m →
    Mesh m d → d ≤ 4096 →
    Close m n h x → Close m n h y → Close m n h u → Close m n h v →
    u ≤ x → y ≤ v → u%d = x%d → v%d = y%d → x%d ≠ y%d →
    p x < p y → p u < p v

structure Seat (p : Clock) (m n t s : ℤ) (g : ℤ → Prop) (b i u : ℤ) (precision : ℤ := 16) : Prop where
  lo : 0 ≤ i
  hi : i ≤ n
  good : g i
  count : wt (early p m i u) = b*s
  near : precision*|wt (early p m i t) - b*s| < s
  whole : ∀ {d l : ℤ}, Dy d → 0 < l → d*l = 4096 → l ∣ b → Whole m d (early p m i u)

def Charts (p : Clock) (m n t s : ℤ) (g : ℤ → Prop) (precision : ℤ := 16) : Prop :=
  ∀ b : ℤ, 0 ≤ b → b ≤ 4096 → ∃ i u, Seat p m n t s g b i u precision

variable {p : Clock} {m n t s b i : ℤ}

theorem Arch.pos {g : ℤ → Prop} (w : Arch p m n g) : 0 < m := w.width.pos

theorem Board.arch (w : Board p m n) : Arch p m n (fun _ => True) :=
  ⟨w.width,w.len,w.inj,w.free,fun _ _ _ hd _ => w.glide hd⟩

private theorem Board.attain (w : Board p m n) (hw : m = 4096*s) (hs : 0 < s)
    (ft : wt (early p m 0 t) = 0) (lt : wt (early p m n t) = m)
    (hb : 0 ≤ b) (hb' : b ≤ 4096) :
    ∃ i, 0 ≤ i ∧ i ≤ n ∧ wt (early p m i t) = b*s ∧
      (i = 0 ∨ wt (early p m (i-1) t) < wt (early p m i t)) := by
  let A := (Icc 0 n).filter fun i => b*s ≤ wt (early p m i t)
  have last : wt (early p m n t) = m := lt
  have ha : n ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨w.len,le_rfl⟩,
    by rw [last,hw]; exact mul_le_mul_of_nonneg_right hb' hs.le⟩
  obtain ⟨i,hi,h⟩ := A.exists_min_image id ⟨_,ha⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := mem_Icc.mp h₁
  by_cases hz : i = 0
  · subst i
    have := mul_nonneg hb hs.le
    have : wt (early p m 0 t) = 0 := ft
    exact ⟨_,hl,hu,by omega,.inl rfl⟩
  have hh : wt (early p m (i-1) t) < b*s := by
    by_contra! h'
    have hh : i ≤ i-1 := h _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h'⟩)
    omega
  have hg := w.unit (i := i-1) (by omega) (by omega) t
  rw [sub_add_cancel] at hg
  change wt (early p m i t) ≤ wt (early p m (i-1) t) + 1 at hg
  exact ⟨_,hl,hu,by omega,.inr (by omega)⟩

theorem Board.charts (w : Board p m n) (hw : m = 4096*s) (hs : 0 < s)
    (ft : wt (early p m 0 t) = 0) (lt : wt (early p m n t) = m) :
    ∀ precision : ℤ, Charts p m n t s (fun _ => True) precision := by
  intro precision b hb hb'
  obtain ⟨i,hi,hu,he,hj⟩ := w.attain hw hs ft lt hb hb'
  refine ⟨i,t,hi,hu,trivial,he,by simpa only [he,sub_self,abs_zero,mul_zero],?_⟩
  intro d l hd hl hr ha
  have hm : m = d*(l*s) := by rw [← mul_assoc,hr,hw]
  rcases hj with h|h
  · rw [h,wt_zero (A := early p m 0 t) ft.le]
    intro x hx; simp at hx
  have h₀ : i ≠ 0 := by
    rintro rfl
    have := wt_nonneg (early p m (0-1) t)
    omega
  have hg : l*s ∣ wt (early p m i t) := by rw [he];exact mul_dvd_mul_right ha _
  convert w.whole (t := t) (i := i-1) ⟨hd,⟨_,hm⟩⟩ (mul_pos hl hs)
    hm (by omega) (by omega) (by rw [sub_add_cancel]; exact h)
    (by rw [sub_add_cancel]; exact hg) using 1
  rw [sub_add_cancel]

end Erdos195.Span
