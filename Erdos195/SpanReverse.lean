import Erdos195.SpanRapid

/-! # Reversing the finite strip in space and time -/

namespace Erdos195.Span
open Finset

def mirror (m n x : ℤ) := (n+1)*m-1-x

def reverse (p : Clock) (m n : ℤ) : Clock := fun x => -p (mirror m n x)

variable {m n x y d t i j : ℤ} {p : Clock}

@[simp] theorem mirror_twice (m n x : ℤ) : mirror m n (mirror m n x) = x := by unfold mirror; omega

theorem mirror_mod (m n : ℤ) (h : x%d = y%d) : mirror m n x%d = mirror m n y%d :=
  (Int.ModEq.refl (n := d) ((n+1)*m-1)).sub (show x ≡ y [ZMOD d] from h)

theorem Inside.flip (h : Inside m n x) : Inside m n (mirror m n x) := by
  unfold Inside mirror at *; omega

theorem Close.flip {s : ℤ} (h : Close m n s x) :
    Close m n ((n+1)*m-s-64*m) (mirror m n x) := by
  obtain ⟨hl,ha,hb⟩ := h
  exact ⟨hl.flip,by unfold mirror; omega,by unfold mirror; omega⟩

theorem Board.reverse (w : Board p m n) : Board (Span.reverse p m n) m n where
  width := w.width
  len := w.len
  inj := by
    intro x y he
    unfold Span.reverse at he
    have := w.inj (neg_injective he)
    unfold mirror at this; omega
  free := by
    intro a b c e ha hb hc he h₁ h₂ hr hs ht
    unfold Span.reverse at hr hs ht
    exact w.free he.flip hc.flip hb.flip ha.flip (by unfold mirror; omega)
      (by unfold mirror; omega) (by omega) (by omega) (by omega)
  glide := by
    intro d x y u v s hd hx hy hu hv h₁ h₂ h₃ h₄ hn h
    have hne : mirror m n y%d ≠ mirror m n x%d := by
      intro he
      have := mirror_mod m n he
      simp only [mirror_twice] at this
      exact hn this.symm
    unfold Span.reverse at h ⊢
    exact neg_lt_neg (w.glide hd hy.flip hx.flip hv.flip hu.flip
      (by unfold mirror; omega) (by unfold mirror; omega)
      (mirror_mod _ _ h₄) (mirror_mod _ _ h₃) hne (neg_lt_neg_iff.mp h))

theorem mirror_row (m n i x : ℤ) :
    mirror m n (i*m+x) = (n-i)*m+(m-1-x) := by unfold mirror; ring

theorem mem_flip (hx : x ∈ row m) :
    x ∈ early (reverse p m n) m i (1-t) ↔ m-1-x ∉ early p m (n-i) t := by
  have hh : m-1-x ∈ row m := by rw [mem_row] at *; omega
  rw [mem_early,and_iff_right hx,mem_new hh]
  unfold reverse; rw [mirror_row]; omega

theorem reverse_count (hm : 0 < m) (p : Clock) (n i t : ℤ) :
    wt (early (reverse p m n) m i (1-t)) = m - wt (early p m (n-i) t) := by
  have h : wt (early (reverse p m n) m i (1-t)) =
      wt (row m \ early p m (n-i) t) := by
    apply congrArg Nat.cast
    refine card_bij (fun x _ => m-1-x) ?_ (fun _ _ _ _ e => by omega) ?_
    · intro x hx
      have hr := early_sub _ _ _ _ hx
      exact mem_sdiff.mpr ⟨by rw [mem_row] at *;omega,(mem_flip hr).mp hx⟩
    · intro y hy
      obtain ⟨hr,ht⟩ := mem_sdiff.mp hy
      have hu : m-1-y ∈ row m := by rw [mem_row] at *; omega
      exact ⟨_,(mem_flip hu).mpr (by rwa [sub_sub_cancel]),by omega⟩
  rw [h,wt_diff (early_sub _ _ _ _),wt_row hm.le]

theorem reverse_gain (p : Clock) (m n i j t : ℤ) :
    gain (reverse p m n) m i j (1-t) ≤ gain p m (n-j) (n-i) t := by
  refine wt_map (f := fun x => m-1-x) (by intro a b e; change m-1-a = m-1-b at e; omega) ?_
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
  have he := early_sub _ _ _ _ h₁
  exact mem_sdiff.mpr ⟨not_not.mp (fun h => h₂ ((mem_flip he).mpr h)),(mem_flip he).mp h₁⟩

theorem Arch.rev {g : ℤ → Prop} (w : Arch p m n g) :
    Arch (Span.reverse p m n) m n (fun i => g (n-i)) where
  width := w.width
  len := w.len
  inj := by
    intro x y he
    unfold Span.reverse at he
    have := w.inj (neg_injective he)
    unfold mirror at this; omega
  free := by
    intro a b c e ha hb hc he h₁ h₂ hr hs ht
    unfold Span.reverse at hr hs ht
    exact w.free he.flip hc.flip hb.flip ha.flip (by unfold mirror; omega)
      (by unfold mirror; omega) (by omega) (by omega) (by omega)
  glide := by
    intro d x y u v i s hi ha hb hd hl hx hy hu hv h₁ h₂ h₃ h₄ hn h
    have hne : mirror m n y%d ≠ mirror m n x%d := by
      intro he
      have := mirror_mod m n he
      simp only [mirror_twice] at this
      exact hn this.symm
    unfold Span.reverse at h ⊢
    exact neg_lt_neg (w.glide hi (by rw [sub_mul,add_mul,one_mul];omega)
      (by rw [sub_mul,add_mul,one_mul];omega) hd hl hy.flip hx.flip hv.flip hu.flip
      (by unfold mirror; omega) (by unfold mirror; omega)
      (mirror_mod _ _ h₄) (mirror_mod _ _ h₃) hne (neg_lt_neg_iff.mp h))


theorem Charts.rev {g : ℤ → Prop} {s precision : ℤ} (w : Charts p m n t s g precision)
    (hm : 0 < m) (hw : m = 4096*s) :
    Charts (reverse p m n) m n (1-t) s (fun i => g (n-i)) precision := by
  intro b hb hb'
  obtain ⟨i,u,v⟩ := w (4096-b) (by omega) (by omega)
  have := v.lo
  have := v.hi
  refine ⟨n-i,1-u,by omega,by omega,by simpa only [sub_sub_cancel] using v.good,?_,?_,?_⟩
  · rw [reverse_count hm,sub_sub_cancel,v.count,sub_mul];omega
  · rw [reverse_count hm,sub_sub_cancel,
      show m-wt (early p m i t)-b*s = -(wt (early p m i t)-(4096-b)*s) by rw [sub_mul];omega,
      abs_neg]
    exact v.near
  intro d l hd hl he ha x hx y hy
  obtain ⟨hy',hy''⟩ := mem_cell.mp hy
  have hx' := early_sub _ _ _ _ hx
  have h₀ := (mem_flip hx').mp hx
  rw [sub_sub_cancel] at h₀
  apply (mem_flip hy').mpr
  rw [sub_sub_cancel]
  intro hyn
  have hb₀ : l ∣ 4096-b := Int.dvd_sub ⟨d,by rw [mul_comm,he]⟩ ha
  apply h₀
  apply v.whole hd hl he hb₀ _ hyn
  exact mem_cell.mpr ⟨by rw [mem_row] at *;omega,
    (Int.ModEq.refl (n := d) (m-1)).sub (show x ≡ y [ZMOD d] from hy''.symm)⟩

end Erdos195.Span
