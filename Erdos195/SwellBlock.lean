import Erdos195.SpanSlope

/-! # A row with locally separated residue classes

No bound is imposed on the order between different distant rows.
Regularity will only be needed on a relatively sparse set of samples.
-/

namespace Erdos195.Swell
open Span Finset

abbrev rad : ℤ := 1208925819614629174706176 -- 2^80 rows
abbrev unit : ℤ := 268435456 -- Q / 4096

def Room (m i x : ℤ) := i*m-128*m ≤ x ∧ x ≤ i*m+128*m

def Regular (p : Clock) (m i : ℤ) : Prop :=
  ∀ {d x y u v : ℤ}, Dy d → d ≤ Q → Room m i x → Room m i y → Room m i u → Room m i v →
    u%d = x%d → v%d = y%d → x%d ≠ y%d → p x < p y → p u < p v

def Partial (m d : ℤ) (A : Bits) (r : ℤ) :=
  (∃ x ∈ cell m d r, x ∈ A) ∧ (∃ y ∈ cell m d r, y ∉ A)

def Pure (m d : ℤ) (A : Bits) :=
  ∀ r r', Partial m d A r → Partial m d A r' → r%d = r'%d

variable {p : Clock} {m i t u d e x : ℤ} {A : Bits}

theorem in_room (hx : x ∈ row m) : Room m i (i*m+x) := by
  rw [mem_row] at hx
  unfold Room;omega

theorem Regular.pure (h : Regular p m i) (hd : Mesh m d) (hb : d ≤ Q) (t : ℤ) :
    Pure m d (early p m i t) := by
  rintro a b ⟨⟨x,hx,hx'⟩,u,hu,hu'⟩ ⟨⟨v,hv,hv'⟩,y,hy,hy'⟩
  obtain ⟨hx₁,hx₂⟩ := mem_cell.mp hx
  obtain ⟨hu₁,hu₂⟩ := mem_cell.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_cell.mp hv
  obtain ⟨hy₁,hy₂⟩ := mem_cell.mp hy
  by_contra hn
  have he := h hd.dy hb (in_room hx₁) (in_room hy₁) (in_room hu₁) (in_room hv₁)
    (by rw [offset hd.dv,offset hd.dv,hu₂,hx₂]) (by rw [offset hd.dv,offset hd.dv,hv₂,hy₂])
    (by rwa [offset hd.dv,offset hd.dv,hx₂,hy₂])
    (lt_of_lt_of_le (mem_early.mp hx').2 ((mem_new hy₁).mp hy'))
  exact not_lt.mpr ((mem_new hu₁).mp hu') (he.trans (mem_early.mp hv').2)

theorem Pure.all (g : Pure m d A) (s : A ⊆ row m) (hd : 0 < d) (he : 0 < e)
    (hm : m = d*e) (ha : e ∣ wt A) : Whole m d A := by
  by_cases h : ∃ a, Partial m d A a
  · obtain ⟨a,h⟩ := h
    apply Whole.fill_except s hd he hm ha (a := a)
    intro x hx hn y hy
    by_contra hg
    exact hn (g _ a ⟨⟨x,mem_cell.mpr ⟨s hx,rfl⟩,hx⟩,y,hy,hg⟩ h)
  intro x hx y hy
  by_contra hg
  exact h ⟨x,⟨x,mem_cell.mpr ⟨s hx,rfl⟩,hx⟩,y,hy,hg⟩

theorem pure_empty (m d : ℤ) : Pure m d ∅ := by
  rintro a b ⟨⟨x,_,hx⟩,_⟩
  simp at hx

theorem pure_full (m d : ℤ) : Pure m d (row m) := by
  rintro a b ⟨_,x,hx,hx'⟩
  exact False.elim (hx' (cell_sub _ _ _ hx))

end Erdos195.Swell
