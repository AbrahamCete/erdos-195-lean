import Erdos195.EscapeMass
import Erdos195.LaneMinimum

/-!
# Ordinary accumulation points of linear contacts force inward triples

An ordinary point is a 2-adic limit represented by a nonnegative integer.
One such point, even with no other limit points, is already enough.
-/

namespace Erdos195

namespace Escape

def Accumulates (p : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, ∀ T : ℕ, ∃ x : ℕ, T ≤ x ∧ x%2^k = a%2^k ∧ p x ≤ D*x

theorem Forward.shift {p : ℕ → ℕ} (h : Forward p) (a : ℕ) :
    Forward (fun i => p (a+i)) := by
  intro b t ht
  simpa only [add_assoc] using h (a+b) t ht

theorem Accumulates.visits {p : ℕ → ℕ} {a : ℕ} (h : Accumulates p a) {q : Ranking}
    (e : ∀ i : ℕ, q i = 2*p (a+i)) : Lane.Visits q := by
  intro k
  obtain ⟨D,hD⟩ := h k
  refine ⟨2*D*(a+2^k),fun T => ?_⟩
  let L := T.toNat+1
  obtain ⟨x,hx,he,hp⟩ := hD (a+2^k*L)
  have hl : a ≤ x := by omega
  have hd : 2^k ∣ x-a := Nat.dvd_of_mod_eq_zero (by
    rw [Nat.sub_mod_eq_zero_of_mod_eq he])
  obtain ⟨y,hy⟩ := hd
  have hw : x = a+2^k*y := by omega
  have hn := Nat.le_of_mul_le_mul_left (show 2^k*L ≤ 2^k*y by omega) (by positivity)
  have hb : x ≤ (a+2^k)*y := by
    have := Nat.le_mul_of_pos_right a (show 0 < y by unfold L at hn; omega)
    rw [add_mul]
    omega
  refine ⟨y,by unfold L at hn; omega,?_⟩
  rw [← show (↑(2^k*y):ℤ) = 2^k*y by push_cast; rfl,e,← hw]
  have hu := Nat.mul_le_mul_left (2*D) hb
  rw [← mul_assoc] at hu
  exact_mod_cast (show 2*p x ≤ 2*D*(a+2^k)*y from
    (by rw [mul_assoc 2 D] at hu; exact (Nat.mul_le_mul_left 2 hp).trans hu))

end Escape

open Escape

theorem ordinary_recurrence {p : ℕ → ℕ} (hp : Function.Injective p) (h : Forward p)
    {a : ℕ} (ha : Accumulates p a) :
    ∃ z : ℕ, 0 < z ∧ z ≤ 2^59 ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ x k : ℕ, B < x ∧ m ≤ k ∧ 2^m ∣ x ∧
      let t := 2^k*z
      t ≤ 2*x ∧ n ≤ p (a+(x+2*t)) ∧ p (a+(x+2*t)) < p (a+(x+t)) ∧
        p (a+(x+t)) < p (a+x) := by
  have hi : Function.Injective (fun i => p (a+i)) :=
    fun _ _ he => Nat.add_left_cancel (hp he)
  obtain ⟨q,hq,hu,e⟩ := grow hi (h.shift a)
  obtain ⟨z,hz,hb,ho,hr⟩ := (ha.visits e).fixed hq hu
  lift z to ℕ using hz.le
  refine ⟨z,by omega,by exact_mod_cast hb,by omega,fun B n m => ?_⟩
  obtain ⟨x,k,hx,hk,hm,hw,hn,h₁,h₂⟩ := hr B (2*n) m
  lift x to ℕ using (by omega)
  rw [← show (↑(x+2^k*z):ℤ) = x+2^k*(z:ℤ) by push_cast; rfl] at h₁ h₂
  rw [← show (↑(x+2*(2^k*z)):ℤ) = x+2*(2^k*(z:ℤ)) by push_cast; rfl] at hn h₁
  simp only [e] at hn h₁ h₂
  exact ⟨x,k,by omega,hk,by exact_mod_cast hm,by exact_mod_cast hw,by omega,by omega,by omega⟩

/-- An ordinary limiting residue cannot occur in the directional
case, even though a single limiting 2-adic residue is necessary. -/
theorem directional_nonordinary {f : ℕ ≃ ℕ} (h : Forward f.symm)
    (h₃ : ∀ x t : ℕ, 0 < t → f.symm (x+2*t) < f.symm (x+t) →
      f.symm (x+t) < f.symm x → False) :
    ∃ r, Limit f.symm r ∧ Concentrated f r ∧ ∀ a : ℕ, ∃ k : ℕ, r k ≠ a%2^k := by
  obtain ⟨_,_,r,⟨he,hc⟩,_⟩ := directional_escape h h₃
  refine ⟨r,he,hc,fun a => ?_⟩
  by_contra! ha
  have hv : Accumulates f.symm a := by
    intro k
    refine ⟨1,fun T => ?_⟩
    obtain ⟨x,hx,hm,hl⟩ := he.hits k T
    exact ⟨x,hx,hm.trans (ha k),by simpa using hl⟩
  obtain ⟨z,hz,_,_,hw⟩ := ordinary_recurrence f.symm.injective h hv
  obtain ⟨x,k,_,_,_,_,_,h₁,h₂⟩ := hw 0 0 0
  rw [← add_assoc,← add_assoc] at h₁
  rw [← add_assoc] at h₂
  exact h₃ _ _ (by positivity) h₁ h₂

end Erdos195
