import Erdos195.SwapBits
import Erdos195.Radius

/-! # Small necessary conditions for the radius-36 exclusion -/

namespace Erdos195.SwapRadius

structure Frame extends CutFrame 36 where
  e : Preference
  test : SwapTest p n e

namespace Frame

variable (f : Frame)

def T (k : ℕ) (r i : ℤ) := f.e k r%2 = i

theorem rev0 {k : ℕ} {r : ℤ} (h : f.T k r 0 → False) : f.T k r 1 := by
  exact (Int.emod_two_eq_zero_or_one (f.e k r)).resolve_left h

theorem rev1 {k : ℕ} {r : ℤ} (h : f.T k r 1 → False) : f.T k r 0 := by
  exact (Int.emod_two_eq_zero_or_one (f.e k r)).resolve_right h

def Data (a b c d : ℤ) (k : ℕ) (r x y i : ℤ) : Prop :=
  c = 2*b-a ∧ d = 3*b-2*a ∧ a ≠ b ∧ a ≠ 37 ∧ b ≠ 37 ∧
  c = 2^k*x+r ∧ d = 2^k*y+r ∧ 0 ≤ r ∧ r < 2^k ∧ x%2 ≠ y%2 ∧ x%2 = i

instance (a b c d : ℤ) (k : ℕ) (r x y i : ℤ) : Decidable (Data a b c d k r x y i) := by
  unfold Data
  infer_instance

private theorem inversion {a b c d : ℤ} {k : ℕ} {r x y i : ℤ}
    (h : Data a b c d k r x y i)
    (hb : f.L b 37) (hab : f.L a b) (hc : f.L 37 c) (hd : f.L 37 d) (he : f.T k r i) :
    f.p (2*d-c) < f.n ∧ ∀ j, k < j → key f.e c j = true ∧ key f.e d j = false := by
  obtain ⟨hu,hv,hn,ha,hb',hcx,hdy,hr,hr',hh,hi⟩ := h
  have demand : Demand f.p f.n c d := by
    unfold Demand
    rw [show 3*c-2*d = a by omega,show 2*c-d = b by omega]
    exact ⟨f.cmp hab ha hb' hn, f.old hb hb',f.new hc,f.new hd⟩
  have bit0 : x%2 = bit f.e k r := by
    rw [bit_canonical _ k hr hr']
    exact hi.trans he.symm
  have first : FirstBit f.e c d k := by
    rw [hcx,hdy]
    refine ⟨fun j hj => (key_below _ hj r x).trans (key_below _ hj r y).symm,?_⟩
    rw [key_at,key_at]
    simp [← bit0,hh.symm]
  obtain ⟨hnear,ho⟩ := (f.test.2 _ _ demand).2 first.lt
  exact ⟨ho,first.boundary hnear⟩

theorem hole (a b c d : ℤ) (k : ℕ) (r x y i u : ℤ)
    (h : Data a b c d k r x y i ∧ u = 2*d-c) :
    f.L b 37 → f.L a b → f.L 37 c → f.L 37 d → f.T k r i → f.L 37 u → False := by
  intro hb hab hc hd he hu
  rw [h.2] at hu
  exact not_lt_of_ge (f.new hu) (f.inversion h.1 hb hab hc hd he).1

theorem edge (a b c d : ℤ) (k : ℕ) (r x y i : ℤ) (j : ℕ) (s v : ℤ)
    (h : Data a b c d k r x y i ∧ k < j ∧
      ((s = c%2^j ∧ v = c/2^j%2) ∨ (s = d%2^j ∧ v ≠ d/2^j%2))) :
    f.L b 37 → f.L a b → f.L 37 c → f.L 37 d → f.T k r i → f.T j s v → False := by
  intro hb hab hc hd he hv
  obtain ⟨hc',hd'⟩ := (f.inversion h.1 hb hab hc hd he).2 j h.2.1
  unfold T at hv
  rw [key,decide_eq_true_eq] at hc'
  simp only [key,decide_eq_false_iff_not,ne_eq,not_not] at hd'
  rcases h.2.2 with ⟨rfl,hx⟩ | ⟨rfl,hx⟩ <;> omega

end Frame
end Erdos195.SwapRadius
