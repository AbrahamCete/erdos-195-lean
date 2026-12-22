import Erdos195.CapstanPeak

/-!
# A single early anchor forces turns at positive offsets

No earlier site at any of the positive offsets is required.
-/

namespace Erdos195.Capstan
open Erdos195.RayMerge

variable {q : Ray} {n y k : ℕ}

theorem Frame.step {c i h : ℕ} (a : Frame q n y k) (v : c = 2 ∨ c = 3)
    (b : 1 ≤ i) (w : i ≤ 9) (j : 1 ≤ h) (g : h ≤ 4)
    (l : Low q n y (c*spot y k i)) :
    q (2*(c*spot y k i)) < q (2*(c*spot y k i)+2*(c*(h*k))) :=
  lt_of_le_of_lt (le_of_not_gt (fun z =>
    a.idle c i v b w z (l.2.2.1.trans_lt l.2.2.2))) (a.climb c i h v b w j g)

private theorem stop_row {i h c : ℕ} (a : Frame q n y k)
    (b : Run (fun j => Low q n y (c*spot y k j)) i h)
    (v : c = 2 ∨ c = 3) (l : 1 ≤ i) (j : 1 ≤ h) (w : i+2*h ≤ 9)
    (t : Stop q n) : False := by
  have p := a.pos
  have z : 0 < c := by omega
  have g : h ≤ 4 := by omega
  have s := a.step v l (by omega) j g b.1
  have m := a.step (i := i+h) v (by omega) (by omega) j g b.2.1
  have u := a.step (i := i+2*h) v (by omega) w j g b.2.2
  rw [show spot y k (i+h) = spot y k i + h*k by
    unfold spot; rw [Nat.add_mul, Nat.add_assoc], Nat.mul_add, Nat.mul_add] at m
  rw [show spot y k (i+2*h) = spot y k i + 2*(h*k) by
    unfold spot; rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc], Nat.mul_add, Nat.mul_add,
    show 2*(c*(2*(h*k))) = 2*(c*(h*k))+2*(c*(h*k)) by
      rw [Nat.mul_left_comm c 2]; omega, ← Nat.add_assoc] at u
  exact t _ _ (by have := b.1.1; omega)
    (Nat.mul_pos (by decide) (Nat.mul_pos z (Nat.mul_pos j p))) s m u

theorem Frame.false (a : Frame q n y k) (t : Stop q n) : False := by
  let L (i : ℕ) := Low q n y (3*spot y k i)
  have pick (i : ℕ) (u : 1 ≤ i) (w : i ≤ 9) (j : ¬ L i) :
      Low q n y (2*spot y k i) := (a.lows i u w).resolve_left j
  obtain ⟨i,h,⟨l,w,g⟩,m⟩ := nine L
  rcases m with e|e
  · exact stop_row (c := 3) a e (.inr rfl) l w g t
  exact stop_row (c := 2) (i := i) (h := h) a
    ⟨pick _ l (by omega) e.1,pick _ (by omega) (by omega) e.2.1,
      pick _ (by omega) g e.2.2⟩ (.inl rfl) l w g t

theorem Peak.block (a : Peak q n y) (p : 0 < k) (v : 54*k ≤ n)
    (s : Quiet q n) (t : Stop q n) :
    ¬ ∀ f, Test y k f → Rise q n f := by
  intro r
  suffices b : Frame q n y k from b.false t
  refine ⟨a.lo,a.hi,p,v,?_,fun _ _ _ _ _ => a.cap _,?_,?_⟩
  · intro i l w
    have d := height (y := y) p l w
    have f : Test y k (9*spot y k i-2*y) := .inl ⟨i,l,w,by unfold spot at *; omega⟩
    have h := r _ f y (by have := a.lo; omega) a.hi
    rwa [show 2*y+(9*spot y k i-2*y) = 9*spot y k i by omega] at h
  · intro c i e l w
    have h := site a.lo a.hi p v e l w
    exact s _ h.1 h.2
  intro c i h e l w j g
  have m := site a.lo a.hi p v e l w
  refine r _ (.inr ⟨h,j,g,?_⟩) _ m.1 m.2
  rcases e with rfl|rfl <;> rw [← Nat.mul_assoc] <;> simp

theorem Peak.fault (a : Peak q n y) (p : 0 < k) (v : 54*k ≤ n)
    (s : Quiet q n) (t : Stop q n) :
    ∃ f, Test y k f ∧ ∃ u, n ≤ u ∧ u ≤ 6*n ∧ q (2*u+f) ≤ q u := by
  have b := a.block p v s t
  unfold Rise at b
  push Not at b
  exact b

end Erdos195.Capstan
