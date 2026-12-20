import Erdos195.CrossingSlots

/-! # A common nest of crossings in every sufficiently divided interval -/

namespace Erdos195.Travel

/-- Only progressions entirely in the indicated closed interval matter. -/
def Clean (p : Ranking) (L H : ℤ) : Prop :=
  ∀ a b, L ≤ a → a ≤ H → L ≤ b → b ≤ H →
    L ≤ 2*b-a → 2*b-a ≤ H → L ≤ 3*b-2*a → 3*b-2*a ≤ H →
    p a < p b → p b < p (2*b-a) → p (2*b-a) < p (3*b-2*a) → False

theorem clean {p : Ranking} (h : FourFree p) (L H : ℤ) : Clean p L H :=
  fun a b _ _ _ _ _ _ _ _ => h a b

def Grid (n R : ℕ) : Prop :=
  2 ≤ R ∧ ∀ {p : Ranking} {L H : ℤ}, Function.Injective p → Clean p L H →
    ∀ a k : ℤ, L ≤ a → 0 < k → a+R*k ≤ H →
    ∃ i : ℕ, i < R ∧ Pack p L H (a+i*k) (a+i*k+k) 0 n

private theorem stretch {n : ℕ} {p : Ranking} {L H u k : ℤ} {W : ℕ}
    (hp : Function.Injective p) (hc : Clean p L H)
    (hu : L ≤ u) (hk : 0 < k) (hv : u+((W:ℤ)+2)*k ≤ H)
    (h : Pack p L H u (u+((W:ℤ)+2)*k) 0 n)
    (hw : ∀ C : ℕ → Fin (2*n+1), ∃ a d : ℕ, ∃ c : Fin (2*n+1),
      0 < d ∧ d ≤ W ∧ ∀ i : ℕ, i < 4 → a+d*i < W ∧ C (a+d*i) = c) :
    ∃ i : ℕ, i < W+2 ∧ Pack p L H (u+i*k) (u+i*k+k) 0 (n+1) := by
  obtain ⟨C,hC⟩ := h.slots hp hu hv
  obtain ⟨a,d,c,hd,_,hf⟩ := hw (fun i => C (u+((i:ℤ)+1)*k))
  let x := u+((a:ℤ)+1)*k
  let e := (d:ℤ)*k
  let X (i : ℕ) := x+(i:ℤ)*e
  have he : k ≤ e := by
    exact le_mul_of_one_le_left hk.le (by omega)
  have val (i : ℕ) : X i = u+(((a+d*i:ℕ):ℤ)+1)*k := by
    dsimp [X,x,e]
    ring
  have inside (i : ℕ) (hi : i < 4) :
      u < X i ∧ X i < u+((W:ℤ)+2)*k ∧ 0 ≤ p (X i) ∧ C (X i) = C (X 0) := by
    rw [val, val 0]
    obtain ⟨hlt,heq⟩ := hf i hi
    refine ⟨lt_add_of_pos_right _ (mul_pos (by omega) hk),
      add_lt_add_right (mul_lt_mul_of_pos_right (by omega) hk) _,Nat.zero_le _,?_⟩
    exact heq.trans (hf 0 (by decide)).2.symm
  have hl := (inside 0 (by decide)).1
  have hh := (inside 3 (by decide)).2.1
  norm_num [X] at hl hh
  obtain ⟨i,hi,hold⟩ := hC X inside (turn hp x e (by omega) hc (by omega) (by omega))
  have gap : X i + k ≤ X (i+1) := by
    unfold X
    push_cast
    rw [add_mul,one_mul]
    omega
  have hs : X i = u+((a+d*i+1:ℕ):ℤ)*k := by rw [val]; push_cast; rfl
  have hi' := (hf i (by omega)).1
  refine ⟨a+d*i+1,by omega,?_⟩
  rw [← hs]
  exact hold.narrow le_rfl gap

/-- For each m there is a uniform grid size, independent of the window
and the order. The m time-disjoint up-pairs straddle a *single* cell. -/
theorem grid (n : ℕ) : ∃ R : ℕ, Grid n R := by
  induction n with
  | zero =>
    exact ⟨2, le_rfl, fun _ _ _ _ _ _ _ => ⟨0,by decide,.nil _⟩⟩
  | succ n ih =>
    obtain ⟨R,hR,ih⟩ := ih
    obtain ⟨W,hw⟩ := Barrage.colour_interval 4 (Fin (2*n+1))
    refine ⟨R*(W+2), le_trans hR (Nat.le_mul_of_pos_right _ (by omega)), ?_⟩
    intro p L H hp hc a k ha hk hz
    push_cast at hz
    rw [mul_assoc] at hz
    obtain ⟨j,hj,h⟩ := ih hp hc a (((W:ℤ)+2)*k) ha (by positivity) hz
    let u := a + j*(((W:ℤ)+2)*k)
    have hu : L ≤ u := ha.trans (le_add_of_nonneg_right (by positivity))
    have hv : u+((W:ℤ)+2)*k ≤ H := by
      unfold u
      rw [add_assoc, ← add_one_mul]
      exact le_trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by omega) (by positivity)) _) hz
    obtain ⟨i,hi,hold⟩ := stretch hp hc hu hk hv h hw
    have hij := Nat.mul_le_mul_right (W+2) hj
    rw [Nat.succ_mul] at hij
    refine ⟨j*(W+2)+i,by omega,?_⟩
    rw [show a+((j*(W+2)+i:ℕ):ℤ)*k = u+(i:ℤ)*k by unfold u; push_cast; ring]
    exact hold

end Erdos195.Travel
