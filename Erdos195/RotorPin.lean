import Erdos195.RotorShift

/-!
# An adaptive ternary return

The preimage of a test at `x` can be varied over a whole interval.
Away from the centre every choice contracts. Close to the centre a
fourth simultaneous test closes the argument, with no accumulation of
rounding errors and no bound on the number of iterations.
-/

namespace Erdos195.Rotor

def Near (W : ℕ) (x z : ℤ) := (x-z).natAbs ≤ 6*W

def hop (t x i : ℤ) := t-x/3+i

variable {W : ℕ} {m t z x i : ℤ}

private theorem move_angle (hm : 100*((W:ℤ)+1) ≤ m)
    (ht : 272*m ≤ t) (ht' : t ≤ 448*m+W)
    (hx : 2*t ≤ 3*x) (hx' : x ≤ t) (hi : 0 ≤ i) (hj : i < W) :
    Angle W m t (hop t x i) ∧ 2*t ≤ 3*hop t x i ∧ hop t x i ≤ t := by
  unfold Angle hop
  omega

private theorem move_hit (t x : ℤ) (hi : 0 ≤ i) (hj : i < W) :
    Hit W t (hop t x i) x := by unfold Hit hop; omega

private theorem finish_hit (hz : 3*t ≤ 4*z) (hz' : 4*z ≤ 3*t+W)
    (hn : Near W x z) (hi : 0 ≤ i) (hj : i < W) :
    Hit W t z (hop t x i) := by
  unfold Near at hn
  unfold Hit hop
  omega

private theorem contract (hz : 3*t ≤ 4*z) (hz' : 4*z ≤ 3*t+W)
    (hn : ¬ Near W x z) (hi : 0 ≤ i) (hj : i < W) :
    (hop t x i-z).natAbs < (x-z).natAbs := by
  unfold Near at hn
  unfold hop
  omega

namespace Scene

variable {p : Ranking} {k : ℕ} {n J : ℤ} (f : Scene p k W n J)

theorem close (ht : 272*f.m ≤ t) (ht' : t ≤ 448*f.m+W)
    (hz : 3*t ≤ 4*z) (hz' : 4*z ≤ 3*t+W)
    (hs : Angle W f.m t z) (ha : f.First z) (hb : f.Second t z) :
    f.q t < f.q z := by
  have hm := f.size
  apply attract f.qi t z (by omega) (by omega)
  intro x hx hx'
  have step (i : ℤ) (hi : 0 ≤ i) (hj : i < W) := move_angle hm ht ht' hx hx' hi hj
  have a : Try k W (fun i => f.First (hop t x i)) :=
    trial f.inj f.avoid (fun i => f.A (hop t x i)) (fun _ => -f.N) (-4) 0
      (by unfold Tilt; decide) (by intro i; unfold hop A; constructor <;> ring)
      (fun i hi hj => f.winA (step i hi hj).1)
  have b : Try k W (fun i => f.Second t (hop t x i)) :=
    trial f.inj f.avoid (fun i => f.B t (hop t x i)) (fun i => f.Y (hop t x i)) 16 8
      (by unfold Tilt; decide) (by intro i; unfold hop B Y X; constructor <;> ring)
      (fun i hi hj => f.winB (step i hi hj).1)
  have c : Try k W (fun i => f.Third t (hop t x i) x) :=
    trial f.inj f.avoid (fun i => f.C t (hop t x i) x) (fun i => f.Z t (hop t x i)) (-16) (-8)
      (by unfold Tilt; decide) (by intro i; unfold hop C Z; constructor <;> ring)
      (fun i hi hj => f.winC (step i hi hj).1 (move_hit t x hi hj))
  have d : Try k W (fun i => Near W x z → f.Third t z (hop t x i)) := by
    by_cases hn : Near W x z
    · apply Try.imp (Q := fun i => f.Third t z (hop t x i)) _ (fun _ g _ => g)
      exact trial f.inj f.avoid (fun i => f.C t z (hop t x i)) (fun _ => f.Z t z) (-4) 0
        (by unfold Tilt; decide) (by intro i; unfold hop C; constructor <;> ring)
        (fun _ hi hj => f.winC hs (finish_hit hz hz' hn hi hj))
    exact Try.trivial f.pos fun _ _ _ h => (hn h).elim
  obtain ⟨i,hi,hj,a',b',c',d'⟩ := f.pool.pick a b c d
  obtain ⟨hv,hl,hr⟩ := step i hi hj
  refine ⟨_,hl,hr,f.turn hv (move_hit t x hi hj) a' b' c',?_⟩
  by_cases hn : Near W x z
  · exact Or.inr (f.turn hs (finish_hit hz hz' hn hi hj) ha hb (d' hn))
  exact Or.inl (contract hz hz' hn hi hj)

include f in
theorem blocked : False := by
  obtain ⟨i,hi,hj,h⟩ := f.charge
  have hm := f.size
  let g := fun t => f.q (i+f.m*t)
  have hg (t : ℤ) : g t = f.q (t*f.m+i) := by unfold g; congr 1; ring
  have hs : Sheet g := by
    constructor
    · intro t u hu
      rw [hg,hg,hg]
      obtain ⟨a,b,c⟩ := h t u hu
      exact f.turn (f.angle hu hi hj) (f.hit t u hi hj) a b c
    intro t z ht ht' hz
    rw [hg,hg]
    have hp : Pair t z := by unfold Pair; omega
    obtain ⟨a,b,_⟩ := h t z hp
    have hl := mul_le_mul_of_nonneg_right ht (show 0 ≤ f.m by omega)
    have hu := mul_le_mul_of_nonneg_right ht' (show 0 ≤ f.m by omega)
    have he := congrArg (· * f.m) hz
    simp only [mul_assoc] at he
    exact f.close (by omega) (by omega) (by omega) (by omega) (f.angle hp hi hj) a b
  exact hs.impossible (affine_inj f.qi i (by omega : f.m ≠ 0)) (affine_fourFree f.qf i f.m)

end Scene
end Erdos195.Rotor
