import Erdos195.Seed

/-! # Choosing the gaps between exceptional scales -/

namespace Erdos195.Ray

structure State where
  t : Tape
  e : Preference
  A : Set ℤ
  B : ℕ
  bound : t.size B
  watch : Watch t e A

def upper (s : State) := 5*s.B + 10

def lower (T : ℕ) (g : ℕ → ℕ) (i : ℕ) (s : State) :=
  upper s + g (upper s) + T + i + 1 + i * upper s

theorem State.extend (s : State) (R : ℕ) :
    ∃ r : State, Stage s.t s.e r.t r.e R ∧ activate s.t s.A R ⊆ r.A ∧ R ≤ r.B := by
  obtain ⟨J,hJ⟩ := s.t.revTape.bounded
  let M := R+s.B+J
  have hm : s.t.size M := fun x hx => (s.bound x hx).trans (by unfold M; omega)
  have hm' : s.t.revTape.size M := fun x hx => (hJ x hx).trans (by unfold M; omega)
  obtain ⟨v,f,hv,hw⟩ := s.watch.extend hm hm' (by unfold M; omega : R ≤ M)
    (Nat.lt_two_pow_self (n := 2*M))
  obtain ⟨B,hB⟩ := v.bounded
  exact ⟨⟨v,f,_,R+B,fun x hx => (hB _ hx).trans (by omega),hw⟩,hv,
    Set.Subset.rfl,Nat.le_add_right _ _⟩

structure Chain (T : ℕ) (g : ℕ → ℕ) where
  s : ℕ → State
  stage : ∀ i, Stage (s i).t (s i).e (s (i+1)).t (s (i+1)).e (4 * lower T g i (s i))
  sets : ∀ i, activate (s i).t (s i).A (4 * lower T g i (s i)) ⊆ (s (i+1)).A
  jump : ∀ i, 4 * lower T g i (s i) ≤ (s (i+1)).B

theorem chain_exists (n T : ℕ) (g : ℕ → ℕ) :
    ∃ c : Chain T g, Seed (c.s 0).t n := by
  classical
  obtain ⟨t,h⟩ := seed_exists n
  obtain ⟨B,hB⟩ := t.bounded
  let s₀ : State := ⟨t,ones,Set.Ici 0,B,hB,h.watch⟩
  let s := Nat.rec (motive := fun _ => State) s₀
    (fun i s => Classical.choose (s.extend (4*lower T g i s)))
  have hs (i : ℕ) : Stage (s i).t (s i).e (s (i+1)).t (s (i+1)).e
      (4 * lower T g i (s i)) ∧
      activate (s i).t (s i).A (4 * lower T g i (s i)) ⊆ (s (i+1)).A ∧
      4 * lower T g i (s i) ≤ (s (i+1)).B :=
    Classical.choose_spec ((s i).extend (4*lower T g i (s i)))
  exact ⟨⟨s,fun i => (hs i).1,fun i => (hs i).2.1,fun i => (hs i).2.2⟩,h⟩

namespace Chain

variable {T : ℕ} {g : ℕ → ℕ} (c : Chain T g)

def L (i : ℕ) := lower T g i (c.s i)
def U (i : ℕ) := upper (c.s (i+1))

theorem gap (i : ℕ) : c.U i + g (c.U i) < c.L (i+1) := by
  unfold U L lower
  omega

theorem width (i : ℕ) : c.L i ≤ c.U i := by
  have := c.jump i
  unfold U L upper
  omega

theorem large (i : ℕ) : T+i < c.L i := by unfold L lower; omega

theorem grows (i : ℕ) : Grows (c.s i).t (c.s (i+1)).t := (c.stage i).toGrows

theorem more (i : ℕ) : (c.s i).A ⊆ (c.s (i+1)).A :=
  fun _ ha => c.sets i (.inl ha)

theorem covers (i : ℕ) (x : ℤ) (hx : x.natAbs ≤ i) : (c.s (i+1)).t.Seen x :=
  (c.stage i).cover _ (by unfold lower; omega)

end Chain
end Erdos195.Ray
