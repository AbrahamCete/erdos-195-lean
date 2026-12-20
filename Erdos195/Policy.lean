import Erdos195.Slack

/-!
# A common rule for three amplification arguments

The ordinary binary-tail proof uses depth reserve zero. With positive
reserve we need the first comparison only at a factor-two separation.
The reserve supplies extra residue classes for activating the rule
locally. A flat clock (all old points at time zero) gives an unordered
version of the same proof.
-/

namespace Erdos195.Cascade

/-- All the local clocks and distances are kept in the original coordinates. -/
def viewMap (u : ℤ → ℤ) (k : ℕ) (r : ℤ) (x : ℤ) := u (2^k*x+r)

def Room (p : Ranking) (n D : ℕ) (u : ℤ → ℤ) : Prop :=
  D ≤ 1 ∨ ∃ T : ℕ,
    (∀ r : ℤ, ∃ a : ℤ, p a < n ∧ (u a).natAbs ≤ T ∧ ∃ i : ℤ, a = r+2^(D-1)*i) ∧
    (∀ r : ℤ, ∃ a : ℤ, p a < n ∧ 5*T < (u a).natAbs ∧ ∃ i : ℤ, a = r+2^(D-1)*i)

/-- Either direction is tested only far from the origin. On a flat
clock the second alternative is vacuous. -/
def Gap (p : Ranking) (D : ℕ) (u : ℤ → ℤ) (a b : ℤ) : Prop :=
  (p a ≤ p b ∧ (u a).natAbs < (u b).natAbs ∧ (D = 0 ∨ 2*(u a).natAbs < (u b).natAbs)) ∨
  (p a < p b ∧ 2*(u b).natAbs < (u a).natAbs)

def Breach (p : Ranking) (n D : ℕ) (u : ℤ → ℤ) (a b : ℤ) : Prop :=
  a%2 ≠ b%2 ∧ Gap p D u a b ∧ p b < n ∧
  (p b < p (2*b-a) ∨ (p a < p b ∧ p b = p (2*b-a))) ∧ n ≤ p (3*b-2*a)

def Screen (p : Ranking) (n D K : ℕ) (u : ℤ → ℤ) (f : ℤ) : Prop :=
  ∃ A B : Finset ℤ, A.card ≤ K ∧ B.card ≤ K ∧
    ∀ a b, b%2 = 1-f → Breach p n D u a b → a ∈ A ∧ b ∈ B

def Policy (p : Ranking) (n D K : ℕ) (u : ℤ → ℤ) : Prop :=
  ∀ k r, Room (zoom p k r) n D (viewMap u k r) →
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ Screen (zoom p k r) n D K (viewMap u k r) f

variable {p : Ranking} {n D K : ℕ} {u : ℤ → ℤ} {a b : ℤ}

theorem Breach.exposed (hp : Function.Injective p) (hc : Closed p n)
    (h : Breach p n D u a b) : Exposed p n a b := by
  obtain ⟨hd,hg,hb,hl,hr⟩ := h
  have he : p a ≠ p b := hp.ne (by omega)
  have hab : p a < p b := hg.elim (fun h => lt_of_le_of_ne h.1 he) And.left
  have hbc : p b < p (2*b-a) := hl.resolve_right (fun h => by have := hp h.2; omega)
  exact ⟨hd,hab,hb,le_of_not_gt (fun hm => not_lt_of_ge hr
    ((hc _ _ hab hbc hm).trans hm)),hr⟩

theorem Policy.ordinary (hp : Function.Injective p) (hs : Soft p n K) :
    Policy p n 0 K id := by
  intro k r _
  obtain ⟨f,hf,hf',A,B,hA,hB,he⟩ :
      ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ Narrow (zoom p k r) n K (1-f) := by
    rcases hs.2 k r with h | h
    · exact ⟨1,by decide,by decide,h⟩
    · exact ⟨0,by decide,by decide,h⟩
  exact ⟨f,hf,hf',A,B,hA,hB,fun x y hy h =>
    he x y hy (h.exposed (zoom_inj hp k r) (hs.1.zoom k r))⟩

theorem Policy.root (h : Policy p n D K u) (hr : Room p n D u) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ Screen p n D K u f := by
  have hx : zoom p 0 0 = p := by funext x; simp [zoom]
  have hy : viewMap u 0 0 = u := by funext x; simp [viewMap]
  have ht := h 0 0
  rw [hx,hy] at ht
  exact ht hr

theorem Policy.down (h : Policy p n D K u) (j : ℤ) :
    Policy (child p j) n D K (fun x => u (2*x+j)) := by
  intro k r
  have hx : zoom (child p j) k r = zoom p (k+1) (2*r+j) := by
    funext x
    unfold zoom child
    congr 1
    ring
  have hy : viewMap (fun x => u (2*x+j)) k r = viewMap u (k+1) (2*r+j) := by
    funext x
    dsimp only [viewMap]
    apply congrArg u
    ring
  rw [hx,hy]
  exact h _ _

end Erdos195.Cascade
