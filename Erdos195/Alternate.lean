import Erdos195.Bridge

/-!
# Alternating batches

Each state is written in coordinates in which the next batch belongs to
the nonnegative ray. In particular every step changes coordinates. The
radius M may overestimate the support; this lets us prescribe arbitrarily
large gaps between successive active levels.
-/

namespace Erdos195.Island

open Ray

structure State where
  t : Tape
  e : Preference
  M : ℕ
  bound : t.size M
  bound' : t.revTape.size M
  pos : Stable Set.univ t e
  neg : Stable Set.univ t.revTape (dual e)
  prior : ∀ a, 0 ≤ a → t.Seen a → ∀ c, -a ≤ c → c < 0 → t.Seen c

def top (s : State) := 4*s.M+8

def cut (T : ℕ) (g : ℕ → ℕ) (s : State) := top s + g (top s) + T + 2

variable {s r v : State} {K J : ℕ}

structure Round (s r : State) (K : ℕ) : Prop where
  large : s.M + 1 < K
  jump : K ≤ r.M
  batch : ∃ F, Step Set.univ s.t r.t.revTape s.e s.M K F
    (select s.t s.e K) (update s.t s.e K)
  key : r.e = dual (update s.t s.e K)
  cover : ∀ x : ℤ, 0 ≤ x → x.natAbs ≤ 3*s.M+2 → r.t.revTape.Seen x

theorem next_round (s : State) (K : ℕ) (hk : 2*s.M+1 < K) : ∃ r, Round s r K := by
  obtain ⟨F,hF,hc⟩ := finite_batch s.e s.M K (3*s.M+2)
  obtain ⟨u,hu⟩ := append_batch s.t F hF.finite (select s.t s.e K)
  have hd : 2*s.M < 2^K := lt_trans (by omega) (Nat.lt_two_pow_self (n := K))
  have h := select_step s.bound hd hF hu
  let z := update s.t s.e K
  have hp : Stable Set.univ u.revTape (dual z) := by
    have hneg : Stable Set.univ s.t.revTape (dual z) :=
      s.neg.change s.bound' hd (fun _ hj => dual_congr (select_low _ _ hj).2.symm)
    apply hneg.markers hu.toGrows.revTape
    intro x hx hse
    by_contra hn
    have := hF.nonneg _ (h.member (b := rev x) hse hn)
    unfold rev at this
    omega
  have hcov (x : ℤ) (hx : 0 ≤ x) (hb : x.natAbs ≤ 3*s.M+2) : u.Seen x :=
    (hu.atEnd _).mpr (.inr (hc _ hx hb))
  obtain ⟨L,hL⟩ := u.bounded
  obtain ⟨R,hR⟩ := u.revTape.bounded
  have hpri (a : ℤ) (ha : 0 ≤ a) (hs : u.revTape.Seen a) (c : ℤ)
      (hl : -a ≤ c) (hc' : c < 0) : u.revTape.Seen c := by
    have ho : s.t.Seen (rev a) := by
      by_contra hn
      have := hF.nonneg _ (h.member (b := rev a) hs hn)
      unfold rev at this
      omega
    have := s.bound _ ho
    apply hcov (rev c) <;> unfold rev at * <;> omega
  let r : State := ⟨u.revTape,dual z,K+L+R,
    fun x hx => (hR x hx).trans (by omega),
    by rw [Tape.rev_rev]; exact fun x hx => (hL x hx).trans (by omega),
    hp, by rw [Tape.rev_rev,dual_dual]; exact h.stable s.pos, hpri⟩
  refine ⟨r,by omega,by show K ≤ K+L+R; omega,⟨F,?_⟩,rfl,?_⟩
  · simpa only [r, Tape.rev_rev] using h
  · simpa only [r, Tape.rev_rev] using hcov

namespace Round

variable (h : Round s r K)

include h

theorem grows : Grows s.t r.t.revTape := by
  obtain ⟨_,hs⟩ := h.batch
  exact hs.toGrows

theorem fresh {b : ℤ} (hb : r.t.revTape.Seen b) (hn : ¬s.t.Seen b) : 0 ≤ b := by
  obtain ⟨_,hs⟩ := h.batch
  exact hs.sat.nonneg _ (hs.member hb hn)

theorem sorted {a b : ℤ} (ha : r.t.revTape.Seen a) (hna : ¬s.t.Seen a)
    (hb : r.t.revTape.Seen b) (hnb : ¬s.t.Seen b)
    (hlt : r.t.revTape.p a < r.t.revTape.p b) :
    code (select s.t s.e K) a < code (select s.t s.e K) b := by
  obtain ⟨_,hs⟩ := h.batch
  exact (hs.sorted _ _ ha hna hb hnb).mp hlt

theorem persists {k : ℕ} (h' : Round r v J) (hk : k < K) :
    select r.t r.e J k = dual (select s.t s.e K) k := by
  have hj : k < J := hk.trans (lt_of_le_of_lt h.jump (by have := h'.large; omega))
  rw [(select_low _ _ hj).1, h.key, dual_congr (select_low _ _ hk).2,
      dual_congr (select_low _ _ hk).1]

end Round

def blank : Tape := ⟨fun _ => 0,0,fun _ => le_rfl,fun h => False.elim (Nat.lt_irrefl _ h)⟩

theorem blank_state : ∃ s : State, ∀ x, ¬s.t.Seen x := by
  have hem (x : ℤ) : ¬blank.Seen x := Nat.lt_irrefl _
  have hem' (x : ℤ) : ¬blank.revTape.Seen x := hem (rev x)
  have easy (e : Preference) (t : Tape) (ht : ∀ x, ¬t.Seen x) : Stable Set.univ t e :=
    ⟨fun x _ hx => False.elim (ht x hx), fun _ y _ _ hy => False.elim (ht y hy)⟩
  exact ⟨⟨blank,fun _ _ => 0,0,fun x hx => False.elim (hem x hx),
      fun x hx => False.elim (hem' x hx),easy _ _ hem,easy _ _ hem',
      fun x _ hx => False.elim (hem x hx)⟩,hem⟩

structure Chain (T : ℕ) (g : ℕ → ℕ) where
  s : ℕ → State
  init : ∀ x, ¬(s 0).t.Seen x
  step : ∀ i, Round (s i) (s (i+1)) (cut T g (s i))

theorem chain_exists (T : ℕ) (g : ℕ → ℕ) : Nonempty (Chain T g) := by
  classical
  obtain ⟨s₀,h₀⟩ := blank_state
  have hn (s : State) := next_round s (cut T g s) (by unfold cut top; omega)
  let s := Nat.rec (motive := fun _ => State) s₀ (fun _ t => Classical.choose (hn t))
  exact ⟨s,h₀,fun i => Classical.choose_spec (hn (s i))⟩

end Erdos195.Island
