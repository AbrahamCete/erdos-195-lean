import Erdos195.SieveRoad
import Erdos195.Deck

/-!
# A two-period clock on active levels

At an active level reverse the binary preference at the next stage.
A provisional level keeps its preference once. At fresh high levels an
old representative wins, otherwise the representative on this ray wins.
-/

namespace Erdos195.Sieve

open scoped Classical
open Ray

structure State where
  past : Set ℤ
  low : Preference

noncomputable def fresh (i : ℕ) (P : Set ℤ) : Preference := fun k r =>
  if i%2 = 0 then if r-2^k ∈ P then 1 else 0
  else if r ∈ P then 0 else 1

noncomputable def Row.pick (R : Row) (i : ℕ) (s : State) : Preference := fun k =>
  if k < R.L then s.low k else fresh i s.past k

noncomputable def Row.step (R : Row) (i : ℕ) (s : State) : State :=
  let q := R.pick i s
  ⟨s.past ∪ R.S i q, fun k r => if k ∈ R.A then 1-q k r else q k r⟩

namespace Road

variable (p : Road) {i j k : ℕ} {a b x : ℤ}

noncomputable def state : ℕ → State :=
  Nat.rec ⟨∅,fun _ _ => 0⟩ (fun i s => (p.R i).step i s)

noncomputable def q (i : ℕ) := (p.R i).pick i (p.state i)
noncomputable abbrev S (i : ℕ) := (p.R i).S i (p.q i)
noncomputable abbrev past (i : ℕ) := (p.state i).past

theorem tick (hk : k < (p.R i).K) (r : ℤ) :
    p.q (i+1) k r = if k ∈ (p.R i).A then 1-p.q i k r else p.q i k r := by
  have hh := hk.trans (p.depth i)
  unfold q Row.pick
  rw [ite_eq_left hh]
  rfl

theorem flip (s : Split k a b) (hk : k < (p.R i).K) (ha : k ∈ (p.R i).A)
    (ho : code (p.q i) a < code (p.q i) b) : code (p.q (i+1)) b < code (p.q (i+1)) a :=
  s.turn (fun r => by rw [p.tick hk,ite_eq_left ha]) ho

theorem cycle (hk : k < (p.R i).K) (ha : k ∈ (p.R i).A) :
    p.q (i+2) k = p.q i k := by
  funext r
  have hk' := (hk.trans (p.depth i)).trans (p.R (i+1)).gap
  rw [p.tick hk',ite_eq_left (p.keeps i ha),p.tick hk,ite_eq_left ha]
  omega

theorem promote_flip (s : Split k a b) (hk : k < (p.R i).K)
    (hp : p.Promotes) (ha : k ∉ (p.R i).A) (ho : code (p.q i) a < code (p.q i) b) :
    code (p.q (i+2)) b < code (p.q (i+2)) a := by
  have hl := hk.trans (p.depth i)
  apply s.turn _ ho
  intro r
  rw [p.tick (hl.trans (p.R (i+1)).gap),ite_eq_left (hp _ _ hl),p.tick hk,ite_eq_right ha]

theorem high (hk : (p.R i).L ≤ k) : p.q i k = fresh i (p.past i) k := by
  unfold q Row.pick
  rw [ite_eq_right (not_lt.mpr hk)]

theorem inc : StrictMono fun j => (p.R j).M := strictMono_nat_of_lt_succ fun i => by
  have := p.growth i
  omega

noncomputable def deck : Deck where
  S := p.S
  q := p.q
  finite i := (p.R i).finite _ _
  cover x := by
    let i := x.natAbs
    have hu : i ≤ (p.R i).M := p.inc.id_le _
    have ht : i+1 ≤ (p.R (i+1)).M := p.inc.id_le _
    by_cases h : Face i x
    · exact ⟨i,(p.R i).cover h (by unfold i at *; omega)⟩
    · exact ⟨i+1,(p.R (i+1)).cover
        (by unfold Face at *; split_ifs at * <;> omega) (by unfold i at *; omega)⟩

noncomputable abbrev stage := p.deck.stage
noncomputable abbrev pos := p.deck.pos

theorem before (i : ℕ) (x : ℤ) : x ∈ p.past i ↔ p.stage x < i := by
  induction i with
  | zero => exact iff_of_false (by change x ∉ (∅ : Set ℤ); simp) (Nat.not_lt_zero _)
  | succ i ih =>
    change x ∈ (p.past i ∪ p.S i) ↔ _
    rw [Set.mem_union,ih]
    constructor
    · rintro (h | h)
      · omega
      · exact Nat.lt_succ_of_le (p.deck.first (i := i) h)
    · intro h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with ht | ht
      · exact .inl ht
      · right
        rw [← ht]
        exact p.deck.here x

theorem on_row (hx : p.stage x = i) : x ∈ p.S i := by subst i; exact p.deck.here x

theorem axis : p.stage 0 = 0 :=
  Nat.eq_zero_of_le_zero (p.deck.first (i := 0)
    ((p.R 0).cover (by simp [Face]) (by simp)))

theorem bit_slow {q : Preference} (s : Split k a b) (h : code q a < code q b) :
    key q b k = true := by
  obtain ⟨r,u,v,_,_,hp,rfl,rfl⟩ := s
  rw [code_split _ _ _ hp] at h
  simp [key_at,← h,hp.symm]

theorem first_zero {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) : f 0 = 0 := by
  by_contra hn
  have hn' : 0 < f.symm 0 := Nat.pos_of_ne_zero (fun he => hn (by
    simpa using congrArg f he.symm))
  have ho : p.pos (f 0) < p.pos 0 := by simpa using hf _ _ (by
    rw [Equiv.symm_apply_apply]; exact hn')
  have ha : p.stage (f 0) = 0 := Nat.eq_zero_of_le_zero ((p.deck.mono ho).trans p.axis.le)
  obtain ⟨k,s⟩ := split_exists (Ne.symm hn)
  have hc : code (p.q 0) (f 0) < code (p.q 0) 0 := p.deck.sorted ho ha p.axis
  have he := bit_slow s.symm hc
  have hz (r : ℤ) : p.q 0 k r = 0 := by
    unfold q Row.pick
    split
    · rfl
    · change fresh 0 ∅ k r = 0
      simp [fresh]
  simp [key,hz] at he

end Road
end Erdos195.Sieve
