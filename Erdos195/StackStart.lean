import Erdos195.StackBlock

/-! # The initial step only needs sparse exceptions at the root -/

namespace Erdos195.Stack

open Beacon

variable {V R j : ℤ} {K s m L w : ℕ} {p : Ranking}

theorem kit (K L : ℕ) (hv : 1 ≤ V) (hr : 64 ≤ R) :
    ∃ s m : ℕ, Kit K s m L V R := by
  let s := 64*(K+1)
  exact ⟨s,1+s+2*(2^s*K)+2^L*s,⟨by omega,le_rfl,by omega,by omega⟩,by omega,hv,hr⟩

abbrev AnyHeight : ℤ → Prop := fun _ => True

theorem Tower.prepare {v : Tower K V R} (c : Kit K s m L V R) (hr : R ≤ (2:ℤ)^w)
    (hk : w+(w+5)+1 ≤ L) (hj : 0 ≤ j ∧ j < 2)
    (h : Thin K (Hit v.p v.u V R j AnyHeight)) :
    ∃ M : ℤ, ∀ b, M ≤ v.u b → b%2≠j →
      (∀ a, v.p a < v.p b → a%2=j → -v.u b ≤ v.u a) → False := by
  obtain ⟨T,t,hT,lo,N,hN,h₁,ht⟩ := v.reserve (w+(w+5)+1) m
  obtain ⟨E,_,he⟩ := early c hk lo hj h
  obtain ⟨A,hA,hg⟩ := (v.down j).warm c hr w (by omega)
  let B := E.sup (fun a => (v.u a).natAbs)
  refine ⟨2*(N+A+B),?_⟩
  intro b hb he' hf
  have hn : b ∉ E := by
    intro hm
    have : (v.u b).natAbs ≤ B := Finset.le_sup (f := fun z => (v.u z).natAbs) hm
    omega
  have large : R*T ≤ v.u b := by omega
  have hh := he b hn he' large trivial (ht b (by omega))
  apply hg (v.p b) (2*v.u b-T) (2*v.u b) (v.u b) (by omega) (by omega) _
    (narrow c.big hT large) (fun a ha => hf (2*a+j) ha (by omega)) hh
  exact (mul_le_mul_of_nonneg_right hr (by omega : 0 ≤ v.u b)).trans
    (mul_le_mul_of_nonneg_left (by omega) (by positivity))

theorem startup (hp : Function.Injective p) (hv : 1 ≤ V) (hr : 64 ≤ R)
    (pos : Local K p id V R) (neg : Local K (rev p) id V R)
    (hj : 0 ≤ j ∧ j < 2) (fp : Thin K (Hit p id V R j AnyHeight))
    (fn : Thin K (Hit (rev p) id V R (1-j) AnyHeight)) : False := by
  classical
  let w := R.toNat
  have hpow : R ≤ (2:ℤ)^w := le_trans (by unfold w; omega : R ≤ (w:ℤ))
    (by exact_mod_cast (Nat.lt_two_pow_self (n := w)).le)
  let v : Tower K V R := ⟨p,hp,id,1,by decide,by simp,pos⟩
  let u : Tower K V R := ⟨rev p,rev_inj hp,id,1,by decide,by simp,neg⟩
  obtain ⟨s,m,c⟩ := kit K (w+(w+5)+1) hv hr
  obtain ⟨A,ha⟩ := Tower.prepare (v := v) c hpow le_rfl hj fp
  obtain ⟨B,hb⟩ := Tower.prepare (v := u) c hpow le_rfl (by omega) fn
  let M := max A B
  let Q (n : ℕ) := (∃ b, p b = n ∧ M ≤ b ∧ b%2 ≠ j) ∨
    (∃ b, rev p b = n ∧ M ≤ b ∧ b%2 ≠ 1-j)
  have hex : ∃ n, Q n := by
    obtain ⟨b,hm,l,hl⟩ := v.unbounded (1-j) 2 M (by decide)
    exact ⟨p b,.inl ⟨b,rfl,hm,by omega⟩⟩
  rcases Nat.find_spec hex with ⟨b,h,h₀,h₁⟩|⟨b,h,h₀,h₁⟩
  · apply ha b ((le_max_left _ _).trans h₀) h₁
    intro x hx hi
    change p x < p b at hx
    change -b ≤ x
    by_contra! hne
    apply Nat.find_min hex (m := p x) (by omega)
    exact .inr ⟨-x,by simp [rev],by omega,by omega⟩
  · apply hb b ((le_max_right _ _).trans h₀) h₁
    intro x hx hi
    change rev p x < rev p b at hx
    change -b ≤ x
    by_contra! hne
    apply Nat.find_min hex (m := rev p x) (by omega)
    exact .inl ⟨-x,rfl,by omega,by omega⟩

end Erdos195.Stack
