import Erdos195.BeaconCrash

/-! # The initial floor from the first of two slow directions -/

namespace Erdos195.Beacon

variable {V R j : ℤ} {w : ℕ}

namespace Seat

variable {v : Seat V R}

private theorem reserve (v : Seat V R) (k : ℕ) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ x, B ≤ v.u x → ∀ T, B ≤ T → v.Low (v.p x) T k := by
  obtain ⟨T,t,h⟩ := v.stock k
  obtain ⟨F,hf⟩ := v.fence t
  refine ⟨max 1 (max T (F+1)),by omega,?_⟩
  intro x hx U hu r
  obtain ⟨a,ha,⟨he,he'⟩,hp⟩ := h r
  have ht : t ≤ v.p x := le_of_not_gt (fun hm => by have := hf x hm; omega)
  exact ⟨a,by omega,⟨he,by omega⟩,hp⟩

private theorem launch (hi : 0 ≤ j ∧ j < 2) (f : Faces v.p v.u V R j)
    (hr : 4 ≤ R) (k : ℕ) :
    ∃ B : ℤ, 1 ≤ B ∧ ∀ b, B ≤ v.u b → b%2 ≠ j →
      (v.down j).High (v.p b) (2*v.u b-B) k := by
  obtain ⟨T,t,h⟩ := v.stock (k+1)
  obtain ⟨F,hf⟩ := v.fence t
  let B := max 1 (max (F+1) (max T (R*T)))
  refine ⟨B,by unfold B; omega,?_⟩
  intro b hb he
  have ht : t ≤ v.p b := le_of_not_gt (fun hm => by have := hf b hm; unfold B at hb; omega)
  have hc : (v.down j).High (v.p b) (2*v.u b-T) k := by
    refine images_at h hi le_rfl ?_
    rintro a ha ⟨h₁,h₂⟩ ho
    have := mul_le_mul_of_nonneg_left h₂ (by omega : 0 ≤ R)
    exact (f a b ho he (.inl ⟨h₁,by unfold B at hb; omega⟩)).1 (ha.trans_le ht)
  exact High.lower hc (by unfold B; omega)

private theorem warm (v : Seat V R) (hv : 1 ≤ V) (hr : 4 ≤ R)
    (hpow : R ≤ (2:ℤ)^w) (s : ℕ) :
    ∃ L : ℤ, 1 ≤ L ∧ ∀ (n : ℕ) (H F : ℤ), L ≤ F → 2*L ≤ H →
      R*F ≤ 2^s*(H-L) → v.Floor n F → v.High n H (s+(w+5)) → False := by
  induction s generalizing v with
  | zero =>
    obtain ⟨L,hl,h⟩ := v.reserve (w+5)
    refine ⟨L,hl,fun n H F he hu hg hf hh => ?_⟩
    rw [Nat.zero_add] at hh
    obtain ⟨b,hb,hm,_⟩ := hh 0
    rw [pow_zero,one_mul] at hg
    exact blocked hv hr hpow (Net.time (h b (by omega) F he) hb.le) hf
      (High.lower hh (by omega))
  | succ s ih =>
    obtain ⟨i,hi,f⟩ := v.base
    obtain ⟨T,ht,h⟩ := launch hi f hr (s+(w+5))
    obtain ⟨U,hu,hc⟩ := ih (v.down i)
    let L := max T U
    have hl : T ≤ L := le_max_left _ _
    have hl' : U ≤ L := le_max_right _ _
    refine ⟨L,ht.trans hl,fun n H F he ht' hg hf hh => ?_⟩
    obtain ⟨b,hb,hm,hp⟩ := Net.pick hh (by omega) (show 0 ≤ 1-i ∧ 1-i < 2 by omega)
    have hhi := Net.time (h b (by omega) (by omega)) hb.le
    apply hc n (2*v.u b-T) F (by omega) (by omega) _ (hf.down _) hhi
    rw [show (2:ℤ)^(s+1)*(H-L) = 2^s*(2*(H-L)) by ring] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))

theorem prepare (hv : 1 ≤ V) (hr : 4 ≤ R) (hpow : R ≤ (2:ℤ)^w)
    (hi : 0 ≤ j ∧ j < 2) (f : Faces v.p v.u V R j) :
    ∃ M : ℤ, 1 ≤ M ∧ ∀ b, M ≤ v.u b → b%2 ≠ j →
      (∀ a, v.p a < v.p b → a%2 = j → -v.u b ≤ v.u a) → False := by
  obtain ⟨T,ht,h⟩ := launch hi f hr (w+(w+5))
  obtain ⟨U,hu,hc⟩ := (v.down j).warm hv hr hpow w
  refine ⟨2*(T+U),by omega,fun b hb hp hf => ?_⟩
  apply hc (v.p b) (2*v.u b-T) (v.u b) (by omega) (by omega) _
    (fun a ha => hf (2*a+j) ha (by omega)) (h b (by omega) hp)
  exact (mul_le_mul_of_nonneg_right hpow (by omega : 0 ≤ v.u b)).trans
    (mul_le_mul_of_nonneg_left (by omega) (by positivity))

private theorem reverse (hi : 0 ≤ j ∧ j < 2) (f : Faces v.p v.u V R j) :
    Faces v.flip.p v.flip.u V R (1-j) := by
  intro a b ha hb hf
  change Far V R (-v.u (-a)) (-v.u (-b)) at hf
  have hs : Far V R (v.u (-b)) (v.u (-a)) := by
    rcases hf with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [mul_neg] at h₂
    · exact .inr ⟨by omega,by omega⟩
    · exact .inl ⟨by omega,by omega⟩
  have he := f (-b) (-a) (by omega) (by omega) hs
  unfold Safe at he
  rw [show 2*(-a)- -b = -(2*a-b) by omega,show 2*(-b)- -a = -(2*b-a) by omega] at he
  exact ⟨he.2,he.1⟩

theorem impossible (v : Seat V R) (hv : 1 ≤ V) (hr : 4 ≤ R) (hpow : R ≤ (2:ℤ)^w) :
    False := by
  classical
  obtain ⟨i,hi,f⟩ := v.base
  obtain ⟨A,_,ha⟩ := prepare (v := v) hv hr hpow hi f
  obtain ⟨B,_,hb⟩ := prepare (v := v.flip) hv hr hpow (by omega) (reverse (v := v) hi f)
  let M := max A B
  let Q (n : ℕ) := (∃ b, v.p b = n ∧ M ≤ v.u b ∧ b%2 ≠ i) ∨
    (∃ b, v.flip.p b = n ∧ M ≤ v.flip.u b ∧ b%2 ≠ 1-i)
  have hex : ∃ n, Q n := by
    obtain ⟨b,hm,l,hl⟩ := v.unbounded (1-i) 2 M (by decide)
    exact ⟨v.p b,.inl ⟨b,rfl,hm,by omega⟩⟩
  rcases Nat.find_spec hex with ⟨b,h,h₀,h₁⟩|⟨b,h,h₀,h₁⟩
  · apply ha b ((le_max_left _ _).trans h₀) h₁
    intro x hx hi'
    by_contra! hne
    apply Nat.find_min hex (m := v.p x) (by omega)
    refine .inr ⟨-x,?_,?_,by omega⟩
    · change v.p (- -x) = _
      rw [neg_neg]
    · change M ≤ -v.u (- -x)
      rw [neg_neg]; omega
  · apply hb b ((le_max_right _ _).trans h₀) h₁
    intro x hx hi'
    by_contra! hne
    apply Nat.find_min hex (m := v.flip.p x) (by omega)
    change -v.u (-x) < _ at hne
    exact .inl ⟨-x,rfl,by omega,by omega⟩

end Seat

theorem no_table {p : Ranking} (hp : Function.Injective p) (hv : 1 ≤ V) (hr : 4 ≤ R) :
    ¬Table p id V R := by
  intro ht
  let v : Seat V R := ⟨p,hp,id,1,by decide,by simp,ht⟩
  exact v.impossible hv hr (w := R.toNat)
    (le_trans (by omega : R ≤ (R.toNat:ℤ)) (by exact_mod_cast (Nat.lt_two_pow_self (n := R.toNat)).le))

end Erdos195.Beacon
