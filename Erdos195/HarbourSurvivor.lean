import Erdos195.HarbourPulse

/-! # Every remaining ordered four is an outward middle-shell crossing -/

namespace Erdos195.Harbour.Run

open Sieve Ray Island

variable {u g : ℕ → ℕ} {T : ℕ} (p : Run u g T)
  {i j k : ℕ} {a b c d x y : ℤ}

structure Survivor (i k : ℕ) (a b : ℤ) : Prop where
  split : Split k a b
  first : p.stage a = i
  second : p.stage b = i
  third : p.stage (2*b-a) = i+2
  last : p.stage (3*b-2*a) = i+2
  before : code (p.R i).q (2*b-a) < code (p.R i).q b
  high : depth (p.R i).M ≤ k
  clean : ∀ z ∈ Box (p.R i).M, ¬Pass (p.R i).q z k (2*b-a)
  crosses : ¬Stable (2*b-a) b
  charge : u (2*(2*b-a).natAbs).log2 ≤ k
  beyond : (p.R i).M < a.natAbs

theorem survive (s : Split k a b) (hb : p.stage b = i) (hab : p.pos a < p.pos b)
    (hbc : p.pos b < p.pos (2*b-a)) (hcd : p.pos (2*b-a) < p.pos (3*b-2*a)) :
    p.Survivor i k a b := by
  have ha := (p.deck.mono hab).trans hb.le
  have ho := p.fast s hb hab hbc hcd
  obtain ⟨fc,miss,hc,hd⟩ := p.align s hb ha hbc hcd ho
  have hu := (s.order_third _).mpr ho
  have hh : (2*b-a).natAbs ≤ 2*b.natAbs+(p.R i).M := by
    rcases lt_or_eq_of_le ha with ht | ht
    · have := p.old ht
      omega
    · have hfa := p.side ht
      have hfb := p.side hb
      unfold Face at *
      split_ifs at * <;> omega
  have no : ¬Request Set.univ u (p.R i).q (Box (p.R i).M) (depth (p.R i).M)
      (p.R i).M (2*b-a) b :=
    fun h => miss ((p.R i).down _ (p.on_row hb).2 _ h)
  have hl : depth (p.R i).M ≤ k :=
    le_of_not_gt fun h => no ⟨k,s.third,hu,hh,.inl h⟩
  have far : (p.R i).M < a.natAbs := by
    by_contra! h
    have := s.bit_fast ho
    rw [(p.R i).slow _ h k hl] at this
    contradiction
  have ht := (lt_or_eq_of_le ha).resolve_left (fun h => (not_lt.mpr (p.old h)) far)
  have hsmall : (2*b-a).natAbs ≤ 2*b.natAbs := by
    have hfa := p.side ht
    have hfb := p.side hb
    unfold Face at *
    split_ifs at * <;> omega
  exact ⟨s,ht,hb,hc,hd,hu,hl,
    fun z hz hp => no ⟨k,s.third,hu,hh,.inr (.inl ⟨z,hz,hp⟩)⟩,
    fun hs => no ⟨k,s.third,hu,hh,.inr (.inr ⟨Set.mem_univ _,.inl hs⟩)⟩,
    le_of_not_gt fun ht' => no ⟨k,s.third,hu,hh,
      .inr (.inr ⟨Set.mem_univ _,.inr ⟨hsmall,ht'⟩⟩)⟩,far⟩

theorem survivor {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) (h : Four f a b) (s : Split k a b) :
    p.Survivor (p.stage b) k a b :=
  p.survive s rfl (hf _ _ h.1) (hf _ _ h.2.1) (hf _ _ h.2.2)

variable {p}

theorem Survivor.outward (h : p.Survivor i k a b) :
    (i%2 = 0 ∧ 0 < a ∧ a < b) ∨ (i%2 = 1 ∧ b < a ∧ a < 0) := by
  have hu : b.natAbs < (2*b-a).natAbs :=
    lt_of_not_ge (fun he => h.crosses (stable_of_abs he))
  have ha := p.side h.first
  have hb := p.side h.second
  have hc := (face_two _ _).mp (p.side h.third)
  have hf := h.beyond
  unfold Face at *
  split_ifs at * <;> omega

theorem Survivor.positive (h : p.Survivor i k a b) : 0 < i := by
  have hf := h.beyond
  exact Nat.pos_of_ne_zero (fun he => by
    have := p.only_zero (h.first.trans he)
    omega)

theorem no_five {f : ℕ ≃ ℤ} (hf : p.deck.Orders f) (h : Four f a b) :
    ¬Four f b (2*b-a) := by
  intro hh
  obtain ⟨k,s⟩ := split_exists (show a ≠ b from fun he => (ne_of_lt h.1) (congrArg f.symm he))
  have hu := (p.survivor hf h s).third
  have hv := (p.survivor hf hh s.third.symm).first
  omega

end Erdos195.Harbour.Run
