import Erdos195.Album

/-!
# The one-sided guard and its hereditary form

At a node, a slow point b is either early (before all fast points,
as is every smaller slow point), or late (after every fast point
through 2b). The fast path is prescribed. Every off-path subtree
resets to the all-ones signal.
-/

namespace Erdos195.Album

structure Signal where
  read : ℕ → ℕ
  bit : ∀ n, read n ≤ 1
  live : ∀ n, ∃ i, n ≤ i ∧ read i = 1

def ones : Signal := ⟨fun _ => 1,fun _ => le_rfl,fun i => ⟨i,le_rfl,rfl⟩⟩

abbrev Signal.head (s : Signal) := s.read 0

def Signal.next (s : Signal) : Signal where
  read n := s.read (n+1)
  bit n := s.bit (n+1)
  live n := by
    obtain ⟨i,hi,he⟩ := s.live (n+1)
    exact ⟨i-1,by omega,by rwa [show i-1+1 = i by omega]⟩

def Early (w : Word) (j b : ℕ) :=
  ∀ a, a ≤ b → a%2 ≠ j → w.has a ∧
    ∀ x, w.has x → x%2 = j → w.time a < w.time x

def Late (w : Word) (j b : ℕ) :=
  ∀ x, x ≤ 2*b → x%2 = j → w.has x ∧ w.time x < w.time b

def Guard (w : Word) (j : ℕ) :=
  ∀ b, w.has b → b%2 ≠ j → Early w j b ∨ Late w j b

inductive Tree : Signal → Word → Prop where
  | single {s : Signal} {w : Word} : Single w → Tree s w
  | fork {s : Signal} {w : Word} : Guard w s.head →
      Tree s.next (w.pull s.head) → Tree ones (w.pull (1-s.head)) → Tree s w

variable {s : Signal} {w u : Word} {j : ℕ}

theorem Tree.zero (h : Tree s w) : w.has 0 := by
  induction h with
  | single e => exact (e 0).mpr rfl
  | @fork s w _ _ _ a b =>
    change w.has (2*0+s.head) at a
    change w.has (2*0+(1-s.head)) at b
    have := s.bit 0
    rcases (show s.head = 0 ∨ s.head = 1 by unfold Signal.head; omega) with he|he
    · simpa [he] using a
    · simpa [he] using b

theorem Tree.guard (h : Tree s w) : Guard w s.head := by
  cases h with
  | fork g _ _ => exact g
  | single e =>
    intro b hb he
    have hb' := (e b).mp hb
    refine .inl (fun a ha _ => ⟨(e a).mpr (by omega),fun x hx hm => ?_⟩)
    have := (e x).mp hx
    omega

theorem Guard.copy (h : Guard w j) (e : Copy w u) : Guard u j := by
  intro b hb he
  have hb' := (e.has b).mpr hb
  rcases h b hb' he with ha|ha
  · left
    intro a hl hu
    obtain ⟨ha',hg⟩ := ha a hl hu
    refine ⟨(e.has a).mp ha',fun x hx hq => ?_⟩
    exact (e.lt ha' ((e.has x).mpr hx)).mp (hg x ((e.has x).mpr hx) hq)
  · right
    intro x hx hr
    obtain ⟨hi,hj⟩ := ha x hx hr
    exact ⟨(e.has x).mp hi,(e.lt hi hb').mp hj⟩

theorem Tree.copy (h : Tree s w) (e : Copy w u) : Tree s u := by
  induction h generalizing u with
  | single f => exact .single (fun x => (e.has x).symm.trans (f x))
  | fork g _ _ a b => exact .fork (g.copy e) (a (e.pull _)) (b (e.pull _))

def Down (w : Word) : Prop :=
  ∀ a t : ℕ, 0 < t → w.has a → w.has (a+t) → w.has (a+2*t) →
    w.time (a+2*t) < w.time (a+t) → w.time (a+t) < w.time a → False

def Up (w : Word) : Prop :=
  ∀ a t : ℕ, 0 < t → w.has a → w.has (a+t) → w.has (a+2*t) → w.has (a+3*t) →
    w.time a < w.time (a+t) → w.time (a+t) < w.time (a+2*t) →
    w.time (a+2*t) < w.time (a+3*t) → False

private theorem Guard.down (h : Guard w j) {a t : ℕ} (hj : j ≤ 1) (ht : t%2 = 1)
    (_ha : w.has a) (hb : w.has (a+t)) (hc : w.has (a+2*t))
    (h₁ : w.time (a+2*t) < w.time (a+t)) (h₂ : w.time (a+t) < w.time a) : False := by
  by_cases hm : (a+t)%2 = j
  · rcases h _ hc (by omega) with g|g
    · exact lt_asymm h₂ ((g a (by omega) (by omega)).2 _ hb hm)
    exact lt_asymm h₁ (g (a+t) (by omega) hm).2
  rcases h _ hb hm with g|g
  · exact lt_asymm h₁ ((g _ le_rfl hm).2 _ hc (by omega))
  exact lt_asymm h₂ (g a (by omega) (by omega)).2

private theorem Guard.middle (h : Guard w j) {a b c : ℕ}
    (ha : w.has a) (hb : w.has b) (he : a%2 = j) (hf : b%2 ≠ j)
    (hg : c%2 = j) (hc : c ≤ 2*b)
    (h₁ : w.time a < w.time b) (h₂ : w.time b < w.time c) : False := by
  rcases h _ hb hf with g|g
  · exact lt_asymm h₁ ((g _ le_rfl hf).2 _ ha he)
  exact lt_asymm h₂ (g c hc hg).2

private theorem inherited (h : Guard w j) (hj : j ≤ 1)
    (f : Down (w.pull j) ∧ Up (w.pull j)) (g : Down (w.pull (1-j)) ∧ Up (w.pull (1-j))) :
    Down w ∧ Up w := by
  have hw (a : ℕ) : Down (w.pull (a%2)) ∧ Up (w.pull (a%2)) := by
    rcases (show a%2 = j ∨ a%2 = 1-j by omega) with e|e
    · rwa [e]
    · rwa [e]
  constructor
  · intro a t ht ha hb hc h₁ h₂
    by_cases he : t%2 = 1
    · exact h.down hj he ha hb hc h₁ h₂
    have hh := (hw a).1 (a/2) (t/2) (by omega)
    simp only [Word.pull,show 2*(a/2)+a%2 = a by omega,
      show 2*(a/2+t/2)+a%2 = a+t by omega,
      show 2*(a/2+2*(t/2))+a%2 = a+2*t by omega] at hh
    exact hh ha hb hc h₁ h₂
  · intro a t ht ha hb hc hd h₁ h₂ h₃
    by_cases he : t%2 = 1
    · by_cases hm : a%2 = j
      · exact h.middle ha hb hm (by omega) (by omega) (by omega) h₁ h₂
      exact h.middle hb hc (by omega) (by omega) (by omega) (by omega) h₂ h₃
    have hh := (hw a).2 (a/2) (t/2) (by omega)
    simp only [Word.pull,show 2*(a/2)+a%2 = a by omega,
      show 2*(a/2+t/2)+a%2 = a+t by omega,
      show 2*(a/2+2*(t/2))+a%2 = a+2*t by omega,
      show 2*(a/2+3*(t/2))+a%2 = a+3*t by omega] at hh
    exact hh ha hb hc hd h₁ h₂ h₃

theorem Tree.safe (h : Tree s w) : Down w ∧ Up w := by
  induction h with
  | single f =>
    constructor
    · intro a t ht _ hb
      have := (f _).mp hb
      omega
    · intro a t ht _ hb
      have := (f _).mp hb
      omega
  | @fork s _ g _ _ a b => exact inherited g (s.bit 0) a b

end Erdos195.Album
