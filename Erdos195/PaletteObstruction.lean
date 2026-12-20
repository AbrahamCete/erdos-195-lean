import Erdos195.PalettePacket

/-!
# Periodic priorities: a one-ray obstruction

For a nonbinary palette a single type of inversion occurs arbitrarily
late in packets of every size. Only increasing fours are excluded.
-/

namespace Erdos195.Palette

variable {p : ℕ → ℕ} {f : ℤ → ℕ} {m : ℤ} {w k n : ℕ}

def modulus (k n : ℕ) : ℤ := 2^k*(2*n+1)

theorem modulus_pos (k n : ℕ) : 0 < modulus k n := by unfold modulus; positivity

theorem Half.shorter (h : Half f p m w) (he : n ≤ w) : Half f p m n := by
  obtain ⟨c,a,ha,hh,hq⟩ := h
  refine ⟨c,a,ha,hh,fun i hi => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hq i (hi.trans he)
  exact ⟨b,by omega,hb'⟩

theorem Third.shorter (h : Third f p m w) (he : n ≤ w) : Third f p m n := by
  obtain ⟨b,a,ha,hh,hb,hq⟩ := h
  exact ⟨b,a,ha,hh,by omega,fun i hi => hq i (hi.trans he)⟩

theorem Station.period {B : ℤ} (s : Station p m B) : Period m s.rank := by
  intro u v huv
  have he (x y : ℤ) (hh : m ∣ x-y) : s.rank y ≤ s.rank x := by
    apply s.first y (s.hub x) (s.large x)
    rw [show s.hub x-y = (s.hub x-x)+(x-y) by omega]
    obtain ⟨a,ha⟩ := s.congr x
    obtain ⟨b,hb⟩ := hh
    exact ⟨a+b,by rw [ha,hb,mul_add]⟩
  apply le_antisymm _ (he u v huv)
  obtain ⟨a,ha⟩ := huv
  exact he v u ⟨-a,by rw [mul_neg,← ha]; omega⟩

theorem reflection (hi : Function.Injective p) (h : Escape.Forward p)
    (hm : 0 < m) (hp : Period m f) (h₁ : ¬ Half f p m w) (h₂ : ¬ Third f p m w) :
    ∃ t, Period m t ∧ Controls f t := by
  obtain ⟨B,hB,he⟩ := precede hi (length m w)
  have g : Board p f m B w := ⟨hi,h,hm,hp,hB,he⟩
  obtain ⟨s⟩ := station p hm B
  exact ⟨s.rank,s.period,fun _ _ hle => ⟨le_of_not_gt (fun hl => h₁ (g.half s hle hl)),
    le_of_not_gt (fun hl => h₂ (g.third s hle hl))⟩⟩

theorem packets (hi : Function.Injective p) (h : Escape.Forward p)
    (hp : Period (modulus k n) f) (hg : ¬ Binary k f) :
    (∀ w, Half f p (modulus k n) w) ∨ (∀ w, Third f p (modulus k n) w) := by
  by_contra! he
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := he
  obtain ⟨_,_,ht⟩ := reflection (w := max a b) hi h (modulus_pos k n) hp
    (fun hh => ha (hh.shorter (le_max_left a b)))
    (fun hh => hb (hh.shorter (le_max_right a b)))
  exact hg (ht.binary k n hp)

/-- Only compare the two internal edges of progressions from the
indicated finite anchor sets. The fourth term is not bounded. -/
def Probes (f : ℤ → ℕ) (p : ℕ → ℕ) (m : ℤ) : Prop :=
  ∃ N : ℕ, ∀ b a : ℤ, (N:ℤ) ≤ b → 0 ≤ a → a < b →
    (a < 2*m → f b < f (2*b-a) → stamp p b < stamp p (2*b-a)) ∧
    (a < m → f (2*b-a) < f (3*b-2*a) → stamp p (2*b-a) < stamp p (3*b-2*a))

theorem Probes.binary (g : Probes f p (modulus k n)) (hi : Function.Injective p)
    (h : Escape.Forward p) (hp : Period (modulus k n) f) : Binary k f := by
  obtain ⟨N,hN⟩ := g
  by_contra hg
  rcases packets hi h hp hg with h₁|h₂
  · obtain ⟨c,a,ha,hh,hw⟩ := h₁ N
    obtain ⟨b,hb,he,hc,hf,ht⟩ := hw 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,mul_zero,add_zero] at he hc
    rw [show c = 2*b-a by omega] at hf ht
    exact ht.not_ge ((hN b a hb ha he).1 hh hf).le
  obtain ⟨b,a,ha,hh,hb,hw⟩ := h₂ N
  obtain ⟨c,d,he,hc,hd,hf,ht⟩ := hw 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,mul_zero,add_zero] at he hc
  rw [hc,show d = 3*b-2*a by omega] at hf ht
  exact ht.not_ge ((hN b a hb ha he).2 hh hf).le

end Erdos195.Palette
