import Erdos195.TideGate

/-! # A comparison theorem with a finite, nonuniform budget -/

namespace Erdos195.Tide
open Chord Beacon

variable {p : Ranking} {G b v : ℤ} {w : Board} {n : ℕ}

/-- Among one more disjoint blocks than there are exceptions,
at least one block is clear. -/
theorem clear (E : Finset ℤ) (a D : ℤ) (hd : 0 < D) :
    ∃ l : ℤ, a ≤ l ∧ l ≤ a+E.card*D ∧ ∀ x, l ≤ x → x < l+D → x ∉ E := by
  by_contra! hbad
  let f : ℤ → ℤ := fun t => a+t*D
  have hall (i : Fin (E.card+1)) :
      ∃ x : ℤ, f i ≤ x ∧ x < f i+D ∧ x ∈ E := by
    have hi : (i:ℤ) ≤ E.card := by omega
    exact hbad (f i) (le_add_of_nonneg_right (by positivity))
      (add_le_add_right (mul_le_mul_of_nonneg_right hi hd.le) _)
  choose xs hs ht hu using hall
  let u (i : Fin (E.card+1)) : E := ⟨xs i,hu i⟩
  have disjoint {i j : Fin (E.card+1)} (lt : i < j) : xs i < xs j := by
    have h₀ : (i:ℤ)+1 ≤ j := by omega
    have h₁ : f i+D ≤ f j := by
      unfold f
      have := mul_le_mul_of_nonneg_right h₀ hd.le
      linarith
    exact (ht i).trans_le (h₁.trans (hs j))
  have hi : Function.Injective u := by
    intro i j eq
    have e : xs i = xs j := congrArg Subtype.val eq
    rcases lt_trichotomy i j with hu|hu|hu
    · exact False.elim ((disjoint hu).ne e)
    · exact hu
    · exact False.elim ((disjoint hu).ne e.symm)
  have := Fintype.card_le_of_injective u hi
  rw [Fintype.card_fin,Fintype.card_coe] at this
  omega

private theorem scout (hp : Function.Injective w.p) (h4 : w.Sealed)
    (hg : 1 ≤ G) (hb : 64 ≤ b) (hs : 48*(((w.starts 4).card:ℤ)+1) ≤ b)
    (hv : 1 ≤ v) (h : Below w b v G) (a : ℤ) (ha : w.lo ≤ a) (ha' : a+b*(b*v)*G ≤ w.hi)
    (f : Flat w.p a (a+b*(b*v)*G) 2) :
    ∃ c : ℤ, a+G ≤ c ∧ c+G ≤ a+b*(b*v)*G ∧ Across w.p (c-4*G) (c+4*G) 1 G := by
  have hvb : 64 ≤ b*v := by nlinarith
  have hm := mul_le_mul_of_nonneg_right hvb (by omega : 0 ≤ G)
  have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ (b*v)*G by linarith)
  obtain ⟨l,hl,hu,ho⟩ := clear (w.starts 4) a (48*(b*v)*G) (by linarith)
  have ew : l+48*(b*v)*G ≤ a+b*(b*v)*G := by linarith
  let c := l+24*(b*v)*G
  have cl : a ≤ c-23*(b*v)*G := by unfold c; linarith
  have cu : c+23*(b*v)*G ≤ a+b*(b*v)*G := by unfold c; linarith
  refine ⟨c,by unfold c; linarith,by unfold c; linarith,
    gate hp h4 h hg (by omega) (ha.trans cl) (cu.trans ha') ⟨clip f cl cu,?_⟩⟩
  rintro t ⟨ht,ht'⟩ hw
  apply ho t (by unfold c at ht; linarith) (by unfold c at ht'; linarith)
  exact (Board.mem _ _ _).mpr ⟨⟨by omega,by omega⟩,hw⟩

/-- Edge comparisons on the two ends of a flat interval suffice
to fill every odd chord up to the prescribed reach. -/
theorem fence {x y L U : ℤ} (hp : Function.Injective p) (h4 : Guard p L U 2) (hg : 1 ≤ G)
    (f : Flat p L U 2) (l : Across p (L-4*G) (L+4*G) 1 G)
    (r : Across p (U-4*G) (U+4*G) 1 G)
    (hx : Band L U x) (hy : Band L U y) (ho : (y-x)%2=1)
    (hz : |y-x| ≤ G) (hf : Fast p 1 x) : p x < p y := by
  apply fill_guard hp h4 f _ x y (y-x) hx hy (by ring) ho hz hf
  rintro a t ⟨ha,ha'⟩ ⟨ht,ht'⟩ he hw (hl|hu) h₁
  · have := abs_le.mp hw
    exact l _ _ (t-a) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) he hw h₁
  · have := abs_le.mp hw
    exact r _ _ (t-a) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) he hw h₁

theorem cross_step (hp : Function.Injective w.p) (h4 : w.Sealed)
    (hg : 1 ≤ G) (hb : 64 ≤ b) (hs : 48*(((w.starts 4).card:ℤ)+1) ≤ b)
    (hv : 1 ≤ v) (prev : Below w b v G) : Cross w b v G := by
  intro x y ho hz hx hx' f hf
  have hbp : 0 < b := by omega
  have hn : 0 ≤ b*(b*v)*G := by positivity
  obtain ⟨L,hl,hl',left⟩ := scout hp h4 hg hb hs hv prev (x-b*(b*v)*G)
    hx (by omega) (clip f le_rfl (by omega))
  obtain ⟨U,hu,hu',right⟩ := scout hp h4 hg hb hs hv prev x
    (by omega) hx' (clip f (by omega) le_rfl)
  have := abs_le.mp hz
  exact fence hp (h4.guard (by omega) (by omega)) hg (clip f (by omega) (by omega)) left right ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ ho hz hf

theorem reach (hp : Function.Injective w.p) (h4 : w.Sealed)
    (hg : 1 ≤ G) (hv : 1 ≤ v) (hg' : v*G ≤ 2*v^(2^n:ℕ)) (hb : 256*((w.credit (n+3):ℤ)+1) ≤ b) :
    Cross w b v G := by
  induction n generalizing w b v G with
  | zero =>
    intro x y ho hz _ _ f hf
    have hpos : G ≤ b*(b*v)*G := by
      have : 1 ≤ b*(b*v) := by
        have : 256 ≤ b := by omega
        have : 1 ≤ b*v := by nlinarith
        nlinarith
      simpa using mul_le_mul_of_nonneg_right this (by omega : 0 ≤ G)
    have := abs_le.mp hz
    norm_num at hg'
    have : G ≤ 2 := by nlinarith
    apply f.unit hp (by decide : (0:ℤ)<1) one (by decide) x y (y-x)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by ring) ho _ hf
    rw [abs_le]; omega
  | succ n ih =>
    have prev : Below w b v G := by
      intro z hz he r hr hr'
      have hb₀ : 1 ≤ b := by omega
      have h₁ : v*z ≤ G := by
        have := mul_le_mul_of_nonneg_right hb₀ (show 0 ≤ v*z by positivity)
        linarith
      have h₂ := mul_le_mul_of_nonneg_left h₁ (by omega : 0 ≤ v)
      rw [pow_succ' 2 n,pow_mul,pow_two] at hg'
      have := w.left (n+3) r ⟨hr,hr'⟩
      rw [show n+1+3=n+3+1 by omega] at hb
      exact ih (w := w.down r) (child_inj hp r) (h4.down r)
        hz (by nlinarith : 1 ≤ v*v) (by linarith) (by omega)
    exact cross_step hp h4 hg (by omega) (by have := w.four_mesh (n+1); omega) hv prev

end Erdos195.Tide
