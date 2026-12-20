import Erdos195.PaletteCeiling

/-!
# Exact shape of the palettes passing both necessary tests

This is an equivalence of finite tests, not a converse construction
of an enumeration of the whole line.
-/

namespace Erdos195.Palette

variable {f : ℤ → ℕ} {j i k M : ℕ}

private theorem lower (bits : j+i = 1) (ord : Before (part j f) (part i f))
    (hf : Flat (part j f)) (hs : NoFork (part i f)) : NoFork f := by
  intro y h he
  by_cases hd : h%2 = 0
  · have aux (b : ℕ) (hb : y%2 = (b:ℤ)) (hn : NoFork (part b f)) :
        f y ≤ f (y+h) := by
      have hw := hn (y/2) (h/2)
      unfold part at hw
      rw [show 2*(y/2+3*(h/2))+(b:ℤ) = y+3*h by omega,
        show 2*(y/2+5*(h/2))+(b:ℤ) = y+5*h by omega,
        show 2*(y/2)+(b:ℤ) = y by omega,
        show 2*(y/2+h/2)+(b:ℤ) = y+h by omega] at hw
      exact hw he
    by_cases hy : y%2 = (j:ℤ)
    · exact aux j hy (fun _ _ hw => (hw.ne (hf _ _)).elim)
    exact aux i (by omega) hs
  by_cases hy : y%2 = (j:ℤ)
  · have hw := ord (y/2) ((y+h)/2)
    rwa [read_part hy,read_part (x := y+h) (j := i) (by omega)] at hw
  have hw := hf ((y+3*h)/2) ((y+5*h)/2)
  rw [read_part (x := y+3*h) (j := j) (by omega),
    read_part (x := y+5*h) (j := j) (by omega)] at hw
  exact (he.ne hw).elim

theorem stair_iff : Stair k f ↔ Binary k f ∧ NoFork f := by
  refine ⟨fun g => ?_,fun h => stair h.1 h.2⟩
  induction g with
  | tip h => exact ⟨h.laws.1,h.no_fork⟩
  | step bits ord hf _ ih =>
    exact ⟨Binary.node bits ord (hf.binary _) ih.1,lower bits ord hf ih.2⟩

/-- A tip really is one (possibly trivial) dyadic residue class. -/
theorem Tip.form (h : Tip M k f) :
    ∃ (t : ℕ) (a : ℤ) (b : ℕ), t ≤ k ∧ b ≤ M ∧
      ∀ x, f x = if (2:ℤ)^t ∣ x-a then b else M := by
  induction h with
  | flat hl he => exact ⟨0,0,_,Nat.zero_le _,hl,fun x => by simpa using he x⟩
  | @node k f j i bits _ hc ih =>
    obtain ⟨t,a,b,ht,hb,hw⟩ := ih
    refine ⟨t+1,2*a+j,b,by omega,hb,fun x => ?_⟩
    rw [pow_succ']
    by_cases hx : x%2 = (j:ℤ)
    · have he : 2*2^t ∣ x-(2*a+j) ↔ (2:ℤ)^t ∣ x/2-a := by
        constructor
        · rintro ⟨q,hq⟩
          rw [mul_assoc] at hq
          exact ⟨q,by omega⟩
        rintro ⟨q,hq⟩
        exact ⟨q,by rw [mul_assoc]; omega⟩
      simp only [he]
      rw [← read_part (f := f) hx]
      exact hw _
    have hd : ¬ 2*2^t ∣ x-(2*a+j) := by
      rintro ⟨q,hq⟩
      rw [mul_assoc] at hq
      omega
    rw [ite_eq_right hd,← read_part (f := f) (j := i) (x := x) (by omega)]
    exact hc _

theorem Stair.count (g : Stair k f) :
    ∃ S : Finset ℕ, S.card ≤ k+1 ∧ ∀ x, f x ∈ S := by
  induction g with
  | @tip k f M h =>
    cases k with
    | zero =>
      refine ⟨{f 0},by simp,fun x => Finset.mem_singleton.mpr (h.laws.1 x 0)⟩
    | succ k =>
      obtain ⟨_,_,b,_,_,he⟩ := h.form
      refine ⟨{b,M},?_,fun x => ?_⟩
      · have : (insert b ({M} : Finset ℕ)).card ≤ ({M} : Finset ℕ).card+1 :=
          Finset.card_insert_le _ _
        exact this.trans (by simp)
      rw [he]
      split <;> simp
  | @step k f j i bits _ hf _ ih =>
    obtain ⟨S,hc,he⟩ := ih
    refine ⟨insert (part j f 0) S,(Finset.card_insert_le (part j f 0) S).trans (by omega),fun x => ?_⟩
    by_cases hx : x%2 = (j:ℤ)
    · rw [← read_part (f := f) hx]
      exact Finset.mem_insert.mpr (Or.inl (hf _ 0))
    rw [← read_part (f := f) (x := x) (j := i) (by omega)]
    exact Finset.mem_insert.mpr (Or.inr (he _))

theorem Cone.stair (g : Cone f p (modulus k n)) (hi : Function.Injective p)
    (h4 : FourFree p) (hp : Period (modulus k n) f) : Stair k f :=
  stair_iff.mpr ⟨g.binary hi h4 hp,g.no_fork hi h4 (modulus_pos k n) hp⟩

end Erdos195.Palette
