import Erdos195.Beam

/-! # Concentrating the high points on one side of an opposite-priority beam -/

namespace Erdos195.Cascade

namespace View

variable {v : View} {k l t T H : ℕ}

theorem Rich.less (h : v.Rich H k) (hle : l ≤ k) : v.Rich H l := by
  intro r
  obtain ⟨a,ha,hm,i,hi⟩ := h r
  obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hle
  exact ⟨a,ha,hm,z*i,by rw [hi,hz]; ring⟩

/-- A slow high peak would provide a full high net in the fast child,
where the cascade rules out precisely that configuration. -/
theorem flat_fast (hd : v.D = 1) (hl : v.Net 0 T 6) :
    ∃ f : ℤ, ∀ b, v.p b < v.n → 2*T < v.m b → b%2 = f := by
  obtain ⟨f,hf⟩ := fast_exists v (.inl hd.le)
  refine ⟨f,?_⟩
  intro b hb hbig
  by_contra hb'
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := v.largest (fun z => z%2 ≠ f) ⟨b,hb,hb'⟩
  have hpeak : v.Peak f x := ⟨hx',hx,hm⟩
  have hh := hbig.trans_le (hm b hb hb')
  have hn := hl.base
  rw [hd] at hn
  have hr := hpeak.spread hf hn (Nat.zero_le _) hh (H := 2*v.m x-T) (by omega)
  exact barren (v := v.down f) (.inl hd.le) (fun _ => .inl hd.le) (hl.down f)
    (fun _ _ => Nat.zero_le _) (by omega) (.inl hd.le) (hr.less (by decide : 2 ≤ 6))

end View

namespace Beam

variable {s : Beam} {H T : ℕ}

/-- Drop elements below -T; all surviving points have the same timestamp. -/
noncomputable def clock (s : Beam) (T : ℕ) (x : ℤ) : ℕ := by
  classical
  exact if x ∈ s.S ∧ -(T:ℤ) ≤ s.u x then 0 else 1

theorem clock_iff (s : Beam) (T : ℕ) (x : ℤ) :
    s.clock T x < 1 ↔ x ∈ s.S ∧ -(T:ℤ) ≤ s.u x := by
  classical
  unfold clock
  split_ifs <;> simp_all

theorem Block.slid (h : s.Block) (hH : 3*T ≤ H)
    (bound : ∀ x, x ∈ s.S → -(H:ℤ) ≤ s.u x) :
    ∃ f : ℤ, 0 ≤ f ∧ f < 2 ∧ Screen (s.clock T) 1 1 3 (fun x => s.u x+H) f := by
  obtain ⟨f,A,B,hf,hf',hA,hB,he⟩ := h
  refine ⟨f,hf,hf',A,B,hA,hB,?_⟩
  rintro a b hb' ⟨hp,hg,hb,hc,hd⟩
  have hab : s.clock T a ≤ s.clock T b :=
    hg.elim And.left (fun h => h.1.le)
  obtain ⟨ha,hal⟩ := (s.clock_iff T a).mp (hab.trans_lt hb)
  obtain ⟨hbs,hbl⟩ := (s.clock_iff T b).mp hb
  have hfar : 2*(s.u a+(H:ℤ)).natAbs < (s.u b+(H:ℤ)).natAbs := by
    rcases hg with h | h
    · exact h.2.2.resolve_left (by decide)
    · omega
  have hlt : 2*s.u a-s.u b < -(H:ℤ) := by omega
  have hgt : 0 < 2*s.u b-s.u a := by omega
  have ha' : s.u (2*a-b) < -(H:ℤ) := by rw [s.third]; omega
  have hb'' : 0 < s.u (2*b-a) := by rw [s.third]; omega
  refine he a b ha hbs (by omega) (by omega) (by omega) hb'' ?_ ?_ ?_ ?_
  · intro hm
    have := (s.clock_iff T (2*b-a)).mpr ⟨hm,by omega⟩
    omega
  · intro hm
    have := (s.clock_iff T (3*b-2*a)).mpr ⟨hm,by rw [s.fourth]; omega⟩
    omega
  · intro hm
    exact ha'.not_ge (bound _ hm)
  · intro hm
    have := bound _ hm
    rw [s.fourth] at this
    omega

theorem Opposite.slide (h : s.Opposite) (hH : 3*T ≤ H)
    (bound : ∀ x, x ∈ s.S → -(H:ℤ) ≤ s.u x) :
    Policy (s.clock T) 1 1 3 (fun x => s.u x+H) := by
  intro k r _
  exact (h k r).slid hH (fun _ ha => bound _ ha)

/-- Farther than H+2T, all positive points have the same parity. -/
theorem Opposite.fast (h : s.Opposite) (hn : s.Low T 9) (hH : 3*T ≤ H)
    (bound : ∀ x, x ∈ s.S → -(H:ℤ) ≤ s.u x) :
    ∃ f : ℤ, ∀ b, b ∈ s.S → (H:ℤ)+2*T < s.u b → b%2 = f := by
  have hf : {x | s.clock T x < 1}.Finite :=
    s.finite.subset (fun _ hx => ((s.clock_iff _ _).mp hx).1)
  let v : View := ⟨s.clock T,1,hf,1,3,fun x => s.u x+H,h.slide hH bound,
    fun a b => by rw [s.third]; ring,fun a b => by rw [s.fourth]; ring⟩
  have hl : v.Net 0 (T+H) 6 := by
    intro r
    obtain ⟨a,ha,hm,i,hi⟩ := hn r
    have h₀ := (s.clock_iff T a).mpr ⟨ha,by omega⟩
    refine ⟨a,show s.clock T a ≤ 0 by omega,?_,i,?_⟩
    · change (s.u a+(H:ℤ)).natAbs ≤ T+H
      omega
    · change a = r+2^6*(2^1*((3:ℤ)+1))*i
      norm_num at hi ⊢
      omega
  obtain ⟨f,hf'⟩ := View.flat_fast (v := v) rfl hl
  refine ⟨f,?_⟩
  intro b hb hh
  exact hf' b ((s.clock_iff T b).mpr ⟨hb,by omega⟩)
    (by change 2*(T+H) < (s.u b+(H:ℤ)).natAbs; omega)

/-- A rich beam must have a large point of each sign. -/
theorem Opposite.positive (h : s.Opposite) (hl : s.Low T 9) (hh : s.High T 1) :
    ∃ b, b ∈ s.S ∧ 3*(T:ℤ) < s.u b := by
  by_contra! hsmall
  have bound : ∀ x, x ∈ s.rev.S → -((3*T:ℕ):ℤ) ≤ s.rev.u x :=
    fun x hx => by have := hsmall x hx; simp only [Beam.rev]; omega
  obtain ⟨f,hf⟩ := h.rev.fast hl.rev (le_refl (3*T)) bound
  obtain ⟨b,hb,hm,i,hi⟩ := hh (f+1)
  have := hsmall b hb
  have := hf b hb (by simp only [Beam.rev]; omega)
  norm_num at hi
  omega

end Beam
end Erdos195.Cascade
