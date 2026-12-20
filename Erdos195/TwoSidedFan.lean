import Erdos195.Flat

/-!
# Opposite preferences cannot occupy a populated subtree

All signs refer to the ambient affine coordinate, not the current
quotient. The low and high representatives need not have the same sign.
-/

namespace Erdos195.Cascade.Beam

variable {s : Beam} {H T k : ℕ} {a x y f : ℤ}

theorem Opposite.cluster (h : s.Opposite) (hn : s.Low T (k+9)) (hH : 3*T ≤ H)
    (bound : ∀ b, b ∈ s.S → -(H:ℤ) ≤ s.u b)
    (hx : x ∈ s.S) (hy : y ∈ s.S)
    (hx' : (H:ℤ)+2*T < s.u x) (hy' : (H:ℤ)+2*T < s.u y) :
    ∃ i : ℤ, x = y+2^k*i := by
  induction k generalizing s x y with
  | zero => exact ⟨x-y,by ring⟩
  | succ k ih =>
    have hl := hn.seen (j := 0) (l := 9) 0 (by omega)
    rw [root] at hl
    obtain ⟨g,hg⟩ := h.fast hl hH bound
    have hgx := hg _ hx hx'
    have hgy := hg _ hy hy'
    have he : (2:ℤ)^1*(x/2)+g = x := by rw [pow_one]; omega
    have he' : (2:ℤ)^1*(y/2)+g = y := by rw [pow_one]; omega
    obtain ⟨i,hi⟩ := ih (s := s.seen 1 g) (x := x/2) (y := y/2) (h.seen _ _)
      (hn.seen _ (by omega)) (fun _ hb => bound _ hb)
      (show (2:ℤ)^1*(x/2)+g ∈ s.S by rwa [he])
      (show (2:ℤ)^1*(y/2)+g ∈ s.S by rwa [he'])
      (by change _ < s.u (2^1*(x/2)+g); rwa [he])
      (by change _ < s.u (2^1*(y/2)+g); rwa [he'])
    refine ⟨i,?_⟩
    calc
      x = 2^1*(x/2)+g := he.symm
      _ = 2^1*(y/2)+g+2^(k+1)*i := by rw [hi,pow_succ (2:ℤ) k]; ring
      _ = y+2^(k+1)*i := by rw [he']

/-- A bound on points in the slow side for each sign. -/
def Cap (s : Beam) (f : ℤ) (H : ℕ) : Prop :=
  ∀ x, x ∈ s.S → (x%2 = f → -(H:ℤ) ≤ s.u x) ∧ (x%2 ≠ f → s.u x ≤ H)

theorem Cap.rev (hc : s.Cap f H) (hf : 0 ≤ f) (hf' : f < 2) :
    s.rev.Cap (1-f) H := by
  intro b hb
  obtain ⟨hl,hu⟩ := hc b hb
  simp only [Beam.rev]
  omega

/-- All very large positive points agree mod 16. The same applies to
negative points after reversing the measurement axis. -/
theorem Opposite.above (h : s.Opposite) (hl : s.Low T 14)
    (hc : s.Cap f H) (hH : 3*T ≤ H) (hx : x ∈ s.S) (hy : y ∈ s.S)
    (hx' : (H:ℤ)+2*T < s.u x) (hy' : (H:ℤ)+2*T < s.u y) :
    x%16 = y%16 := by
  have := (hc x hx).2
  have := (hc y hy).2
  have he : (2:ℤ)^1*(x/2)+f = x := by rw [pow_one]; omega
  have he' : (2:ℤ)^1*(y/2)+f = y := by rw [pow_one]; omega
  have bound : ∀ b, b ∈ (s.seen 1 f).S → -(H:ℤ) ≤ (s.seen 1 f).u b := by
    intro b hb
    exact (hc (2^1*b+f) hb).1 (by rw [pow_one]; omega)
  obtain ⟨i,hi⟩ := (h.seen 1 f).cluster (x := x/2) (y := y/2) (k := 3)
    (hl.seen _ (by decide)) hH bound
    (show (2:ℤ)^1*(x/2)+f ∈ s.S by rwa [he])
    (show (2:ℤ)^1*(y/2)+f ∈ s.S by rwa [he'])
    (by change _ < s.u (2^1*(x/2)+f); rwa [he])
    (by change _ < s.u (2^1*(y/2)+f); rwa [he'])
  norm_num at hi
  omega

theorem Opposite.witness (h : s.Opposite) (hl : s.Low T 14) (hh : s.High T 6)
    (r : ℤ) (A : Finset ℤ) (hA : A.card ≤ 3) :
    ∃ a : ℤ, a ∈ s.S ∧ a ∉ A ∧ s.u a < -3*(T:ℤ) ∧ a%8 = r%8 := by
  have get (i : ℕ) : ∃ a : ℤ, a ∈ s.S ∧ s.u a < -3*(T:ℤ) ∧ a%32 = (r+8*i)%32 := by
    obtain ⟨a,ha,hm⟩ := (h.seen 5 (r+8*i)).rev.positive
      (hl.seen _ (by decide)).rev (hh.seen _ (by decide)).rev
    change 3*(T:ℤ) < -s.u (2^5*a+(r+8*i)) at hm
    exact ⟨_,ha,by omega,by norm_num⟩
  choose z hz hm hu using get
  have uniq (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) (he : z i = z j) : i = j := by
    have := hu i
    have := hu j
    omega
  obtain ⟨i,_,hi⟩ := escape A z hA uniq
  exact ⟨z i,hz i,hi,hm i,by have := hu i; omega⟩

/-- The selected peak is positively measured and slow. The negative
witnesses have three distinct residues mod 8 even after all exceptions. -/
theorem Opposite.at_peak (h : s.Opposite) (hl : s.Low T 14) (hh : s.High T 6)
    (hf : 0 ≤ f) (hf' : f < 2) (hc : s.Cap f H) (hH : 3*T ≤ H)
    (hb : y ∈ s.S) (hby : s.u y = H) (hslow : y%2 ≠ f)
    (A : Finset ℤ) (hA : A.card ≤ 3)
    (law : ∀ a b, a ∈ s.S → b ∈ s.S → a%2 = f → b%2 ≠ f →
      s.u (2*a-b) < 0 → 0 < s.u (2*b-a) →
      2*b-a ∉ s.S → 3*b-2*a ∉ s.S → 2*a-b ∉ s.S → 3*a-2*b ∉ s.S → a ∈ A) :
    False := by
  have pair (r : ℤ) (hr : r%2 = f) : ∃ a, a%8 = r%8 ∧
      (H:ℤ)+2*T < s.u (2*y-a) ∧ s.u (2*a-y) < -((H:ℤ)+2*T) ∧
      (2*y-a ∈ s.S ∨ 2*a-y ∈ s.S) := by
    obtain ⟨a,ha,ha',hm,hi⟩ := h.witness hl hh r A hA
    have hg := s.third a y
    have hg' := s.third y a
    refine ⟨a,hi,by omega,by omega,?_⟩
    by_contra! hbad
    apply ha' (law a y ha hb (by omega) hslow (by omega) (by omega) hbad.1 ?_ hbad.2 ?_)
    · intro hd
      have := (hc _ hd).2 (by omega)
      rw [s.fourth] at this
      omega
    · intro hd
      have := (hc _ hd).1 (by omega)
      rw [s.fourth] at this
      omega
  have pos := fun {x z} => h.above (x := x) (y := z) hl hc hH
  have neg := fun {x z} => h.rev.above (x := x) (y := z) hl.rev (hc.rev hf hf') hH
  obtain ⟨a,ha,ha₁,ha₂,ha₃⟩ := pair f (by omega)
  obtain ⟨b,hb',hb₁,hb₂,hb₃⟩ := pair (f+2) (by omega)
  obtain ⟨c,hc',hc₁,hc₂,hc₃⟩ := pair (f+4) (by omega)
  rcases ha₃ with h₁ | h₁
  · rcases hb₃ with h₂ | h₂
    · have := pos h₁ h₂ ha₁ hb₁; omega
    · rcases hc₃ with h₃ | h₃
      · have := pos h₁ h₃ ha₁ hc₁; omega
      · have := neg h₂ h₃ (by change _ < -s.u _; omega) (by change _ < -s.u _; omega); omega
  · rcases hb₃ with h₂ | h₂
    · rcases hc₃ with h₃ | h₃
      · have := pos h₂ h₃ hb₁ hc₁; omega
      · have := neg h₁ h₃ (by change _ < -s.u _; omega) (by change _ < -s.u _; omega); omega
    · have := neg h₁ h₂ (by change _ < -s.u _; omega) (by change _ < -s.u _; omega); omega

/-- No one-sided or two-sided support bound is assumed. The inventory
alone prevents an entire opposite-priority subtree. -/
theorem Opposite.barren (h : s.Opposite) (hl : s.Low T 14) (hh : s.High T 6) : False := by
  obtain ⟨f,A,B,hf,hf',hA,hB,he⟩ := h.block
  let P (x : ℤ) := (x%2 = f ∧ s.u x < 0) ∨ (x%2 ≠ f ∧ 0 < s.u x)
  have hc : {x | x ∈ s.S ∧ P x}.Finite := s.finite.subset (fun _ hx => hx.1)
  obtain ⟨a,ha,_,hm,hp⟩ := h.witness hl hh f A hA
  have ha' : a ∈ hc.toFinset := hc.mem_toFinset.mpr ⟨ha,Or.inl ⟨by omega,by omega⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image hc.toFinset (fun x => (s.u x).natAbs)
    ⟨a,ha'⟩
  obtain ⟨hb',hp'⟩ := hc.mem_toFinset.mp hb
  let M := (s.u b).natAbs
  have hM : 3*T ≤ M := by
    have := hmax a ha'
    unfold M
    omega
  have hcap : s.Cap f M := by
    intro x hx
    by_cases hP : P x
    · have := hmax x (hc.mem_toFinset.mpr ⟨hx,hP⟩)
      unfold M
      omega
    · unfold P at hP
      omega
  rcases hp' with ⟨hbf,hbu⟩ | ⟨hbf,hbu⟩
  · apply h.rev.at_peak hl.rev hh.rev (by omega) (by omega) (hcap.rev hf hf') hM
      (y := b) hb' (by change -s.u b = _; unfold M; omega) (by omega) B hB
    intro x y hx hy hx' hy' hu hv h₁ h₂ h₃ h₄
    exact (he _ _ hy hx (by omega) (by omega) (neg_pos.mp hv) (neg_neg_iff_pos.mp hu)
      h₃ h₄ h₁ h₂).2
  · exact h.at_peak hl hh hf hf' hcap hM hb' (by unfold M; omega) hbf A hA
      (fun x y hx hy hx' hy' hu hv h₁ h₂ h₃ h₄ =>
        (he x y hx hy hx' hy' hu hv h₁ h₂ h₃ h₄).1)

end Erdos195.Cascade.Beam
