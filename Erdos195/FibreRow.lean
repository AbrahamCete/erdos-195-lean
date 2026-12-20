import Erdos195.FibreBit

/-! # Signed saturation and the cost of a missing third point -/

namespace Erdos195.Fibre

open Ray

variable {h : Bool} {g : Gauge} {e : Preference} {M K k : ℕ} {a b c d : ℤ}

namespace Envelope

variable (E : Envelope h g e M K)

/-- Every near point with the appropriate priority is already in the batch.
This includes the fourth point controlled by an old first point. -/
theorem near (hb : b ∈ E.F) (hr : rank e K c < rank e K b)
    (hu : c ≤ 2*b + M ∨ c ≤ (M:ℤ)) (hl : -c ≤ -2*b + M ∨ -c ≤ (M:ℤ)) :
    c ∈ E.F := by
  apply E.close b hb c hr
  · cases h <;> simp only [cost,view,Bool.false_eq_true,↓reduceIte] <;> omega
  · split <;> omega

theorem third (ha : a.natAbs ≤ M) (hb : b ∈ E.F)
    (hr : rank e K (2*b-a) < rank e K b) : 2*b-a ∈ E.F :=
  E.near hb hr (by omega) (by omega)

theorem last (ha : a.natAbs ≤ M) (hc : 2*b-a ∈ E.F)
    (hr : rank e K (3*b-2*a) < rank e K (2*b-a)) : 3*b-2*a ∈ E.F :=
  E.near hc hr (by omega) (by omega)

theorem overflow (ha : a ∈ E.F) (hb : b ∈ E.F) (hk : k < K)
    (hr : rank e K (2*b-a) < rank e K b) (hc : 2*b-a ∉ E.F) :
    4*view h b + M + g k (view h b) < view h (2*b-a) := by
  have hp := E.bound a ha
  have hg : g k (view h b) ≤ fee h g K b :=
    Finset.le_sup (f := fun k => g k (view h b)) (Finset.mem_range.mpr hk)
  by_contra! hle
  apply hc
  apply E.close b hb (2*b-a) hr
  · unfold cost
    unfold view at *
    split_ifs at * <;> omega
  · unfold view at *
    split_ifs at * <;> omega

/-- On the symmetric envelope the additional split forces a second
consecutive preference win for the initial term. -/
theorem double_fast (E : Envelope false g e M K) (s : Split k a b) (hk : k < K)
    (ha : a ∈ E.F) (hc : 2*b-a ∉ E.F)
    (ht : 4*b.natAbs + M + g k b.natAbs < (2*b-a).natAbs) :
    key e a (k+1) = false := by
  rcases code_cases s.doubled.ne e with h | h
  · exact s.doubled.bit_fast h
  apply False.elim
  apply hc
  have hs : rank e K (2*b-a) < rank e K a := s.doubled.symm.index_lt (by omega) h
  apply E.close a ha _ hs <;> simp only [cost,view,Bool.false_eq_true,↓reduceIte] <;> omega

end Envelope

structure Row (h : Bool) (g : Gauge) (e : Preference) where
  M : ℕ
  K : ℕ
  env : Envelope h g e M K
  depth : 2*M < 2^K
  slow : Slow e M K

namespace Row

abbrev F (R : Row h g e) := R.env.F

theorem start (h : Bool) (g : Gauge) (he : Fading e) (T : ℕ) :
    ∃ R : Row h g e, R.K = 0 ∧ ∀ x : ℤ, x.natAbs ≤ T → x ∈ R.F := by
  obtain ⟨env⟩ := envelope_exists h g e T 0
  let hs : Envelope h g e 0 0 := {
    F := env.F
    P := env.P
    finite := env.finite
    cover := fun x hx => env.cover x (by omega)
    bound := env.bound
    close := fun b hb z hr hu hl => env.close _ hb _ hr
      (by unfold cost at *; omega) (by omega)
  }
  exact ⟨⟨0,0,hs,by decide,he.root⟩,rfl,fun x hx => env.cover x (by omega)⟩

theorem more (R : Row h g e) (he : Fading e) : ∃ U : Row h g e,
    R.M < U.M ∧ ∀ x ∈ R.F, x.natAbs ≤ U.M := by
  obtain ⟨m,hm⟩ := finite_bound R.env.finite
  obtain ⟨J,hd,hs⟩ := he.fade (m+R.M+1)
  obtain ⟨env⟩ := envelope_exists h g e (m+R.M+1) J
  exact ⟨⟨_,_,env,hd,hs⟩,by simp,fun x hx => (hm x hx).trans (by change m ≤ m+R.M+1; omega)⟩

end Row
end Erdos195.Fibre
