import Erdos195.LedgeBuild
import Erdos195.Deck

/-!
# Realizing the exact geometric frontier by a closed cut

The prefix may even be ordered by a single arbitrary binary preference.
That preference is for the old word; no claim is made for a binary tail.
The activation rule concerns its support alone.
-/

namespace Erdos195.Switch

theorem batch_cut {D : Deck} {e : ℕ ≃ ℤ} (he : D.Orders e)
    (J : ℕ) (hm : ∃ x, J ≤ D.stage x) :
    ∃ N : ℕ, ∀ x : ℤ, e.symm x < N ↔ D.stage x < J := by
  classical
  have hh : ∃ j, J ≤ D.stage (e j) := by
    obtain ⟨x,hx⟩ := hm
    exact ⟨e.symm x,by simpa⟩
  let N := Nat.find hh
  refine ⟨N,fun x => ⟨fun h => ?_,fun h => ?_⟩⟩
  · have hh' := Nat.find_min hh h
    simpa using hh'
  · have hv : J ≤ D.stage (e N) := Nat.find_spec hh
    by_contra! h'
    have hw : D.stage (e N) ≤ D.stage x := by
      rcases lt_or_eq_of_le h' with ht|ht
      · exact D.mono (he _ _ (by simpa using ht : e.symm (e N) < e.symm x))
      · rw [ht,Equiv.apply_symm_apply]
    omega

namespace Ledge

variable {a b : ℤ} {p : Ranking} {N : ℕ}

/-- The stronger mask with a triple-free, hence closed, initial word. -/
def Drawn (a b : ℤ) := ∃ (e : ℕ ≃ ℤ) (N : ℕ),
  Closed e.symm N ∧ Solid e.symm N ∧ Zone e.symm N a b ∧
  ∀ x y, e.symm x < e.symm y → e.symm y < e.symm (2*y-x) → N ≤ e.symm (2*y-x)

theorem Mask.draw (h : Mask a b) (R : Preference) :
    ∃ (e : ℕ ≃ ℤ) (N : ℕ), Solid e.symm N ∧ Zone e.symm N a b ∧
      ∀ x y, e.symm x < e.symm y → e.symm y < N → code R x < code R y := by
  obtain ⟨p,K,hp,hs,hz⟩ := h
  let D : Deck := {
    S := fun i => if i = 0 then {x | p x < 1} else Set.Icc (-(i:ℤ)) (i:ℤ)
    q := fun _ => R
    finite := by
      intro i
      split
      · apply (Set.finite_Icc (-(K:ℤ)) K).subset
        intro x hx
        have := hp x hx
        exact ⟨by omega,by omega⟩
      · exact Set.finite_Icc _ _
    cover := by
      intro x
      exact ⟨x.natAbs+1,by
        rw [ite_eq_right (by omega)]
        exact ⟨by omega,by omega⟩⟩ }
  have ho (x : ℤ) : p x < 1 ↔ D.stage x < 1 := by
    have hh : p x < 1 ↔ x ∈ D.S 0 := by simp [D]
    rw [hh]
    refine ⟨fun h => Nat.lt_succ_of_le (D.first h),fun h => ?_⟩
    have h' := D.here x
    rwa [show D.stage x = 0 by omega] at h'
  obtain ⟨e,he⟩ := D.enumerate
  have hm : 1 ≤ D.stage ((K:ℤ)+1) := by
    by_contra! h
    have := hp _ ((ho _).mpr h)
    omega
  obtain ⟨N,hN⟩ := batch_cut he 1 ⟨_,hm⟩
  have ht (x : ℤ) := (ho x).trans (hN x).symm
  refine ⟨e,N,hs.transfer ht,fun x hl hr => (ht x).mp (hz x hl hr),?_⟩
  intro x y he' hy
  have hx' := (hN _).mp (he'.trans hy)
  have hy' := (hN _).mp hy
  exact D.sorted (he _ _ he') (i := 0) (by omega) (by omega)

theorem Mask.drawn (h : Mask a b) : Drawn a b := by
  obtain ⟨e,N,hs,hz,ho⟩ := h.draw (fun _ _ => 0)
  have H (x y : ℤ) (h₁ : e.symm x < e.symm y) (h₂ : e.symm y < e.symm (2*y-x))
      (h₃ : e.symm (2*y-x) < N) : False :=
    binary_no_three (ho _ _ h₁ (h₂.trans h₃)) (ho _ _ h₂ h₃)
  exact ⟨e,N,fun _ _ h₁ h₂ h₃ => (H _ _ h₁ h₂ h₃).elim,
    hs,hz,fun _ _ h₁ h₂ => not_lt.mp (H _ _ h₁ h₂)⟩

theorem Bare.bound (w : Bare p N) (hi : Function.Injective p) (hz : Zone p N a b) :
    Region a b := by
  have he : {x | p x < N}.Finite :=
    Set.Finite.of_injOn (f := p) (t := Set.Iio N) (fun _ hx => hx)
      hi.injOn (Set.finite_Iio _)
  obtain ⟨M,hM⟩ := Ray.finite_bound he
  exact w.upper (M := M) hM hz

/-- Even activation only at (1,5), independently on the two rays,
cannot enlarge the region attained by the paired mixed-node masks. -/
theorem relaxed (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ (p : Ranking) (N M : ℕ), Box p N M ∧ Bare p N ∧ Zone p N a b) ↔ Region a b := by
  constructor
  · rintro ⟨_,_,_,hp,hw,hz⟩
    exact hw.upper hp hz
  · intro h
    obtain ⟨p,K,hp,hs,hz⟩ := lower ha hb h
    exact ⟨p,1,K,hp,hs.bare,hz⟩

theorem sharp (ha : 0 ≤ a) (hb : 0 ≤ b) : Drawn a b ↔ Region a b := by
  constructor
  · rintro ⟨e,N,_,hs,hz,_⟩
    exact hs.bare.bound e.symm.injective hz
  · exact fun h => (lower ha hb h).drawn

theorem symmetric (ha : 0 ≤ a) : Drawn a a ↔ a ≤ 19 := by
  rw [sharp ha ha]
  unfold Region Wing
  omega

end Ledge
end Erdos195.Switch
