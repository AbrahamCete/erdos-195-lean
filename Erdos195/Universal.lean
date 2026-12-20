import Erdos195.Resource

/-!
# Sharp gauge threshold for adaptive clocks

The sufficient direction is a positive construction on all integers.
The necessary direction is relative to the stage and comparison axioms
in Plan and Remix. It is not a restriction on arbitrary permutations.
-/

namespace Erdos195

namespace Thin

open Island

variable {p : Plan} {G g : ℕ → ℕ} {S : Set ℤ} {T : ℕ} {f : ℕ ≃ ℤ}

theorem Wide.vanish (h : Wide G S) : Vanish S := by
  intro D
  obtain ⟨R,hR⟩ := h D
  refine ⟨R,?_⟩
  intro x hx y hy hn ht
  have := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hR x hx y hy hn ht)
  omega

theorem Plan.Realizes.profile (hf : p.Realizes f)
    (hg : Monotone G) (ht : Tracks G p) (hT : T < p.K 0)
    (hgap : ∀ i, 100*p.limit i + g (100*p.limit i) < p.K (i+1)) :
    Profile T g f p.K (fun i => 100*p.limit i) (fun S => Gaps G S ∧ Wide G S) := by
  refine ⟨hT,fun i => ⟨?_,hgap i⟩,fun _ _ h => ⟨_,hf.cage h⟩,
    ⟨(ht.gaps hg _).subset hf.marks.1,(ht.wide hg _).subset hf.marks.1⟩,
    ⟨(ht.gaps hg _).subset hf.marks.2,(ht.wide hg _).subset hf.marks.2⟩,
    fun _ _ h => hf.no_fifth h,?_⟩
  · have := p.limit_large i
    omega
  · intro i
    obtain ⟨A,B,P,hP,h⟩ := p.rich_grid i
    refine ⟨A,B,P,hP,?_⟩
    intro u v hu hv
    have hw := h u v hu hv
    have ht := hw.down hf.remix ((hf _ _).mpr hw.order)
    have hc := hf.cage ht
    rw [show p.stage (orient i (B+v*P)) = i from hw.now.2] at hc
    exact ⟨ht,hc⟩

theorem Profile.banach {L U : ℕ → ℕ}
    (h : Profile T g f L U (fun S => Gaps G S ∧ Wide G S)) :
    ZeroBanach (ends f ∪ steps f) :=
  h.endpoints.2.vanish.zero.union h.differences.2.vanish.zero

end Thin

open Thin

variable {G : ℕ → ℕ}

/-- The two exception sets are simultaneously separated, by an arbitrarily
large multiple of G+1 eventually. All four vertices, the step and its
valuation remain localised together, and each island really supports fours. -/
theorem gauge_exceptions (hg : Monotone G) (hG : Capacity G) (T : ℕ) (g : ℕ → ℕ) :
    ∃ (f : ℕ ≃ ℤ) (L U : ℕ → ℕ),
      Profile T g f L U (fun S => Gaps G S ∧ Wide G S) := by
  obtain ⟨p,ht,hT,hgap⟩ := plans hg hG T g
  obtain ⟨f,hf⟩ := p.realize
  exact ⟨f,_,_,hf.profile hg ht hT hgap⟩

/-- Deleting a set sparser than the gauge leaves an enumerably four-free set. -/
theorem gauge_deletion (hg : Monotone G) (hG : Capacity G) (T : ℕ) :
    ∃ (S : Set ℤ) (z : ℕ → ℤ), Gaps G S ∧ Wide G S ∧ ZeroBanach S ∧
      (∀ x : ℤ, x.natAbs ≤ T → x ∉ S) ∧ Function.Injective z ∧
      Set.range z = Sᶜ ∧ ¬ HasMonotoneAP z 4 := by
  obtain ⟨f,_,_,hp⟩ := gauge_exceptions hg hG T (fun _ => 0)
  have hc := hp.endpoints.2.vanish
  obtain ⟨z,hi,hr,_,h⟩ := delete_ends (f := f) hc.infinite_compl (Set.Subset.refl _)
  exact ⟨ends f,z,hp.endpoints.1,hp.endpoints.2,hc.zero,fun _ hx => hp.central hx,hi,hr,h⟩

/-- Even allowing arbitrary low-word remixes, finitely many layers, changing
the layers at every successful stage, and hitting at any of six locations,
the same divergent series is necessary. A single fixed layer suffices. -/
theorem gauge_iff (hg : Monotone G) :
    Capacity G ↔ ∃ (p : Plan) (f : ℕ ≃ ℤ) (m : ℕ), Remix p f ∧
      ∀ N, ∃ i ≥ N, Hit p f G m i := by
  constructor
  · intro hG
    obtain ⟨p,ht,_,_⟩ := plans hg hG 0 (fun _ => 0)
    obtain ⟨f,hf⟩ := p.realize
    refine ⟨p,f,1,hf.remix,fun N => ⟨N,le_rfl,fun _ => ends f,
      fun _ => (ht.gaps hg _).subset hf.marks.1,?_⟩⟩
    intro a b hw _ _
    exact ⟨0,a,⟨a,b,hw,.inl rfl⟩,.inl (by simp [Island.Points])⟩
  · rintro ⟨p,f,m,hr,hc⟩
    exact hit_capacity hg hr hc

end Erdos195
