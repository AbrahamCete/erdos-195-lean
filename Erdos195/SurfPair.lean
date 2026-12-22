import Erdos195.SurfRays

/-! # A general rectangle criterion from full recurrence -/

namespace Erdos195.Surf
open Shoal Surge RayMerge Swell

/-- All conclusions use the same alphabet, independent of the two
rays, their interleaving, and the lattice being tested. -/
theorem pair : ∃ C : ℤ, 0 < C ∧
    (∀ {A B : Ray}, Function.Injective A → Function.Injective B →
      RayMerge.Clean A → RayMerge.Clean B → NoCross A B →
      ∀ r d : ℤ, 0 < d → cover C (duet A B r d) ∧
        ∃ z ∈ keys C, carries C (duet A B r d z)) ∧
    Test (fun A a d z => Strong (swath (clock A) a d z)) C := by
  obtain ⟨b,h,E,v⟩ := bureau
  refine ⟨2^(h+100),by positivity,?_,?_⟩
  · intro A B ha hb ca cb nc r d hd
    have hc := v.duet ha hb ca cb nc r d hd
    exact ⟨hc,hc.factor (staged_duet _ _ _ _)⟩
  intro A B ha hb ca cb nc r d hd
  exact (v.uniform.pair gentle (fun _ _ _ => le_rfl) ha hb ca cb nc r d hd).imp
    (fun t => t.imp hd fun _ _ _ he ho f => strong f he ho)
    (fun t => t.imp hd fun _ _ _ he ho f => strong f he ho)

/-- A positive-measure joint exception on even one lattice at any
fixed aperture and time and resolution cutoffs forces a crossing. -/
theorem rectangle : ∃ C : ℤ, 0 < C ∧ ∀ {A B : Ray},
    Function.Injective A → Function.Injective B → RayMerge.Clean A → RayMerge.Clean B →
    ∀ {r d : ℤ}, 0 < d → ¬ cover C (duet A B r d) →
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  obtain ⟨C,hC,v,_⟩ := pair
  refine ⟨C,hC,?_⟩
  intro A B ha hb ca cb r d hd hf
  by_contra! h
  exact hf (v ha hb ca cb h r d hd).1

theorem separate : ∃ C : ℤ, 0 < C ∧ ∀ {A B : Ray},
    Function.Injective A → Function.Injective B → RayMerge.Clean A → RayMerge.Clean B →
    ∀ {r d : ℤ}, 0 < d →
    ¬Zone (fun a D z => Strong (swath (clock A) a D z)) C r d →
    ¬Zone (fun a D z => Strong (swath (clock B) a D z)) C (-1-r) d →
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  obtain ⟨C,hC,_,t⟩ := pair
  exact ⟨C,hC,fun ha hb ca cb _ _ hd ea eb => t.rectangle ha hb ca cb hd ea eb⟩

end Erdos195.Surf
