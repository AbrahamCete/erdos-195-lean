import Erdos195.RayOrder

/-!
# Avoiding four strict minima at once
-/

namespace Erdos195.Line

def Seen (R : RelationZ) (f : ℤ → ℤ) (i : ℤ) :=
  ∃ j : ℤ, 0 ≤ j ∧ j ≤ 4 ∧ R (f j) (f i)

variable {R S U V : RelationZ} {f g h k : ℤ → ℤ}

private theorem except (w : Line R) (hf : Function.Injective f) :
    ∃ a : ℤ, ∀ i : ℤ, 0 ≤ i → i ≤ 4 → i ≠ a → Seen R f i := by
  by_cases e : ∀ i : ℤ, 0 ≤ i → i ≤ 4 → Seen R f i
  · exact ⟨0,fun i hi hi' _ => e i hi hi'⟩
  push Not at e
  obtain ⟨a,ha,ha',hm⟩ := e
  exact ⟨a,fun i hi hi' ne => ⟨a,ha,ha',(w.total (hf.ne ne.symm)).resolve_right
    (fun p => hm ⟨i,hi,hi',p⟩)⟩⟩

private theorem spare (a b c d : ℤ) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 4 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  by_contra! p
  have := p 0 (by decide) (by decide)
  have := p 1 (by decide) (by decide)
  have := p 2 (by decide) (by decide)
  have := p 3 (by decide) (by decide)
  have := p 4 (by decide) (by decide)
  omega

theorem four (r : Line R) (s : Line S) (u : Line U) (v : Line V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hh : Function.Injective h) (hk : Function.Injective k) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 4 ∧ Seen R f i ∧ Seen S g i ∧ Seen U h i ∧ Seen V k i := by
  obtain ⟨a,ha⟩ := except r hf
  obtain ⟨b,hb⟩ := except s hg
  obtain ⟨c,hc⟩ := except u hh
  obtain ⟨d,hd⟩ := except v hk
  obtain ⟨i,hi,hi',h₁,h₂,h₃,h₄⟩ := spare a b c d
  exact ⟨i,hi,hi',ha i hi hi' h₁,hb i hi hi' h₂,hc i hi hi' h₃,hd i hi hi' h₄⟩

theorem two (r : Line R) (s : Line S)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 4 ∧ Seen R f i ∧ Seen S g i := by
  obtain ⟨i,hi,hi',hf',hg',_⟩ := four r s r s hf hg hf hg
  exact ⟨i,hi,hi',hf',hg'⟩

end Erdos195.Line
