import Erdos195.Spacing
import Erdos195.Spectrum

/-! # Localizing the two sparse sets in the fixed coordinates -/

namespace Erdos195.Thin

open Island Ray

variable {p : Plan} {i k h : ℕ} {a b x y : ℤ}

def Cage (L U : ℕ) (a b : ℤ) := (∀ x ∈ Points a b, Inside L U x) ∧
  Inside L U (b-a) ∧ ∃ k q : ℕ, L ≤ k ∧ k ≤ U ∧ q%2 = 1 ∧ (b-a).natAbs = 2^k*q

def ends (f : ℕ ≃ ℤ) : Set ℤ := {x | ∃ a b, Four f a b ∧ (x = a ∨ x = 3*b-2*a)}
def steps (f : ℕ ≃ ℤ) : Set ℤ := {x | ∃ a b, Four f a b ∧ (x = b-a ∨ x = a-b)}

theorem orient_delta (i : ℕ) (a b : ℤ) :
    orient i b - orient i a = b-a ∨ orient i b - orient i a = a-b := by
  unfold orient rev
  split <;> omega

theorem dyadic (s : Split k a b) :
    (2:ℤ)^k ∣ b-a ∧ ∃ q : ℕ, q%2=1 ∧ (b-a).natAbs = 2^k*q := by
  obtain ⟨r,x,y,_,_,hd,rfl,rfl⟩ := s
  rw [show (2:ℤ)^k*y+r-(2^k*x+r) = 2^k*(y-x) by ring]
  refine ⟨dvd_mul_right _ _, (y-x).natAbs,by omega,?_⟩
  rw [Int.natAbs_mul,Int.natAbs_pow]
  rfl

theorem Plan.narrow (h : p.Active i x) : x.natAbs ≤ 19*p.V i x := by
  unfold Active at h
  omega

namespace Passage

variable (w : Passage p i a b)
include w

theorem size :
    p.V i a ≤ (orient i a).natAbs ∧ (orient i a).natAbs ≤ 100*p.V i a ∧
    p.V i a ≤ (orient i (3*b-2*a)).natAbs ∧ (orient i (3*b-2*a)).natAbs ≤ 100*p.V i a ∧
    p.V i a ≤ (b-a).natAbs ∧ (b-a).natAbs ≤ 100*p.V i a := by
  obtain ⟨s,hs⟩ := spin_exists (p.e i) (p.before_ne w.ab)
  obtain ⟨h₁,h₂,h₃⟩ := w.escape hs
  have ha := p.here w.together
  have hb := w.active
  unfold Plan.Active at ha hb
  rw [show p.V i b = p.V i a from congrArg scale w.tie.symm] at hb
  have := p.large i a
  have := orient_size i a
  have := orient_size i (3*b-2*a)
  omega

theorem located {x : ℤ} (hx : x ∈ Points a b) :
    Inside (p.K i) (100*p.limit i) (orient i x) := by
  have hn := p.before_ne w.ab
  have hm := p.before_bound w.early
  have hm' := p.before_bound w.now.le
  have hi := orient_size i x
  have hp := p.limit_large i
  have he : x.natAbs > p.K i := by
    by_contra! hle
    have hc : p.H i a = p.H i x := by
      simp only [Points,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rfl
      · exact w.tie
      · exact w.tied.2.1
      · exact w.tied.2.2
    by_cases h : x = a
    · exact p.isolated hle (p.narrow w.active)
        (by omega) (hc.symm.trans w.tie)
    · exact p.isolated hle (p.narrow (p.here w.together)) h hc.symm
  simp only [Points,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  unfold Inside
  rcases hx with rfl | rfl | rfl | rfl <;> omega

theorem cage : Cage (p.K i) (100*p.limit i) (orient i a) (orient i b) := by
  have ht := w.size.2.2.2.2
  have := p.large i a
  have := p.bound i a
  have hs : Inside (p.K i) (100*p.limit i) (orient i b - orient i a) := by
    unfold Inside
    rw [orient_dist]
    omega
  refine ⟨?_,hs,?_⟩
  · intro x hx
    simp only [Points,Set.mem_insert_iff,Set.mem_singleton_iff,
      ← orient_third,← orient_last] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> apply w.located <;> simp [Points]
  · obtain ⟨k,s⟩ := split_exists (p.before_ne w.ab)
    obtain ⟨q,hq,hd⟩ := (dyadic s).2
    refine ⟨k,q,p.tied_depth s w.tie,?_,hq,by rwa [orient_dist]⟩
    have hg : k < (b-a).natAbs :=
      hd.symm ▸ (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
    omega

theorem live : ∃ x y : ℤ, x ≠ y ∧ p.H i x = p.H i a ∧ p.H i y = p.H i a ∧
    (y-x).natAbs ≤ 100 * scale (p.H i a) :=
  ⟨a,b,p.before_ne w.ab,rfl,w.tie.symm,w.size.2.2.2.2.2⟩

theorem endpoints : orient i a ∈ marks p false ∧ orient i (3*b-2*a) ∈ marks p false := by
  obtain ⟨ha,ha',hd,hd',_⟩ := w.size
  obtain ⟨hl,hu⟩ := p.bounds i a
  refine ⟨⟨i,p.H i a,hl,hu,w.live,ha,ha',?_⟩,⟨i,p.H i a,hl,hu,w.live,hd,hd',?_⟩⟩
  · simp [Aligned]
  · simpa only [Aligned,Bool.false_eq_true,ite_false,orient_twice] using w.tied.2.2.symm

theorem differences :
    orient i b - orient i a ∈ marks p true ∧ orient i a - orient i b ∈ marks p true := by
  obtain ⟨k,s⟩ := split_exists (p.before_ne w.ab)
  have hd := (dyadic s).1
  have ht : ∀ x : ℤ, x = b-a ∨ x = a-b → x ∈ marks p true := by
    intro x hx
    obtain ⟨hu,hv⟩ := p.bounds i a
    have he : x.natAbs = (b-a).natAbs := by omega
    obtain ⟨hg,hg'⟩ := w.size.2.2.2.2
    refine ⟨i,p.H i a,hu,hv,w.live,by rw [he]; exact hg,by rw [he]; exact hg',?_⟩
    exact ⟨k,a,b,s,rfl,w.tie.symm,
      by rcases hx with rfl | rfl; exact hd; rwa [← neg_sub b a,Int.dvd_neg]⟩
  exact ⟨ht _ (orient_delta i a b),ht _ (orient_delta i b a).symm⟩

end Passage

namespace Plan

def Realizes (p : Plan) (f : ℕ ≃ ℤ) :=
  ∀ x y, f.symm x < f.symm y ↔ p.orderKey x < p.orderKey y

theorem realize (p : Plan) : ∃ f : ℕ ≃ ℤ, p.Realizes f := by
  obtain ⟨f,hf⟩ := enumerate_key p.orderKey p.key_inj p.finite_lower
  have h (x y : ℤ) (hh : f.symm x < f.symm y) : p.orderKey x < p.orderKey y := by
    simpa using hf hh
  refine ⟨f,fun x y => ⟨h x y,fun hh => ?_⟩⟩
  rcases lt_trichotomy (f.symm x) (f.symm y) with ht | ht | ht
  · exact ht
  · exact False.elim (hh.ne (congrArg _ (f.symm.injective ht)))
  · exact False.elim (lt_asymm hh (h _ _ ht))

namespace Realizes

variable {f : ℕ ≃ ℤ} (hf : p.Realizes f)
include hf

theorem passage (hw : Four f a b) :
    Passage p (p.stage b) (orient (p.stage b) a) (orient (p.stage b) b) := by
  refine ⟨by simp [visit],?_,?_,?_⟩
  · simpa only [Before,orient_twice] using (hf _ _).mp hw.1
  · simpa only [Before,← orient_third,orient_twice] using (hf _ _).mp hw.2.1
  · simpa only [Before,← orient_third,← orient_last,orient_twice] using (hf _ _).mp hw.2.2

theorem cage (hw : Four f a b) : Cage (p.K (p.stage b)) (100*p.limit (p.stage b)) a b :=
  by simpa only [orient_twice] using (hf.passage hw).cage

theorem thin_ends (hs : p.Ordinary) : Spaced (ends f) := by
  apply (spaced_marks p hs false).subset
  rintro x ⟨a,b,hw,hx⟩
  have ht := (hf.passage hw).endpoints
  simp only [← orient_last,orient_twice] at ht
  rcases hx with rfl | rfl
  · exact ht.1
  · exact ht.2

theorem thin_steps (hs : p.Ordinary) : Spaced (steps f) := by
  apply (spaced_marks p hs true).subset
  rintro x ⟨a,b,hw,hx⟩
  have ht := (hf.passage hw).differences
  simp only [orient_twice] at ht
  rcases hx with rfl | rfl
  · exact ht.1
  · exact ht.2

theorem no_fifth (hw : Four f a b) : f.symm (4*b-3*a) < f.symm (3*b-2*a) := by
  have hn : a ≠ b := fun he => hw.1.ne (congrArg f.symm he)
  rcases lt_trichotomy (f.symm (4*b-3*a)) (f.symm (3*b-2*a)) with h | h | h
  · exact h
  · have := f.symm.injective h
    omega
  · exfalso
    apply (hf.passage hw).no_fifth
    have he : orient (p.stage b) (4*b-3*a) =
        4*orient (p.stage b) b-3*orient (p.stage b) a := by
      unfold orient rev
      split <;> omega
    simpa only [Before,← he,← orient_last,orient_twice] using (hf _ _).mp h

end Realizes

end Plan
end Erdos195.Thin
