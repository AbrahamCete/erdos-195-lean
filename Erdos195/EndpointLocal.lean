import Erdos195.EndpointCertificate

/-! # The finite implication and its two-mesh consequence -/

namespace Erdos195.Endpoint
open Chord

variable {p : Ranking} {x L U D : ℤ}

theorem Hit.widen {L' U' D' : ℤ} (h : Hit p L U D)
    (hl : L' ≤ L) (hu : U ≤ U') (hd : D ≤ D') : Hit p L' U' D' := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd',hs,hr⟩ := h
  refine ⟨a,b,c,d,ha.shrink hl hu,hb.shrink hl hu,hc.shrink hl hu,hd'.shrink hl hu,
    ?_,hr⟩
  unfold Shape Tilt at *
  omega

private theorem turn {y z u v : ℤ} (h : Shape 5 y z u v)
    (m : ℤ → ℤ) (hm : (∀ t, m t = x+t) ∨ (∀ t, m t = x-t)) :
    Shape 5 (m y) (m z) (m u) (m v) := by
  unfold Shape Tilt at *
  simp only [abs_le] at *
  rcases hm with hm|hm <;> simp only [hm] <;> omega

/-- All complete unit triples cost a hit in their radius-23 window. -/
theorem witness (hp : Function.Injective p)
    (h : (p (x-1) < p x ∧ p x < p (x+1)) ∨ (p (x+1) < p x ∧ p x < p (x-1))) :
    Hit p (x-23) (x+23) 5 := by
  have lift (m : ℤ → ℤ) (hm : (∀ t, m t = x+t) ∨ (∀ t, m t = x-t))
      (hs : p (m (-1)) < p (m 0) ∧ p (m 0) < p (m 1)) :
      Hit p (x-23) (x+23) 5 := by
    have hi : Function.Injective (fun y => p (m y)) := by
      intro a b he
      have := hp he
      rcases hm with hm|hm <;> simp only [hm] at this <;> omega
    by_contra hn
    refine impossible ⟨fun y => p (m y),hi,hs,?_⟩
    rintro ⟨a,b,c,d,ha,hb,hc,hd,ht,hr⟩
    have g (t : ℤ) (h : Band (-23) 23 t) : Band (x-23) (x+23) (m t) := by
      unfold Band at *
      rcases hm with hm|hm <;> rw [hm] <;> omega
    exact hn ⟨_,_,_,_,g _ ha,g _ hb,g _ hc,g _ hd,turn ht m hm,hr⟩
  rcases h with h | h
  · exact lift (fun t => x+t) (Or.inl fun _ => rfl) (by simpa [sub_eq_add_neg] using h)
  exact lift (fun t => x-t) (Or.inr fun _ => rfl) (by simpa using h)

private theorem alternates (hp : Function.Injective p) (h : ¬ Hit p L U 5)
    (hl : L+22 ≤ x) (hu : x+24 ≤ U) : Fast p 1 x ↔ ¬ Fast p 1 (x+1) := by
  have ha := hp.ne (show x ≠ x+1 by omega)
  have hb := hp.ne (show x+1 ≠ x+1+1 by omega)
  have hg := mt (witness (x := x+1) hp) (fun hh => h
    (hh.widen (by omega) (by omega) (by omega)))
  rw [add_sub_cancel_right] at hg
  unfold Fast
  omega

private theorem doubles (hp : Function.Injective p) (h : ¬ Hit p L U 5)
    (hl : L+23 ≤ x) (hu : x+27 ≤ U) : Fast p 2 x ↔ ¬ Fast p 2 (x+2) := by
  have a := alternates (x := x-1) hp h (by omega) (by omega)
  have b := alternates (x := x) hp h (by omega) (by omega)
  have c := alternates (x := x+1) hp h (by omega) (by omega)
  have d := alternates (x := x+2) hp h (by omega) (by omega)
  have e := alternates (x := x+3) hp h (by omega) (by omega)
  have ha := hp.ne (show x-1 ≠ x by omega)
  have hb := hp.ne (show x ≠ x+2 by omega)
  have hc := hp.ne (show x+2 ≠ x+4 by omega)
  have hd := hp.ne (show x+4 ≠ x+5 by omega)
  have impossible' (i j k l : ℤ) (hi : Band L U i) (hj : Band L U j)
      (hk : Band L U k) (ht : Band L U l) (ht' : Shape 5 i j k l) :
      ¬ Rise p i j k l := fun g => h ⟨i,j,k,l,hi,hj,hk,ht,ht',g⟩
  have h₁ := impossible' (x-1) x (x+2) (x+4)
    (by unfold Band; omega) (by unfold Band; omega) (by unfold Band; omega)
    (by unfold Band; omega) (by right; unfold Tilt; simp only [abs_le]; omega)
  have h₂ := impossible' x (x+2) (x+4) (x+5)
    (by unfold Band; omega) (by unfold Band; omega) (by unfold Band; omega)
    (by unfold Band; omega) (by left; unfold Tilt; simp only [abs_le]; omega)
  have h₃ := impossible' (x+4) (x+2) x (x-1)
    (by unfold Band; omega) (by unfold Band; omega) (by unfold Band; omega)
    (by unfold Band; omega) (by left; unfold Tilt; simp only [abs_le]; omega)
  have h₄ := impossible' (x+5) (x+4) (x+2) x
    (by unfold Band; omega) (by unfold Band; omega) (by unfold Band; omega)
    (by unfold Band; omega) (by right; unfold Tilt; simp only [abs_le]; omega)
  unfold Fast at *
  unfold Rise at *
  rw [sub_add_cancel] at a
  rw [show x+1+1=x+2 by omega] at b c
  rw [show x+2+1=x+3 by omega] at c d
  rw [show x+3+1=x+4 by omega] at d e
  rw [show x+4+1=x+5 by omega] at e
  rw [show x+2+2=x+4 by omega]
  have hz : p (x-1) < p x ↔ ¬ p (x+4) < p (x+5) := by
    simp only [a,b,c,d,e,not_not]
  clear a b c d e
  constructor
  · intro h₅ h₆
    by_cases h₇ : p (x-1) < p x
    · exact h₁ ⟨h₇,h₅,h₆⟩
    exact h₂ ⟨h₅,h₆,by omega⟩
  intro h₅
  by_contra h₆
  by_cases h₇ : p (x-1) < p x
  · exact h₄ ⟨by omega,by omega,by omega⟩
  exact h₃ ⟨by omega,by omega,by omega⟩

theorem flat (hp : Function.Injective p) (h : ¬ Hit p L U 5) :
    Flat p (L+23) (U-27) 2 := by
  rintro x d ⟨hl,hu⟩ hd _ ht
  rcases show d = 1 ∨ d = 2 by omega with rfl | rfl
  · exact alternates hp h (by omega) (by omega)
  exact doubles hp h hl (by omega)

end Erdos195.Endpoint
