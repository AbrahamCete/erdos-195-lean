import Erdos195.ShoalJet

/-! # Opposed phases only require a fixed number of good descendants -/

namespace Erdos195.Shoal
open Beacon Chord Branch

variable {p : Ranking} {j k : ℤ}

theorem Rich.recoil (h : Rich p) : Recoil p := by
  obtain ⟨j,f⟩ := h.phase
  obtain ⟨T,ht,hb⟩ := h.jet f
  refine ⟨j,T+1,f,by omega,?_⟩
  intro b hu he
  obtain ⟨z,hz,_,hw⟩ := hb b (by omega) he (j%2) (by have := f.bit;omega)
  exact ⟨2*b-z,by omega,hw⟩

private theorem Rich.high (h : Rich p) (f : Phase p j) (q : Phase (child p j) k) :
    ∃ T : ℤ, ∀ b M, T ≤ b → 0 ≤ M → b%2 ≠ j → (2*b+M)%4 = j+2*k →
      p (-M) < p b → p (2*b+M) < p b := by
  obtain ⟨A,ha⟩ := f.eventual
  obtain ⟨B,hb⟩ := h.late
  obtain ⟨S,hs⟩ := q.second
  refine ⟨max 1 (max S (max A B)),?_⟩
  intro b M h₀ h₁ h₂ h₃ h₄
  have := f.bit
  have := q.bit
  rw [←sub_neg_eq_add]
  apply h.rebound h₄
  simp only [sub_neg_eq_add,mul_neg]
  obtain ⟨D,hD,w⟩ := hb (2*b+M) (by omega)
  have he := (ha (3*b+2*M-1) (by omega)).mpr (by omega)
  rw [Fast,sub_add_cancel] at he
  exact w.short.leave (by omega) (by omega) (by omega) (by omega) (by decide : (0:ℤ)<2)
    (by decide) (by decide) ((hs _ (by omega) (by omega)).mpr (by omega)) he

private theorem Rich.low (h : Rich p) (r : Rich (rev p)) (f : Phase (rev p) j)
    (q : Phase (child (rev p) (1-j)) k) :
    ∃ T : ℤ, ∀ b X, T ≤ b → 3*b ≤ X → X%2=j → (b+1-j+2*k)%4=0 →
      p X < p b → p (2*b-X) < p b := by
  obtain ⟨A,ha⟩ := f.eventual
  obtain ⟨B,hb⟩ := r.late
  obtain ⟨S,hs⟩ := q.second
  refine ⟨max 3 (max (S+2) (max A B)),?_⟩
  intro b X h₀ h₁ h₂ h₃ h₄
  have := f.bit
  have := q.bit
  apply h.rebound h₄
  obtain ⟨D,hD,w⟩ := hb (X-2*b) (by omega)
  have he := (hs (2*X-3*b-2) (by omega) (by omega)).mpr (by omega)
  rw [Fast,sub_add_cancel] at he
  have ht := w.short.arrive (x := X-2*b) (y := 2*X-3*b) (by omega) (by omega) (by omega) (by omega)
    (by decide : (0:ℤ)<2) (by decide) (by decide)
    ((ha _ (by omega)).mpr (by omega)) he
  unfold rev at ht
  rwa [show -(X-2*b)=2*b-X by omega,show -(2*X-3*b)=3*b-2*X by omega] at ht

structure Shallow (p : Ranking) : Prop where
  top : Rich p
  half : ∀ i, Rich (child p i)
  eighth : ∀ i, Rich (lane p i)

theorem Shallow.ready (h : Shallow p) (g : Shallow (rev p)) : Branch.Ready p := by
  refine ⟨h.top.phase,?_,fun f => h.top.jet f⟩
  intro j f
  obtain ⟨i,u⟩ := g.top.phase
  have he : i ≠ j := by
    rintro rfl
    obtain ⟨k,hk⟩ := (h.half i).phase
    obtain ⟨l,hl⟩ := (g.half (1-i)).phase
    exact polarity h.top.inj f hk hl (h.top.high f hk) (h.top.low g.top u hl)
      (fun r => (h.eighth r).recoil) (fun r => (g.eighth r).recoil)
  have := f.bit
  have := u.bit
  rwa [show 1-j=i by omega]

end Erdos195.Shoal
