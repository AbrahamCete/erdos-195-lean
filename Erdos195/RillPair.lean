import Erdos195.RillPull
import Erdos195.RillCylinder

/-! # One side, all exponents; one factor, a whole cylinder -/

namespace Erdos195.Rill
open RayMerge

variable {A B : Ray} {K : ℕ} {d r : ℤ}

theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B) (r : ℤ) :
    Channel A r ∨ Channel B (-1-r) := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  rcases ray hp h4 r with h|h
  · refine .inl fun K hk d hd => ?_
    obtain ⟨z,ho,hz,f⟩ := h K hk d hd
    exact ⟨z,ho,by omega,east ha hk hd (by omega) ht.1 f⟩
  · refine .inr fun K hk d hd => ?_
    obtain ⟨z,ho,hz,f⟩ := h K hk d hd
    exact ⟨-z,by omega,by omega,west hb hk hd (by omega) ht.2 f⟩

def Patch (A : Ray) (K : ℕ) (r d C : ℤ) (m : ℕ) :=
  ∃ (z b : ℤ) (n : ℕ), 0 < z ∧ z ≤ C ∧ z%2 = 1 ∧ m ≤ n ∧ d*2^m ∣ b-r ∧
    ∀ c : ℤ, d*2^n ∣ c-b → Returns A K c d z

theorem patch (s : Setup K) (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (hk : 0 < K) (r d : ℤ) (hd : 0 < d) (m : ℕ) :
    Patch A K r d (price s.Z) m ∨ Patch B K (-1-r) d (price s.Z) m := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  obtain ⟨z,b,n,hz,ho,hn,h₁,h⟩ := cylinder s hp h4 hk r d hd m
  rcases lt_or_gt_of_ne (show z ≠ 0 by omega) with hneg|hpos
  · refine .inr ⟨-z,-1-b,n,by omega,by rwa [abs_of_neg hneg] at hz,by omega,hn,?_,?_⟩
    · rw [show -1-b-(-1-r)= -(b-r) by omega]
      exact dvd_neg.mpr h₁
    · intro c hc
      have hf := h (-1-c) (by rw [show -1-c-b= -(c-(-1-b)) by omega];exact dvd_neg.mpr hc)
      have := west hb hk hd hneg ht.2 hf
      rwa [show -1-(-1-c)=c by omega] at this
  · exact .inl ⟨z,b,n,hpos,by rwa [abs_of_pos hpos] at hz,ho,hn,h₁,
      fun c hc => east ha hk hd hpos ht.1 (h c hc)⟩

theorem rectangle (s : Setup K) (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (hk : 0 < K) (hd : 0 < d)
    {m : ℕ} (ea : ¬Patch A K r d (price s.Z) m) (eb : ¬Patch B K (-1-r) d (price s.Z) m) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! h
  have nc : NoCross A B := h
  exact eb ((patch s ha hb ca cb nc hk _ _ hd m).resolve_left ea)

theorem opposed (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B)
    (ea : ¬Channel A r) (eb : ¬Channel B (-1-r)) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! h
  have nc : NoCross A B := h
  exact eb ((pair ha hb ca cb nc r).resolve_left ea)

end Erdos195.Rill
