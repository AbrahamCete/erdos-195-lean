import Erdos195.FlareGale

/-! # Exact square-root witnesses or synchronized dyadic contacts -/

namespace Erdos195.Flare
open RayMerge Surge

/-- All indices and times refer to the original ray. -/
def Inward (A : Ray) : Prop :=
  ∃ C : ℕ, ∀ B N : ℕ, ∃ x d : ℕ, B ≤ x ∧ 0 < d ∧ d*d ≤ C*x ∧
    N ≤ A (x+2*d) ∧ A (x+2*d) < A (x+d) ∧ A (x+d) < A x

variable {A B : Ray}

theorem inward (ha : Function.Injective A) (ca : RayMerge.Clean A) (h : RayStorm A) :
    Inward A := by
  obtain ⟨C,hC,h⟩ := storm (clock_inj ha) (clock_free ca) h
  refine ⟨C.toNat,fun B N => ?_⟩
  obtain ⟨L,hL⟩ := Beacon.prior (clock_inj ha) (2*N)
  obtain ⟨x,d,hx,hd,hcost,he⟩ := h (max L B)
  have he' := hL (x+2*d) (by omega)
  have eq (z : ℤ) (hz : 0 ≤ z) : clock A z = 2*A z.toNat := by
    simpa only [Int.toNat_of_nonneg hz] using clock_eq A z.toNat
  have hc : d.toNat*d.toNat ≤ C.toNat*x.toNat := by
    have hh : (d.toNat:ℤ)*d.toNat ≤ C.toNat*(x.toNat:ℤ) := by
      simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg hd.le,
        Int.toNat_of_nonneg hC.le] using hcost
    exact_mod_cast hh
  unfold Tide.Desc at he
  rw [eq _ (by omega),eq _ (by omega),eq _ (by omega)] at he
  rw [eq _ (by omega)] at he'
  rw [show (x+2*d).toNat = x.toNat+2*d.toNat by omega] at he he'
  rw [show (x+d).toNat = x.toNat+d.toNat by omega] at he
  exact ⟨x.toNat,d.toNat,by omega,by omega,hc,by omega,by omega,by omega⟩

theorem ray (ha : Function.Injective A) (ca : RayMerge.Clean A) :
    (RayStorm A ∧ Inward A) ∨ ∃ r, Escape.Limit A r := by
  by_cases h : RayStorm A
  · exact .inl ⟨h,inward ha ca h⟩
  · exact .inr ((Surge.ray ha ca).resolve_left h)

theorem density {f : ℕ ≃ ℕ} (h : RayMerge.Clean f.symm) :
    (RayStorm f.symm ∧ Inward f.symm) ∨
    (Escape.Escapes f ∧ Escape.Escapes f.symm ∧
      ∃! r, Escape.Limit f.symm r ∧ Escape.Concentrated f r) :=
  (Surge.density h).imp_left fun w => ⟨w,inward f.symm.injective h w⟩

/-- Neither a one-sided priority convention nor a rank growth rate is imposed. -/
theorem coupled (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B) :
    (RayStorm A ∧ Inward A) ∨ (RayStorm B ∧ Inward B) ∨ Locked A B := by
  rcases Surge.pair ha hb ca cb nc with h|h|h
  · exact .inl ⟨h,inward ha ca h⟩
  · exact .inr (.inl ⟨h,inward hb cb h⟩)
  · exact .inr (.inr h)

theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (ea : ¬Inward A) (eb : ¬Inward B)
    (f : ¬Locked A B) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x :=
  Surge.rectangle ha hb ca cb (fun h => ea (inward ha ca h)) (fun h => eb (inward hb cb h)) f

end Erdos195.Flare
