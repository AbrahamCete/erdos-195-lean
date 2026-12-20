import Erdos195.EscapeClimb

/-!
# Escape or inward triples on a single ray

Only the forward orientation of four-term progressions is excluded.
No second ray, comparison across the origin, or bound on the growth of
the ranking is assumed.
-/

namespace Erdos195

namespace Escape

def Forward (p : ℕ → ℕ) : Prop :=
  ∀ a t : ℕ, 0 < t → p a < p (a+t) → p (a+t) < p (a+2*t) →
    p (a+2*t) < p (a+3*t) → False

/-- All the sets {x | p(x) ≤ D x} approach the same 2-adic point. -/
def Limit (p r : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, r k < 2^k ∧ r (k+1)%2^k = r k ∧
    ∀ D : ℕ, ∃ T : ℕ, ∀ x : ℕ, T ≤ x → p x ≤ D*x → x%2^k = r k

/-- Asymptotic local occupancy bounded simultaneously for all fixed
window widths and all fixed linear budgets. -/
def Sparse (p : ℕ → ℕ) (M : ℕ) : Prop :=
  ∀ D H : ℕ, ∃ T : ℕ, ∀ a : ℕ, T ≤ a → ∀ s : Finset ℕ,
    (∀ x ∈ s, a ≤ x ∧ x ≤ a+H ∧ p x ≤ D*x) → s.card ≤ M

theorem grow {p : ℕ → ℕ} (hp : Function.Injective p)
    (h : Forward p)
    : ∃ q : Ranking, Function.Injective q ∧ Up q ∧
      ∀ i : ℕ, q i = 2*p i := by
  let q : Ranking := fun i => if 0 ≤ i then 2*p i.toNat else 2*i.natAbs+1
  have hi : Function.Injective q := by
    intro i j he
    unfold q at he
    split_ifs at he
    · have := hp (show p i.toNat = p j.toNat by omega)
      omega
    all_goals omega
  have hh : Up q := by
    intro a t ha ht h₁ h₂ h₃
    have e (i : ℕ) : q (a+i*t) = 2*p (a.toNat+i*t.toNat) := by
      have := mul_nonneg (show (0:ℤ) ≤ i by omega) ht.le
      have he : a+(i:ℤ)*t = (↑(a.toNat+i*t.toNat):ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg ht.le]
      rw [he]
      simp only [q,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast]
    have e₀ := e 0
    have e₁ := e 1
    have e₂ := e 2
    have e₃ := e 3
    norm_num at e₀ e₁ e₂ e₃
    exact h a.toNat t.toNat (by omega) (by omega) (by omega) (by omega)
  exact ⟨q,hi,hh,fun i => by simp [q]⟩

variable {p : ℕ → ℕ} {q : Ranking} {M : ℕ}

theorem Funnel.limit (hf : Funnel q) (e : ∀ i : ℕ, q i = 2*p i) :
    ∃ r, Limit p r := by
  obtain ⟨r,hr⟩ := hf
  refine ⟨fun k => (r k).toNat,fun k => ?_⟩
  obtain ⟨hl,hu,he,hc⟩ := hr k
  have ha := (hr (k+1)).1
  refine ⟨?_,?_,fun D => ?_⟩
  · have hh := Int.toNat_of_nonneg hl
    exact_mod_cast (show (((r k).toNat:ℤ)) < 2^k by omega)
  · have hh : (((r (k+1)).toNat:ℤ))%2^k = ((r k).toNat:ℤ) := by
      rwa [Int.toNat_of_nonneg hl,Int.toNat_of_nonneg ha]
    exact_mod_cast hh
  · obtain ⟨T,ht⟩ := hc (2*D)
    refine ⟨T.toNat,fun x hx hp => ?_⟩
    have hu' : (q x:ℤ) ≤ (↑(2*D):ℤ)*x := by
      rw [e]
      exact_mod_cast (show 2*p x ≤ 2*D*x by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hp)
    have hd := ht x (by omega) hu'
    have hh := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hd)
    rw [Int.emod_eq_of_lt hl hu,← Int.toNat_of_nonneg hl] at hh
    exact_mod_cast hh

theorem Cluster.sparse (hc : Cluster q M) (e : ∀ i : ℕ, q i = 2*p i) :
    Sparse p M := by
  intro D H
  obtain ⟨T,ht⟩ := hc (2*D) H
  refine ⟨T.toNat,fun a ha s hs => ?_⟩
  rw [← Finset.card_image_of_injective s (show Function.Injective (fun i : ℕ => (i:ℤ))
    from fun i j he => by simpa using he)]
  apply ht a (by omega)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h₁,h₂,h₃⟩ := hs y hy
  refine ⟨by omega,by omega,?_⟩
  rw [e]
  exact_mod_cast (show 2*p y ≤ 2*D*y by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h₃)

theorem descend (e : ∀ i : ℕ, q i = 2*p i) {B n : ℕ} {x t : ℤ}
    (hx : (B:ℤ) < x) (ht : 0 < t)
    (hn : 2*n ≤ q (x+2*t)) (h₁ : q (x+2*t) < q (x+t)) (h₂ : q (x+t) < q x) :
    n ≤ p (x.toNat+2*t.toNat) ∧ p (x.toNat+2*t.toNat) < p (x.toNat+t.toNat) ∧
      p (x.toNat+t.toNat) < p x.toNat := by
  have a := e x.toNat
  have b := e (x.toNat+t.toNat)
  have c := e (x.toNat+2*t.toNat)
  rw [show (x.toNat:ℤ) = x by omega] at a
  rw [show (↑(x.toNat+t.toNat):ℤ) = x+t by omega] at b
  rw [show (↑(x.toNat+2*t.toNat):ℤ) = x+2*t by omega] at c
  omega

end Escape

open Escape

theorem escape_or_square {p : ℕ → ℕ} (hp : Function.Injective p) (h : Forward p) :
    (∃ r, Limit p r) ∨ ∃ C : ℕ, ∀ B n : ℕ, ∃ x t : ℕ, B < x ∧ 0 < t ∧ t*t ≤ C*x ∧
      n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  obtain ⟨q,hi,hq,e⟩ := grow hp h
  by_cases hf : Funnel q
  · exact .inl (hf.limit e)
  obtain ⟨C,hC⟩ := square hi hq hf
  refine .inr ⟨C,fun B n => ?_⟩
  obtain ⟨x,t,hx,ht,hw,hn,h₁,h₂⟩ := hC B (2*n)
  refine ⟨x.toNat,t.toNat,by omega,by omega,?_,descend e hx ht hn h₁ h₂⟩
  rw [← Int.toNat_of_nonneg ht.le,← Int.toNat_of_nonneg (show 0 ≤ x by omega)] at hw
  exact_mod_cast hw


namespace Escape

/-- A finite tree of parity splits, with a single limiting 2-adic
direction for the linear contacts in each leaf's own coordinates. -/
inductive Canopy : (ℕ → ℕ) → Prop where
  | one {p r : ℕ → ℕ} : Limit p r → Canopy p
  | split {p : ℕ → ℕ} : Canopy (fun x => p (2*x)) → Canopy (fun x => p (2*x+1)) → Canopy p

theorem Bundle.canopy {q : Ranking} (h : Bundle q) {p : ℕ → ℕ}
    (e : ∀ i : ℕ, q i = 2*p i) : Canopy p := by
  induction h generalizing p with
  | one hf =>
    obtain ⟨_,hr⟩ := hf.limit e
    exact .one hr
  | split _ _ ih ih' =>
    refine .split (ih ?_) (ih' ?_)
    · intro i
      simpa only [child,add_zero,Nat.cast_mul,Nat.cast_ofNat] using e (2*i)
    · intro i
      simpa only [child,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using e (2*i+1)

def Coherent (r : ℕ → ℕ) := ∀ i, r i < 2^i ∧ r (i+1)%2^i = r i

/-- The same branch works at every aperture. The factor may depend
on the aperture, never on depth, space or time. -/
def Recurrent (p r : ℕ → ℕ) :=
  ∀ K : ℕ, ∃ z : ℕ, 0 < z ∧ z ≤ 2^55*(K+1) ∧ z%2 = 1 ∧
  ∀ B n m : ℕ, ∃ x k : ℕ, B < x ∧ m ≤ k ∧ x%2^m = r m ∧ let t := 2^k*z
    2*K*t ≤ x ∧ n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x

/-- A square-root conclusion in each cylinder on the same path.
The constant is allowed to depend on the depth. -/
def Rooted (p r : ℕ → ℕ) :=
  ∀ m : ℕ, ∃ C : ℕ, ∀ B n : ℕ, ∃ x t : ℕ, B < x ∧ 0 < t ∧
    x%2^m = r m ∧ 2^m ∣ t ∧ t*t ≤ C*x ∧
    n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x

variable {q : Ranking} {r : ℕ → ℤ} {p : ℕ → ℕ}

theorem Path.coherent (w : Path q r) : Coherent (fun i => (r i).toNat) := by
  intro i
  have hh := (w.bound i).2
  have he := w.link i
  rw [← Int.toNat_of_nonneg (w.bound i).1] at hh he
  rw [← Int.toNat_of_nonneg (w.bound (i+1)).1] at he
  exact ⟨by exact_mod_cast hh,by exact_mod_cast he⟩

theorem Path.recurrent (hwpath : Path q r) (hi : Function.Injective q) (hq : Up q)
    (e : ∀ i : ℕ, q i = 2*p i) : Recurrent p (fun i => (r i).toNat) := by
  intro K
  obtain ⟨z,hz,hu,ho,hr⟩ := hwpath.fixed hi hq K
  rw [← Int.toNat_of_nonneg hz.le] at hu
  refine ⟨z.toNat,by omega,by exact_mod_cast hu,by omega,fun B n m => ?_⟩
  obtain ⟨x,k,hx,hk,hm,hw,hn,h₁,h₂⟩ := hr B (2*n) m
  have ht : 0 < 2^k*z := by positivity
  have hd := descend e hx ht hn h₁ h₂
  rw [show (2^k*z : ℤ).toNat = 2^k*z.toNat by
    apply Int.ofNat_inj.mp; push_cast
    rw [Int.toNat_of_nonneg ht.le,Int.toNat_of_nonneg hz.le]] at hd
  refine ⟨x.toNat,k,by omega,hk,?_,?_,hd⟩
  · rw [← Int.toNat_of_nonneg (show 0 ≤ x by omega),← Int.toNat_of_nonneg (hwpath.bound m).1] at hm
    exact_mod_cast hm
  rw [← Int.toNat_of_nonneg hz.le,← Int.toNat_of_nonneg (show 0 ≤ x by omega)] at hw
  exact_mod_cast hw

theorem Path.rooted (w : Path q r) (hi : Function.Injective q) (hq : Up q)
    (e : ∀ i : ℕ, q i = 2*p i) : Rooted p (fun i => (r i).toNat) := by
  intro m
  have hr := (w.bound m).1
  obtain ⟨C,hC⟩ := square (zoom_inj hi m _) (hq.zoom m hr) (fun hf => w.bad m (.one hf))
  refine ⟨2^m*C,fun B n => ?_⟩
  obtain ⟨x,t,hx,ht,hu,hn,h₁,h₂⟩ := hC B (2*n)
  let d : ℤ := 2^m
  let y := d*x+r m
  have hd : 1 ≤ d := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
  have hd' : 0 < d := by omega
  have hy : (B:ℤ) < y := by
    have := le_mul_of_one_le_left (show 0 ≤ x by omega) hd
    unfold y; omega
  have ht' : 0 < d*t := by positivity
  have hmod : y%d = r m := by
    rw [show y = r m + d*x by unfold y; ring,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt hr (w.bound m).2
  have hc : d*t*(d*t) ≤ d*C*y := by
    calc
      _ = d*d*(t*t) := by ring
      _ ≤ d*d*(C*x) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = d*C*(d*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold y; omega) (by positivity)
  have a : y+2*(d*t) = d*(x+2*t)+r m := by unfold y; ring
  have b : y+d*t = d*(x+t)+r m := by unfold y; ring
  have hw := descend e hy ht' (by rwa [a]) (by rw [a,b]; exact h₁) (by rw [b]; exact h₂)
  refine ⟨y.toNat,(d*t).toNat,by omega,by omega,?_,?_,?_,hw⟩
  · rw [← Int.toNat_of_nonneg (show 0 ≤ y by omega),← Int.toNat_of_nonneg hr] at hmod
    unfold d at hmod
    exact_mod_cast hmod
  · have hh : (2:ℤ)^m ∣ (↑(d*t).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg ht'.le]; exact dvd_mul_right _ _
    exact_mod_cast hh
  · rw [← Int.toNat_of_nonneg ht'.le,← Int.toNat_of_nonneg (show 0 ≤ y by omega)] at hc
    unfold d at hc
    exact_mod_cast hc

end Escape

/-- Finite escape versus two forms of inward recurrence on one
coherent path. The alternatives need not be exclusive. -/
theorem escape_tree {p : ℕ → ℕ} (hp : Function.Injective p) (h : Forward p) :
    (Canopy p ∧ ∃ M, Sparse p M) ∨ ∃ r, Coherent r ∧ Recurrent p r ∧ Rooted p r := by
  obtain ⟨q,hi,hq,e⟩ := grow hp h
  by_cases hf : Bundle q
  · obtain ⟨M,hh⟩ := hf.cluster
    exact .inl ⟨hf.canopy e,M,hh.sparse e⟩
  obtain ⟨r,w⟩ := branch hf
  exact .inr ⟨_,w.coherent,w.recurrent hi hq e,w.rooted hi hq e⟩

theorem escape_or_fixed {p : ℕ → ℕ} (hp : Function.Injective p) (h : Forward p) (K : ℕ) :
    (∃ M, Sparse p M) ∨ ∃ z : ℕ, 0 < z ∧ z ≤ 2^55*(K+1) ∧ z%2 = 1 ∧
    ∀ B n m : ℕ, ∃ x k : ℕ, B < x ∧ m ≤ k ∧ let t := 2^k*z
      2*K*t ≤ x ∧ n ≤ p (x+2*t) ∧ p (x+2*t) < p (x+t) ∧ p (x+t) < p x := by
  rcases escape_tree hp h with ⟨_,he⟩ | ⟨_,_,hr,_⟩
  · exact .inl he
  obtain ⟨z,hz,hu,ho,hw⟩ := hr K
  refine .inr ⟨z,hz,hu,ho,fun B n m => ?_⟩
  obtain ⟨x,k,hx,hk,_,ht⟩ := hw B n m
  exact ⟨x,k,hx,hk,ht⟩

end Erdos195
