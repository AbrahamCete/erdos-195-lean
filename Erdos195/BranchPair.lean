import Erdos195.BranchGrove

/-!
# A test on the two internal orders, with no cross-order comparisons

Every positive modulus gives a family of matched ray pairs. At least
one member of each pair has the full tariff property in its own indices
and time stamps. This gives a sufficient criterion for a rectangle.
-/

namespace Erdos195.Branch
open Surge RayMerge

def strand (A : Ray) (d r : ℕ) : Ray := fun x => A (d*x+r)

def Recurrent (A : Ray) := ∀ a : ℕ → ℕ, Cheap a → ∀ J B N : ℕ,
  ∃ j x t : ℕ, J ≤ j ∧ B*2^j ≤ x ∧ 2^(a j) ≤ x ∧ 0 < t ∧ 2^j ∣ t ∧
    t*t ≤ 4*10^21*2^j*x ∧ N ≤ A (x+2*t) ∧ A (x+2*t) < A (x+t) ∧ A (x+t) < A x

variable {p : Ranking} {A B : Ray} {s b : ℤ}

private theorem pull (ha : Function.Injective A) (hs : s=1 ∨ s= -1) (hb : 0 ≤ b ∧ b ≤ 1)
    (ht : ∀ i j : ℕ, A i < A j ↔ p (s*(i+b)) < p (s*(j+b)))
    (f : Fires p s 0 1 (2*10^21*1)) : Recurrent A := by
  intro a h J K N
  obtain ⟨L,hL⟩ := Beacon.prior (clock_inj ha) (2*N)
  have hc : Cheap (fun _ => 1) := by
    apply summable_geometric_two.congr
    intro i
    rw [div_pow,one_pow,Nat.cast_one]
  obtain ⟨j,y,u,w⟩ := f _ (cheap_add h hc) J (K+L.toNat+2) 0
  let x := (s*y-b).toNat
  let t := (s*u).toNat
  have hh := w.large
  have he := w.price
  rw [pow_succ] at he
  have hh' := le_mul_of_one_le_left (show (0:ℤ) ≤ 2^j by positivity)
    (show (1:ℤ) ≤ ↑(L.toNat:ℕ)+2 by omega)
  have hx : (x:ℤ)=s*y-b := by
    have := (le_mul_of_one_le_right (by positivity) (Grid.step (k := j))).trans hh
    unfold x;omega
  have hu : (t:ℤ)=s*u := Int.toNat_of_nonneg w.forward.le
  have hk : (K:ℤ)*2^j ≤ x := by
    push_cast at hh
    rw [add_mul,add_mul] at hh
    rw [add_mul] at hh'
    have := Grid.step (k := j)
    omega
  have h₁ : (2:ℤ)^(a j) ≤ x := by
    have := Grid.step (k := a j)
    omega
  have hx' : s*((x:ℤ)+b)=y := by rw [hx,sub_add_cancel];rcases hs with rfl|rfl <;> ring
  have hu' : s*(t:ℤ)=u := by rw [hu];rcases hs with rfl|rfl <;> ring
  have hw : (t:ℤ)*t ≤ 4*10^21*2^j*x := by
    rw [show (t:ℤ)*t=u*u by rw [hu];rcases hs with rfl|rfl <;> ring]
    have := mul_le_mul_of_nonneg_left (show s*y ≤ 2*(x:ℤ) by have := Grid.step (k := a j);omega)
      (by positivity : 0 ≤ (2:ℤ)^j)
    linarith [w.cost]
  have hr : (2:ℤ)^j ∣ t := by
    rw [hu]
    exact dvd_mul_of_dvd_right (by simpa only [one_mul] using w.stride) _
  have hn := hL (x+2*t : ℕ) (by
    have := (le_mul_of_one_le_right (by positivity) (Grid.step (k := j))).trans hh
    omega)
  rw [clock_eq] at hn
  refine ⟨j,x,t,w.mesh,by exact_mod_cast hk,by exact_mod_cast h₁,by have := w.forward;omega,
    by exact_mod_cast hr,by exact_mod_cast hw,by omega,?_⟩
  rw [ht,ht,show s*((↑(x+2*t:ℕ):ℤ)+b)=y+2*u by
    push_cast;linear_combination hx'+2*hu',show s*((↑(x+t:ℕ):ℤ)+b)=y+u by
    push_cast;linear_combination hx'+hu',hx']
  exact w.back

private theorem strand_inj (ha : Function.Injective A) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    Function.Injective (strand A d r) :=
  fun _ _ he => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel (ha he))

theorem pair (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B) (nc : NoCross A B)
    (d r s : ℕ) (he : r+s+1=d) : Recurrent (strand A d r) ∨ Recurrent (strand B d s) := by
  obtain ⟨p,hp,h4,ht⟩ := (merge_iff ha hb).mpr ⟨ca,cb,nc⟩
  have hd : 0 < d := by omega
  rcases side (affine_inj hp r (by omega : (d:ℤ) ≠ 0)) (affine_fourFree h4 r d)
    0 1 (by decide) with h|h
  · left
    refine pull (strand_inj ha hd r) (.inl rfl) (b := 0) (by decide) ?_ h
    intro i j
    unfold strand
    rw [ht.1]
    simp only [right,Nat.cast_add,Nat.cast_mul,add_zero,one_mul,add_comm]
  · right
    refine pull (strand_inj hb hd s) (.inr rfl) (b := 1) (by decide) ?_ h
    intro i j
    unfold strand
    rw [ht.2]
    unfold left
    push_cast
    have z (x : ℕ) : -1-((d:ℤ)*x+s)=r+d*(-1*((x:ℤ)+1)) := by
      have hh : (r:ℤ)+s+1=d := by exact_mod_cast he
      linarith
    rw [z,z]

theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : RayMerge.Clean A) (cb : RayMerge.Clean B)
    {d r s : ℕ} (he : r+s+1=d)
    (ea : ¬Recurrent (strand A d r)) (eb : ¬Recurrent (strand B d s)) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x := by
  by_contra! h
  have nc : NoCross A B := fun x x' y y' hu hv he => h x x' y y' hu hv he
  exact eb ((pair ha hb ca cb nc d r s he).resolve_left ea)

end Erdos195.Branch
