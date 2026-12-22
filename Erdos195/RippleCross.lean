import Erdos195.RippleWings

/-!
# A positive-density two-cut crossing criterion

At a non-resonant diameter, two independently good rank profiles
cannot coexist even in a finite box. The two opposed demands, including
all the sites witnessing them, fit in the stated box.
-/

namespace Erdos195.Ripple
open RayMerge Finset

variable {A B : Ray} {a b m : ℕ}

/-- If crossings fail, an absolute fraction of distances must fail
at the two cuts combined, or a strong frequency must have short orbit. -/
theorem alternative (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Internal A (a+m)) (cb : Internal B (b+m))
    (e : a+b = 2*m) (large : 4096 ≤ m) (nk : ¬ Knot A B (a+m) (b+m))
    (few : toll*((flaws A a m).card+(flaws B b m).card) < 2*m+1) :
    ∃ (p : Ranking) (t : ℕ) (r : ZMod (2*m+1)),
      Function.Injective p ∧ Tracks A B p ∧ OnBox p (a+m) (b+m) ∧ r ≠ 0 ∧
      threshold/2 < ‖fourier (cut (panel p b) t) r‖ ∧
      ¬ Set.InjOn (fun i : ℕ => 2^i*r) (range horizon) := by
  obtain ⟨p,hp,ht,h⟩ := local_order ha hb ca cb nk
  have E : 2*m+1 = a+b+1 := by omega
  have d := Nat.mul_le_mul_left toll (charges E rfl h ht)
  obtain ⟨t,r,hr,w,z⟩ := resonance (panel_inj hp b) (by omega : 8192 ≤ 2*m+1)
    (panel_safe E h) (double_perm rfl) (lt_of_le_of_lt d few)
  exact ⟨p,t,r,hp,ht,h,hr,w,z⟩

theorem crossing (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Internal A (a+m)) (cb : Internal B (b+m))
    (e : a+b = 2*m) (large : 4096 ≤ m) (long : Long (2 : ZMod (2*m+1)))
    (few : toll*((flaws A a m).card+(flaws B b m).card) < 2*m+1) :
    Knot A B (a+m) (b+m) := by
  by_contra nk
  obtain ⟨_,_,r,_,_,_,hr,_,n⟩ := alternative ha hb ca cb e large nk few
  exact n (long r hr)

/-- In particular, the sufficient scales include every sufficiently
large multiple of one fixed positive integer. -/
theorem rectangle (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (e : a+b = 2*m) (large : 4096 ≤ m)
    (d : lattice horizon ∣ m)
    (few : toll*((flaws A a m).card+(flaws B b m).card) < 2*m+1) :
    ∃ x x' y y', A x ≤ A x' ∧ B y ≤ B y' ∧ Ahead A B x' y ∧ Ahead B A y' x :=
  (crossing ha hb (internal ca _) (internal cb _) e large
    (long_of_lattice rfl d) few).literal

/-- Uniform in the choice of the two opposite pivots of fixed sum. -/
theorem paired (ha : Function.Injective A) (hb : Function.Injective B)
    (ca : Clean A) (cb : Clean B) (nc : NoCross A B) (e : a+b = 2*m)
    (large : 4096 ≤ m) (d : lattice horizon ∣ m) :
    2*m+1 ≤ toll*((flaws A a m).card+(flaws B b m).card) := by
  by_contra! h
  obtain ⟨x,u,y,v,i,j,f,g⟩ := rectangle ha hb ca cb e large d h
  exact nc x u y v i j f g

end Erdos195.Ripple
