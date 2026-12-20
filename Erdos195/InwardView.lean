import Erdos195.Observer
import Erdos195.Forks
import Mathlib.Data.Nat.Log

/-!
# A lattice in its original physical coordinates

For the inward-triple obstruction the exceptional region need only
contain a finite interval. All restrictions and comparisons use the
same physical axis u and the same original time function p. We can
zoom or reverse the view without changing the forbidden configurations.
-/

namespace Erdos195.Inward

/-- A simultaneous family of bounds on the physical width of a triple.
K = 0 leaves only the original aperture test. -/
def Cap (K : ℕ) (h w : ℤ) := K = 0 ∨ ∀ m : ℕ, m ≤ K → w^(2*m) ≤ h^(m+1)

/-- Fixed grid length for the sparse-step version. -/
def span (K : ℕ) : ℤ := 2^(29+Nat.log 2 (K+1))

/-- The finite list of multipliers from which all tested steps come. -/
def width (K : ℕ) (J : ℤ) := (1+2*J)*112000*(4*span K)

def ThinStep (C t : ℤ) := ∃ i : ℕ, ∃ z : ℤ, |z| ≤ C ∧ t = 2^i*z

def Test (K : ℕ) (L h w t : ℤ) :=
  if L = 0 then Cap K h w else ThinStep (width K L) t

theorem Test.double {K : ℕ} {L h w t : ℤ} (e : Test K L h w t) : Test K L h w (2*t) := by
  by_cases hl : L = 0
  · simpa only [Test,hl,ite_true] using e
  simp only [Test,hl,ite_false] at e ⊢
  obtain ⟨i,z,hz,rfl⟩ := e
  exact ⟨i+1,z,hz,by rw [pow_succ',mul_assoc]⟩

theorem Test.neg {K : ℕ} {L h w t : ℤ} (e : Test K L h w t) : Test K L h w (-t) := by
  by_cases hl : L = 0
  · simpa only [Test,hl,ite_true] using e
  simp only [Test,hl,ite_false] at e ⊢
  obtain ⟨i,z,hz,rfl⟩ := e
  exact ⟨i,-z,by rwa [abs_neg],by rw [mul_neg]⟩

/-- The window also allows a relative increase of at most 4/(K+1). -/
def Zone (u : ℤ → ℤ) (V x t : ℤ) (K : ℕ := 0) (L : ℤ := 0) :=
  (0 < t ∧ V ≤ u x ∧ (K:ℤ)*(u (x+2*t)-u x) + u (x+2*t) ≤ 5*u x ∧
    Test K L (u x) (u (x+2*t) - u x) t) ∨
  (t < 0 ∧ u x ≤ -V ∧ 5*u x ≤ (K:ℤ)*(u (x+2*t)-u x) + u (x+2*t) ∧
    Test K L (-u x) (-u (x+2*t) - -u x) t)

structure View (K : ℕ) where
  p : Ranking
  inj : Function.Injective p
  free : FourFree p
  u : ℤ → ℤ
  d : ℤ
  step : 0 < d
  add : ∀ a b, u (a+b) = u a + d*b
  V : ℤ
  pos : 1 ≤ V
  limit : ℤ
  select : limit = 0 ∨ (K ≠ 0 ∧ 12 ≤ limit)
  ban : ∀ a t, Zone u V a t K limit → p (a+2*t) < p (a+t) → p (a+t) < p a → False

namespace View
variable {K : ℕ} (v : View K) {a b x y : ℤ}

def Allows (v : View K) (J : ℤ) := v.limit = 0 ∨ J ≤ v.limit

theorem avoid (v : View 0) (a t : ℤ) :
    Zone v.u v.V a t → v.p (a+2*t) < v.p (a+t) → v.p (a+t) < v.p a → False := by
  have h := v.ban a t
  rwa [v.select.resolve_right (fun k => k.1 rfl)] at h

def R (v : View K) : RelationZ := fun a b => v.p a < v.p b

theorem line : Line v.R :=
  ⟨fun h => not_lt_of_gt h,fun h k => lt_trans h k,fun h => lt_or_gt_of_ne (v.inj.ne h)⟩

theorem rise : Cone.AscendingFree v.R := by
  intro a d _ h₁ h₂ h₃
  have hh := v.free a (a+d) h₁
  rw [show 2*(a+d)-a = a+2*d by omega, show 3*(a+d)-2*a = a+3*d by omega] at hh
  exact hh h₂ h₃

theorem mono : StrictMono v.u := by
  intro a b hab
  have hc := v.add a (b-a)
  rw [show a+(b-a) = b by omega] at hc
  have := mul_pos v.step (sub_pos.mpr hab)
  omega

theorem axis (x : ℤ) : v.u x = v.u 0 + v.d*x := by simpa using v.add 0 x

theorem third (a b : ℤ) : v.u (2*b-a) = 2*v.u b-v.u a := by
  rw [v.axis (2*b-a),v.axis b,v.axis a]; ring

theorem fourth (a b : ℤ) : v.u (3*b-2*a) = 3*v.u b-2*v.u a := by
  rw [v.axis (3*b-2*a),v.axis b,v.axis a]; ring

def down (j : ℤ) : View K where
  p := child v.p j
  inj := child_inj v.inj j
  free := child_fourFree v.free j
  u := fun x => v.u (2*x+j)
  d := v.d*2
  step := mul_pos v.step (by decide)
  add a b := by
    rw [show 2*(a+b)+j = 2*a+j+2*b by omega, v.add, mul_assoc]
  V := v.V
  pos := v.pos
  limit := v.limit
  select := v.select
  ban a t h := by
    have hh := v.ban (2*a+j) (2*t)
    unfold Zone at hh
    rw [show 2*a+j+2*(2*t) = 2*(a+2*t)+j by omega,
      show 2*a+j+2*t = 2*(a+t)+j by omega] at hh
    apply hh
    rcases h with ⟨ht,h₁,h₂,hc⟩ | ⟨ht,h₁,h₂,hc⟩
    · exact Or.inl ⟨by omega,h₁,h₂,hc.double⟩
    · exact Or.inr ⟨by omega,h₁,h₂,hc.double⟩

def flip : View K where
  p := fun x => v.p (-x)
  inj := fun _ _ he => neg_injective (v.inj he)
  free a b h := by
    have hh := v.free (-a) (-b) h
    rw [show 2*(-b)- -a = -(2*b-a) by omega, show 3*(-b)-2*(-a) = -(3*b-2*a) by omega] at hh
    exact hh
  u := fun x => -v.u (-x)
  d := v.d
  step := v.step
  add a b := by rw [neg_add, v.add, mul_neg]; omega
  V := v.V
  pos := v.pos
  limit := v.limit
  select := v.select
  ban a t h := by
    have hh := v.ban (-a) (-t)
    unfold Zone at hh
    rw [show -a+2*(-t) = -(a+2*t) by omega, show -a+ -t = -(a+t) by omega] at hh
    apply hh
    unfold Zone at h
    simp only [neg_neg] at h
    rcases h with ⟨ht,h₁,h₂,hc⟩ | ⟨ht,h₁,h₂,hc⟩
    · rw [show -v.u (-(a+2*t)) - -v.u (-a) = -(v.u (-(a+2*t))-v.u (-a)) by omega,
        mul_neg (K:ℤ)] at h₂
      exact .inr ⟨by omega,by omega,by omega,hc.neg⟩
    · rw [show -v.u (-(a+2*t)) - -v.u (-a) = -(v.u (-(a+2*t))-v.u (-a)) by omega,
        mul_neg (K:ℤ)] at h₂
      exact .inl ⟨by omega,by omega,by omega,hc.neg⟩

/-- All points seen by a given time have bounded physical magnitudes. -/
theorem fence (n : ℕ) : ∃ T : ℤ, ∀ x, v.p x < n → -T ≤ v.u x ∧ v.u x ≤ T := by
  classical
  let S := (finite_pre v.inj n).toFinset
  let m := S.sup (fun x => (v.u x).natAbs)
  refine ⟨m,fun x hx => ?_⟩
  have hx' : x ∈ S := (finite_pre v.inj n).mem_toFinset.mpr hx
  have : (v.u x).natAbs ≤ m := Finset.le_sup (f := fun z => (v.u z).natAbs) hx'
  omega

theorem unbounded (r q U : ℤ) (hq : 0 < q) :
    ∃ x : ℤ, U ≤ v.u x ∧ ∃ i : ℤ, x = r+q*i := by
  let i := max 0 (U-v.u r)
  have hi : 0 ≤ i := le_max_left _ _
  have hx := le_mul_of_one_le_left hi (show 1 ≤ q by omega)
  have hy := le_mul_of_one_le_left (mul_nonneg hq.le hi) (show 1 ≤ v.d from v.step)
  refine ⟨r+q*i,?_,i,rfl⟩
  rw [v.add]
  unfold i at *
  omega

theorem peak (n : ℕ) (Q : ℤ → Prop) (h : ∃ x, v.p x < n ∧ Q x) :
    ∃ a, v.p a < n ∧ Q a ∧ ∀ x, v.p x < n → Q x → v.u x ≤ v.u a := by
  classical
  have hf : {x | v.p x < n ∧ Q x}.Finite :=
    (finite_pre v.inj n).subset (fun _ hx => hx.1)
  have he : hf.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hf.mem_toFinset.mpr hx⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image hf.toFinset v.u he
  exact ⟨a,(hf.mem_toFinset.mp ha).1,(hf.mem_toFinset.mp ha).2,
    fun x hx hq => hm x (hf.mem_toFinset.mpr ⟨hx,hq⟩)⟩

end View
end Erdos195.Inward
