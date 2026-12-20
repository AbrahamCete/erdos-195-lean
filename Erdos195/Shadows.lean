import Erdos195.Signal

/-!
# At most one inversion per node on each of the two finite rays

Two different terminal points in a child cannot both be on the same
side of all probes from that child: split the points, then probe the
opposite bit of one of them inside the smaller node. Probes beyond the
entire old support but within distance 3M suffice.
-/

namespace Erdos195.Cascade.Beam

variable {s : Beam} {p : Ranking} {n : ℕ} {R : RelationZ} {M e f : ℤ}

theorem probe (M c d j : ℤ) (hd : 0 < d) :
    ∃ z : ℤ, z%2 = j%2 ∧ M < c+d*z ∧ c+d*z ≤ M+2*d := by
  let a := M-(c+d*j)
  let t := a/(2*d)
  have he : c+d*(j+2*(t+1)) = c+d*j+2*d*t+2*d := by ring
  have hh : a%(2*d)+2*d*t = a := Int.emod_add_mul_ediv _ _
  have := Int.emod_nonneg a (by omega : 2*d ≠ 0)
  have := Int.emod_lt_of_pos a (by omega : 0 < 2*d)
  exact ⟨j+2*(t+1),by omega,by unfold a at *; omega,by unfold a at *; omega⟩

theorem reach (he : e = 1 ∨ e = -1) (M c d j : ℤ) (hd : 0 < d)
    (hu : ∀ x, s.u x = c+d*x) :
    ∃ z : ℤ, z%2 = j%2 ∧ M < e*s.u z ∧ e*s.u z ≤ M+2*d := by
  obtain ⟨z,hz,hz',hz''⟩ := probe M (e*c) d j hd
  refine ⟨e*z,by rcases he with rfl | rfl <;> omega,?_⟩
  rw [hu,show e*(c+d*(e*z)) = e*c+d*z by rcases he with rfl | rfl <;> ring]
  exact ⟨hz',hz''⟩

def EndPoint (s : Beam) (R : RelationZ) (M e : ℤ) (P : Prop) (x : ℤ) : Prop :=
  x ∉ s.S ∧ 0 < e*s.u x ∧ e*s.u x ≤ M ∧
  ∀ z, z%2 = x%2 → M < e*s.u z → e*s.u z ≤ 3*M → (R (s.u x) (s.u z) ↔ P)

theorem EndPoint.unique (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1)
    {P : Prop} {x y : ℤ} (hx : s.EndPoint R M e P x) (hy : s.EndPoint R M e P y)
    (hp : x%2 = y%2) : x = y := by
  classical
  by_contra hne
  obtain ⟨k,r,a,b,_,_,hab,rfl,rfl⟩ := first_split _ _ hne
  let t := s.seen k r
  have ht : t.Sound p n := h.seen k r
  have hax : 0 < e*t.u a ∧ e*t.u a ≤ M := ⟨hx.2.1,hx.2.2.1⟩
  have hby : 0 < e*t.u b ∧ e*t.u b ≤ M := ⟨hy.2.1,hy.2.2.1⟩
  obtain ⟨c,d,hd,hu⟩ := ht.slope
  have small : d ≤ M := by
    have le (i j : ℤ) (hij : i < j) : t.u i+d ≤ t.u j := by
      have := mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hd.le
      rw [mul_add,mul_one] at this
      rw [hu,hu]
      omega
    rcases lt_or_gt_of_ne (by omega : a ≠ b) with hab' | hab'
    · have := le _ _ hab'; rcases he with rfl | rfl <;> omega
    · have := le _ _ hab'; rcases he with rfl | rfl <;> omega
  have hk : 1 ≤ k := by
    by_contra! hz
    rw [show k = 0 by omega,pow_zero,one_mul,one_mul] at hp
    omega
  have same (i j : ℤ) : (2^k*i+r)%2 = (2^k*j+r)%2 := by
    obtain ⟨z,hz⟩ := pow_dvd_pow (2:ℤ) hk
    rw [hz,pow_one,mul_assoc,mul_assoc]
    omega
  obtain ⟨g,hg⟩ := ht.signal w he
  have := hg.lo
  have := hg.hi
  let m := if P then g else 1-g
  obtain ⟨z,hz,hz',hz''⟩ := reach (s := t) he M c d m hd hu
  have contra (i : ℤ) (hi : s.EndPoint R M e P (2^k*i+r)) (hiz : i%2 ≠ z%2) :
      False := by
    have hh := hi.2.2.2 (2^k*z+r) (same _ _) hz' (by
      change e*t.u z ≤ _
      omega)
    have hx : 0 < e*t.u i ∧ e*t.u i ≤ M := ⟨hi.2.1,hi.2.2.1⟩
    have hl : Lit M (e*t.u i) (e*t.u z) := ⟨hx.1,by omega,hz',Or.inr (by omega)⟩
    have eq := (hg.inspect i z hi.1 hl hiz).symm.trans hh
    by_cases hP : P
    · simp [m,hP] at hz
      have := eq.mpr hP
      omega
    · simp [m,hP] at hz
      exact hP (eq.mp (by omega))
  by_cases ha : a%2 = z%2
  · exact contra b hy (by omega)
  · exact contra a hx ha

def Shadow (s : Beam) (R : RelationZ) (M e f x y : ℤ) : Prop :=
  x ∉ s.S ∧ y ∉ s.S ∧ 0 < e*s.u x ∧ e*s.u x < e*s.u y ∧
  3*(e*s.u y)-2*(e*s.u x) ≤ 9*M ∧ x%2 = f ∧ y%2 ≠ f ∧ R (s.u y) (s.u x)

theorem Shadow.ends (w : Lab p n R M) (hf : s.Signal R M e f) {x y : ℤ}
    (h : s.Shadow R M e f x y) :
    s.EndPoint R M e False x ∧ s.EndPoint R M e True y := by
  obtain ⟨hx,hy,hx',hxy,hu,hxf,hyf,hr⟩ := h
  have hm : e*s.u y ≤ M := by
    by_contra! hl
    exact w.order.asymm hr ((hf.inspect x y hx ⟨hx',hxy,hl,Or.inr hu⟩ (by omega)).mpr hxf)
  refine ⟨⟨hx,hx',by omega,?_⟩,⟨hy,by omega,hm,?_⟩⟩
  · intro z hz h₁ h₂
    refine iff_false_intro (fun h => ?_)
    exact hyf ((hf.inspect y z hy ⟨by omega,by omega,h₁,Or.inr (by omega)⟩ (by omega)).mp
      (w.order.trans hr h))
  · intro z hz h₁ h₂
    exact iff_true_intro (w.order.trans hr
      ((hf.inspect x z hx ⟨hx',by omega,h₁,Or.inr (by omega)⟩ (by omega)).mpr hxf))

theorem Signal.exception (h : s.Sound p n) (w : Lab p n R M) (he : e = 1 ∨ e = -1)
    (hf : s.Signal R M e f) :
    ∃ X Y : ℤ, ∀ x y, s.Shadow R M e f x y → x = X ∧ y = Y := by
  by_cases hex : ∃ a b, s.Shadow R M e f a b
  · obtain ⟨a,b,hab⟩ := hex
    refine ⟨a,b,?_⟩
    intro x y hxy
    have hx := hxy.ends w hf
    have ha := hab.ends w hf
    have := hxy.2.2.2.2.2
    have := hab.2.2.2.2.2
    exact ⟨EndPoint.unique h w he hx.1 ha.1 (by omega),
      EndPoint.unique h w he hx.2 ha.2 (by omega)⟩
  · exact ⟨0,0,fun x y h => (hex ⟨x,y,h⟩).elim⟩

end Erdos195.Cascade.Beam
