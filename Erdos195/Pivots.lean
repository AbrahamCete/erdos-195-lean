import Erdos195.Fan

/-!
# A finite fan of residue maxima

At depth four, take the two `slow-fast-slow-*` residues. They see the
same low points, and their reflections at the two maxima give both
lifts of each fast residue modulo 32. The two `slow-fast-fast-*`
residues supply a three-step separation from `fast-slow-slow-*`.
-/

namespace Erdos195.Packets.Fan

variable {e : Preference} {S : Set ℤ} {T x y a b r : ℤ}

def F (e : Preference) : ℤ := e 0 0 % 2

def Late (e : Preference) (x : ℤ) : Prop :=
  x%2 ≠ F e ∧ (x/2)%2 ≠ e 1 (x%2)%2

theorem F_bound (e : Preference) : 0 ≤ F e ∧ F e < 2 := by unfold F; omega

theorem at_zero (hx : x%2 = F e) (hy : y%2 ≠ F e) : Earlier e x y :=
  ⟨(root_lt _ (by omega)).mpr hx,by omega⟩

theorem at_one (he : x%2 = y%2) (hx : (x/2)%2 = e 1 (x%2)%2)
    (hy : (x/2)%2 ≠ (y/2)%2) : Earlier e x y := by
  refine ⟨?_,by omega⟩
  have hh := (code_split e 1 (x%2) hy).mpr
    (hx.trans (bit_canonical e 1 (by omega) (by norm_num; omega)).symm)
  rwa [show (2:ℤ)^1*(x/2)+x%2 = x by norm_num; omega,
    show (2:ℤ)^1*(y/2)+x%2 = y by norm_num; omega] at hh

theorem at_two (he : x%4 = y%4) (hx : (x/4)%2 = e 2 (x%4)%2)
    (hy : (x/4)%2 ≠ (y/4)%2) : Earlier e x y := by
  refine ⟨?_,by omega⟩
  have hh := (code_split e 2 (x%4) hy).mpr
    (hx.trans (bit_canonical e 2 (by omega) (by norm_num; omega)).symm)
  rwa [show (2:ℤ)^2*(x/4)+x%4 = x by norm_num; omega,
    show (2:ℤ)^2*(y/4)+x%4 = y by norm_num; omega] at hh

/-- The first two residue bits are slow and fast, respectively. -/
def Pivot (e : Preference) (x : ℤ) : Prop :=
  x%2 ≠ F e ∧ (x/2)%2 = e 1 (x%2)%2

theorem Pivot.lift (hx : Pivot e x) (h : y%4 = x%4) : Pivot e y := by
  obtain ⟨h₁,h₂⟩ := hx
  exact ⟨by omega,by rw [show y%2 = x%2 by omega]; omega⟩

theorem Pivot.early (hx : Pivot e x) (hy : Late e y) : Earlier e x y := by
  have := F_bound e
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  rw [show y%2 = x%2 by omega] at h₄
  exact at_one (by omega) h₂ (by omega)

theorem Pivot.after (hx : Pivot e x) (ha : a%2 = F e) :
    Earlier e x (3*x-2*a) :=
  at_one (by omega) hx.2 (by
    have := hx.1
    have h : (3*x-2*a)/2 = x/2 + x-a := by omega
    rw [h]; omega)

structure Peak (S : Set ℤ) (r b : ℤ) : Prop where
  mem : b ∈ S
  mod : b%16 = r%16
  top : ∀ z ∈ S, z%16 = b%16 → z ≤ b

theorem peak (hf : S.Finite) (hl : Low S T) (h : Law e S)
    (hb : b ∈ S) (hb' : 2*T < b) (hr : Earlier e r b) :
    ∃ B, Peak S r B ∧ 2*b-T ≤ B := by
  obtain ⟨c,hc,hc',hcb⟩ := outrun hf hl h hb hb' hr
  obtain ⟨B,hB,hB',hbc,hm⟩ := top (W := fun x => x%16 = r%16) hf hc hc'
  exact ⟨B,⟨hB,hB',fun z hz he => hm z hz (he.trans hB')⟩,by omega⟩

/-- The next child can be required to have a point slow at both levels. -/
theorem late_exists (e : Preference) : ∃ z, Late e z := by
  let s := 1 - F e
  let t := 1 - e 1 s % 2
  have hs : 0 ≤ s ∧ s ≤ 1 := by have := F_bound e; unfold s; omega
  have ht : 0 ≤ t ∧ t ≤ 1 := by unfold t; omega
  refine ⟨2*t+s,?_,?_⟩
  · have := F_bound e; unfold s; omega
  · rw [show (2*t+s)%2 = s by omega]; unfold t; omega

/-- Two distinct residues of type slow-fast-fast precede a specified
slow-fast-slow peak. Their order at the fourth bit is immaterial. -/
theorem bridge (e : Preference) :
    ∃ q u v, Pivot e q ∧ Earlier e u v ∧ Earlier e v q ∧
      Earlier e v (q+8) ∧ u%2 ≠ F e := by
  let s := 1 - F e
  let z := 2*(e 1 s % 2)+s
  let t := e 2 z % 2
  let q := 4*(1-t)+z
  let w := 4*t+z
  have := F_bound e
  have hs : 0 ≤ s ∧ s ≤ 1 := by unfold s; omega
  have hz : 0 ≤ z ∧ z ≤ 3 := by unfold z; omega
  have ht : 0 ≤ t ∧ t ≤ 1 := by unfold t; omega
  have hq : Pivot e q := by
    have h₁ : q%2 = s := by unfold q z; omega
    unfold Pivot
    rw [h₁]
    exact ⟨by unfold s; omega,by unfold q z; omega⟩
  have hw (a b : ℤ) (ha : a%8 = w%8) (hb : b%8 = q%8) : Earlier e a b := by
    have h : a%4 = z := by unfold w at ha; omega
    apply at_two
    · unfold q at hb; omega
    · rw [h]; unfold w t at ha; omega
    · unfold w at ha; unfold q at hb; omega
  have hw' : w%2 = s := by unfold w z; omega
  rcases Ray.code_cases (show w ≠ w+8 by omega) e with u | u
  · exact ⟨q,w,w+8,hq,⟨u,by omega⟩,hw _ _ (by omega) rfl,hw _ _ (by omega) (by omega),
      by have := hq.1; unfold s at hw'; omega⟩
  · exact ⟨q,w+8,w,hq,⟨u,by omega⟩,hw _ _ rfl rfl,hw _ _ rfl (by omega),
      by unfold s at hw'; omega⟩

end Erdos195.Packets.Fan
