import Erdos195.BeaconFace

/-!
# The reflected stock argument without any four-term hypothesis

Compare `InwardStock`. Here no monotonicity of a whole ray is assumed:
the only comparisons used are from the orientation at the split.
-/

namespace Erdos195.Beacon.Seat

variable {V R : ℤ}

def Net (v : Seat V R) (n : ℕ) (Q : ℤ → Prop) (k : ℕ) :=
  ∀ r : ℤ, ∃ a : ℤ, v.p a < n ∧ Q (v.u a) ∧ ∃ i : ℤ, a = r+2^k*i

def Floor (v : Seat V R) (n : ℕ) (T : ℤ) := ∀ a, v.p a < n → -T ≤ v.u a

abbrev Low (v : Seat V R) (n : ℕ) (T : ℤ) := v.Net n (fun x => V ≤ x ∧ x ≤ T)
abbrev High (v : Seat V R) (n : ℕ) (H : ℤ) := v.Net n (fun x => H ≤ x)

variable {v : Seat V R} {n k m : ℕ} {T j b H : ℤ} {Q : ℤ → Prop}

theorem Floor.weaken (h : v.Floor n T) {U : ℤ} (he : T ≤ U) : v.Floor n U :=
  fun _ hx => le_trans (neg_le_neg he) (h _ hx)

theorem Floor.down (h : v.Floor n T) (j : ℤ) : (v.down j).Floor n T :=
  fun _ hx => h _ hx

theorem Net.weaken (h : v.Net n Q k) (hm : m ≤ k) :
    v.Net n Q m := by
  intro r
  obtain ⟨a,ha,hq,i,hi⟩ := h r
  refine ⟨a,ha,hq,2^(k-m)*i,?_⟩
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hm]
  exact hi

theorem Net.down (h : v.Net n Q (k+1)) (j : ℤ) : (v.down j).Net n Q k := by
  intro r
  obtain ⟨a,ha,hq,i,hi⟩ := h (2*r+j)
  rw [show a = 2*(r+2^k*i)+j by rw [hi,pow_succ]; ring] at ha hq
  exact ⟨r+2^k*i,ha,hq,i,rfl⟩

theorem Net.time (h : v.Net n Q k) (he : n ≤ m) : v.Net m Q k := by
  intro r
  obtain ⟨a,ha,hq,hi⟩ := h r
  exact ⟨a,ha.trans_le he,hq,hi⟩

theorem Net.pick (h : v.Net n Q k) (hk : 1 ≤ k) (hj : 0 ≤ j ∧ j < 2) :
    ∃ a : ℤ, v.p a < n ∧ Q (v.u a) ∧ a%2 = j := by
  obtain ⟨a,ha,hq,i,hi⟩ := h.weaken hk j
  exact ⟨a,ha,hq,by norm_num at hi; omega⟩

theorem stock (v : Seat V R) (k : ℕ) : ∃ T : ℤ, ∃ t : ℕ, v.Low t T k := by
  classical
  let q : ℤ := 2^k
  have hq : 0 < q := by unfold q; positivity
  choose a ha he using (fun r => v.unbounded r q V hq)
  let S := Finset.Icc 0 (q-1)
  let T := S.sup (fun r => (v.u (a r)).natAbs)
  let t := S.sup (fun r => v.p (a r))
  refine ⟨T,t+1,fun r => ?_⟩
  have hr : r%q ∈ S := Finset.mem_Icc.mpr
    ⟨Int.emod_nonneg _ hq.ne',by have := Int.emod_lt_of_pos r hq; omega⟩
  have hm : (v.u (a (r%q))).natAbs ≤ T :=
    Finset.le_sup (f := fun z => (v.u (a z)).natAbs) hr
  have ht : v.p (a (r%q)) ≤ t := Finset.le_sup (f := fun z => v.p (a z)) hr
  obtain ⟨i,hi⟩ := he (r%q)
  refine ⟨a (r%q),by omega,⟨ha _,by omega⟩,i-r/q,?_⟩
  change _ = r+q*(i-r/q)
  rw [hi,mul_sub]
  have := Int.emod_add_mul_ediv r q
  omega

theorem High.lower (h : v.High n H k) (hm : T ≤ H) : v.High n T k := by
  intro r
  obtain ⟨a,ha,hu,he⟩ := h r
  exact ⟨a,ha,hm.trans hu,he⟩

def Returns (v : Seat V R) (n : ℕ) (T j b : ℤ) := ∀ a, v.p a < n →
  V ≤ v.u a ∧ v.u a ≤ T → a%2 = j → v.p (2*b-a) < n

theorem images_at {t : ℕ} (h : v.Low t T (k+1)) (hj : 0 ≤ j ∧ j < 2)
    (hb : H ≤ v.u b) (hr : ∀ a, v.p a < t → V ≤ v.u a ∧ v.u a ≤ T →
      a%2 = j → v.p (2*b-a) < n) :
    (v.down j).High n (2*H-T) k := by
  intro r
  obtain ⟨a,ha,hu,i,he⟩ := h (2*b-(2*r+j))
  have hh : a = 2*b-(2*r+j)+2*(2^k*i) := by rw [he,pow_succ]; ring
  have ht := hr a ha hu (by omega)
  let x := r+2^k*(-i)
  have he' : 2*x+j = 2*b-a := by unfold x; rw [mul_neg]; omega
  refine ⟨x,?_,?_, -i,rfl⟩
  · change v.p (2*x+j) < n
    rwa [he']
  · change 2*H-T ≤ v.u (2*x+j)
    rw [he',v.third]
    omega

theorem images (h : v.Low n T (k+1)) (hj : 0 ≤ j ∧ j < 2)
    (hb : H ≤ v.u b) (hr : v.Returns n T j b) :
    (v.down j).High n (2*H-T) k := images_at h hj hb hr

theorem Low.scale (h : v.Low n T k) : V ≤ T := by
  obtain ⟨_,_,⟨he,hf⟩,_⟩ := h 0
  exact he.trans hf

theorem returns (h : v.Low n T k) (hv : 1 ≤ V) (hr : 4 ≤ R)
    (hf : v.Floor n T) (f : Faces v.p v.u V R j)
    (hb : v.p b < n) (he : b%2 ≠ j) (hh : R*T ≤ v.u b) : v.Returns n T j b := by
  rintro a ha ⟨h₁,h₂⟩ ho
  have hw := f a b ho he (.inl ⟨h₁,(mul_le_mul_of_nonneg_left h₂ (by omega)).trans hh⟩)
  rcases lt_or_gt_of_ne (v.inj.ne (show a ≠ b by omega)) with ht|ht
  · exact (hw.1 ht).trans hb
  have hl := hf _ ((hw.2 ht).trans ha)
  rw [v.third] at hl
  have := mul_le_mul_of_nonneg_right hr (show 0 ≤ T by have := Low.scale h; omega)
  omega

theorem multiply (hv : 1 ≤ V) (hr : 4 ≤ R) (h : v.Low n T k)
    (hh : v.High n H k) (hf : v.Floor n T) (hs : R*T ≤ H) :
    ∃ a : ℤ, v.p a < n ∧ 2^k*(H-T)+T ≤ v.u a := by
  induction k generalizing v H with
  | zero =>
    obtain ⟨a,ha,hu,_⟩ := hh 0
    exact ⟨a,ha,by simpa using hu⟩
  | succ k ih =>
    obtain ⟨i,hi,f⟩ := v.base
    obtain ⟨x,hx,hu,ho⟩ := Net.pick hh (by omega) (show 0 ≤ 1-i ∧ 1-i<2 by omega)
    have ret := returns h hv hr hf f hx (by omega) (hs.trans hu)
    have next := images h hi hu ret
    have ht := Low.scale h
    have hc := mul_le_mul_of_nonneg_right hr (show 0 ≤ T by omega)
    obtain ⟨a,ha,he⟩ := ih (Net.down h i) next (hf.down i) (by omega)
    exact ⟨2*a+i,ha,by rw [show (2:ℤ)^(k+1)*(H-T)+T=2^k*(2*H-T-T)+T by ring]; exact he⟩

end Erdos195.Beacon.Seat
