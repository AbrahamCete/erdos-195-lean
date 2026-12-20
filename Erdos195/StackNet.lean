import Erdos195.StackTower

/-! # Nets with a prescribed number of representatives in every residue -/

namespace Erdos195.Stack

def Slot (k : ℕ) (r a : ℤ) := ∃ i : ℤ, a = r+2^k*i

variable {k r : ℕ} {a b t : ℤ}

theorem Slot.even (h : Slot (k+1) t a) : a%2=t%2 := by
  obtain ⟨i,e⟩ := h
  rw [show a=t+2*(2^k*i) by rw [e]; ring,Int.add_mul_emod_self_left]

theorem Slot.weaken (h : Slot k t a) (e : r ≤ k) : Slot r t a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨2^(k-r)*i,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le e]; exact hi⟩

theorem Slot.down {j : ℤ} (h : Slot (k+1) (2*t+j) a) :
    2*((a-j)/2)+j = a ∧ Slot k t ((a-j)/2) := by
  obtain ⟨i,e⟩ := h
  rw [show a=2*(t+2^k*i)+j by rw [e]; ring]
  exact ⟨by omega,i,by omega⟩

namespace Tower

variable {K m n s : ℕ} {V R H U T : ℤ} {Q P : ℤ → Prop} {v : Tower K V R}

def Part (v : Tower K V R) (n : ℕ) (Q : ℤ → Prop) (k : ℕ) (r a : ℤ) :=
  v.p a < n ∧ Q (v.u a) ∧ Slot k r a

def Net (v : Tower K V R) (n : ℕ) (Q : ℤ → Prop) (k m : ℕ) :=
  ∀ r : ℤ, Supply m (v.Part n Q k r)

def Floor (v : Tower K V R) (n : ℕ) (T : ℤ) := ∀ a, v.p a < n → -T ≤ v.u a

abbrev Low (v : Tower K V R) (n : ℕ) (T : ℤ) (k m : ℕ) :=
  v.Net n (Shell V T) k (16*m)
abbrev High (v : Tower K V R) (n : ℕ) (H U : ℤ) (k m : ℕ) :=
  v.Net n (Shell H U) k (14*m)

theorem Floor.weaken (h : v.Floor n T) (he : T ≤ U) : v.Floor n U :=
  fun _ hx => le_trans (neg_le_neg he) (h _ hx)

theorem Floor.down (h : v.Floor n T) (j : ℤ) : (v.down j).Floor n T :=
  fun _ hx => h _ hx

theorem Net.weaken (h : v.Net n Q k m) (hm : s ≤ k) : v.Net n Q s m := by
  intro r
  exact (h r).mono (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.weaken hm⟩)

theorem Net.down (h : v.Net n Q (k+1) m) (j : ℤ) : (v.down j).Net n Q k m := by
  intro r
  apply (h (2*r+j)).map (fun a => (a-j)/2)
  · intro a ha
    obtain ⟨he,hz⟩ := ha.2.2.down
    exact ⟨show v.p (2*((a-j)/2)+j) < n by rw [he]; exact ha.1,
      show Q (v.u (2*((a-j)/2)+j)) by rw [he]; exact ha.2.1,hz⟩
  · intro a b ha hb he
    have := ha.2.2.down.1
    have := hb.2.2.down.1
    omega

theorem Net.time (h : v.Net n Q k m) (he : n ≤ s) : v.Net s Q k m :=
  fun r => (h r).mono (fun _ hx => ⟨hx.1.trans_le he,hx.2⟩)

theorem Net.change (h : v.Net n Q k m) (he : ∀ t, Q t → P t) : v.Net n P k m :=
  fun r => (h r).mono (fun _ hx => ⟨hx.1,he _ hx.2.1,hx.2.2⟩)

theorem Low.scale (h : v.Low n T k m) (hm : 1 ≤ m) : V ≤ T := by
  obtain ⟨_,_,⟨he,hf⟩,_⟩ := (h 0).one (by omega)
  exact he.trans hf

theorem stock (v : Tower K V R) (k m : ℕ) : ∃ T : ℤ, ∃ t : ℕ, v.Low t T k m := by
  classical
  let q : ℤ := 2^k
  have hq : 0 < q := by unfold q; positivity
  have rise (r : ℤ) : Supply (16*m) (fun a => V ≤ v.u a ∧ Slot k r a) := by
    let S : Set ℤ := { a | V ≤ v.u a ∧ Slot k r a }
    have hi : S.Infinite := by
      intro hf
      obtain ⟨A,he⟩ := hf.exists_finset_coe
      let L := A.sup (fun a => (v.u a).natAbs)
      obtain ⟨x,hx,hz⟩ := v.unbounded r q (max V (L+1)) hq
      have hw : x ∈ S := ⟨by omega,hz⟩
      rw [← he] at hw
      have : (v.u x).natAbs ≤ L := Finset.le_sup (f := fun z => (v.u z).natAbs) hw
      omega
    obtain ⟨A,ha,hc⟩ := hi.exists_subset_card_eq (16*m)
    exact ⟨A,hc,fun a hx => ha hx⟩
  choose A ha f using rise
  let S := (Finset.Ico 0 q).biUnion A
  let T := S.sup (fun a => (v.u a).natAbs)
  let t := S.sup v.p
  refine ⟨T,t+1,fun r => ⟨A (r%q),ha _,?_⟩⟩
  intro x hx
  have hm : x ∈ S := Finset.mem_biUnion.mpr ⟨r%q,Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ hq.ne',Int.emod_lt_of_pos _ hq⟩,hx⟩
  have hu : (v.u x).natAbs ≤ T := Finset.le_sup (f := fun z => (v.u z).natAbs) hm
  obtain ⟨hv,i,hi⟩ := f _ x hx
  refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := v.p) hm),⟨hv,by omega⟩,i-r/q,?_⟩
  change _ = r+q*(i-r/q)
  change x = r%q+q*i at hi
  rw [hi,mul_sub]
  have := Int.emod_add_mul_ediv r q
  omega

end Tower
end Erdos195.Stack
