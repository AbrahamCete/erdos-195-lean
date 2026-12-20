import Erdos195.Packet

/-!
# The maximum principle for a disjunctive ray law

A finite set carries the law if a sufficiently separated pair in
preferred order has *one* of its next two terms in the set. This
condition knows nothing about the order in which the set was visited.
-/

namespace Erdos195.Packets.Fan

open Ray

variable {e : Preference} {S : Set ℤ} {T x y a b r : ℤ}

def Law (e : Preference) (S : Set ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, 2*a < b → code e a < code e b →
    2*b-a ∈ S ∨ 3*b-2*a ∈ S

/-- A small nonnegative representative of every class modulo 16. -/
def Low (S : Set ℤ) (T : ℤ) : Prop :=
  ∀ r : ℤ, ∃ a ∈ S, 0 ≤ a ∧ a ≤ T ∧ a%16 = r%16

def Earlier (e : Preference) (x y : ℤ) : Prop :=
  code e x < code e y ∧ x%16 ≠ y%16

theorem residue_eq (e : Preference) (h : x%16 = y%16) :
    index e 4 x = index e 4 y := by
  by_cases hx : x = y
  · rw [hx]
  obtain ⟨k,s⟩ := split_exists hx
  apply s.index_eq _ e
  by_contra hl
  obtain ⟨r,i,j,_,_,hp,hx',hy⟩ := s
  rcases show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega with h | h | h | h <;>
    subst k <;> norm_num at hx' hy <;> omega

theorem residue_lt (h : Earlier e x y) : index e 4 x < index e 4 y := by
  obtain ⟨k,s⟩ := split_exists (show x ≠ y from fun he => h.2 (by rw [he]))
  apply s.index_lt _ h.1
  by_contra hk
  obtain ⟨r,i,j,_,_,_,hx,hy⟩ := s
  obtain ⟨u,hu⟩ := pow_dvd_pow (2:ℤ) (show 4 ≤ k by omega)
  apply h.2
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, hx, hy, hu,
    show (2:ℤ)^4 * u * i + r - (2^4 * u * j + r) = 16 * (u*i-u*j) by ring]
  omega

theorem Earlier.left (h : Earlier e x y) (ha : a%16 = x%16) : Earlier e a y := by
  have hn : a%16 ≠ y%16 := ha ▸ h.2
  refine ⟨?_,hn⟩
  rcases code_cases (show a ≠ y from fun he => hn (by rw [he])) e with h' | h'
  · exact h'
  · have := residue_lt (show Earlier e y a from ⟨h',Ne.symm hn⟩)
    have := residue_eq e ha
    have := residue_lt h
    omega

theorem Earlier.right (h : Earlier e x y) (hb : b%16 = y%16) : Earlier e x b := by
  have hn : x%16 ≠ b%16 := by rw [hb]; exact h.2
  refine ⟨?_,hn⟩
  rcases code_cases (show x ≠ b from fun he => hn (by rw [he])) e with h' | h'
  · exact h'
  · have := residue_lt (show Earlier e b x from ⟨h',Ne.symm hn⟩)
    have := residue_eq e hb
    have := residue_lt h
    omega

theorem top {W : ℤ → Prop} (hf : S.Finite) (hb : b ∈ S) (hw : W b) :
    ∃ B ∈ S, W B ∧ b ≤ B ∧ ∀ z ∈ S, W z → z ≤ B := by
  have h : {x ∈ S | W x}.Finite := hf.subset (fun _ hx => hx.1)
  have hn := h.toFinset_nonempty.mpr ⟨b,hb,hw⟩
  have hx := h.mem_toFinset.mp (Finset.max'_mem _ hn)
  have hm (z) (hz : z ∈ S) (hw : W z) : z ≤ h.toFinset.max' hn :=
    Finset.le_max' _ _ (h.mem_toFinset.mpr ⟨hz,hw⟩)
  exact ⟨_,hx.1,hx.2,hm b hb hw,hm⟩

/-- Every earlier residue has an entry at least 2b−T. If the third term
is missing, the fourth stays strictly behind the target residue, contradicting
the choice of the largest such entry. -/
theorem outrun (hf : S.Finite) (hl : Low S T) (h : Law e S)
    (hb : b ∈ S) (hb' : 2*T < b) (hr : Earlier e r b) :
    ∃ c ∈ S, c%16 = r%16 ∧ 2*b-T ≤ c := by
  obtain ⟨B,hB,hrB,hbB,hmax⟩ := top (W := Earlier e r) hf hb hr
  obtain ⟨a,ha,_,haT,har⟩ := hl (2*B-r)
  have hc : (2*B-a)%16 = r%16 := by omega
  have hk := hrB.left hc
  obtain ⟨k,s⟩ := split_exists (show a ≠ B by
    intro he
    exact hk.2 (by rw [he]; omega))
  have ho := (s.order_third _).mp hk.1
  rcases h a ha B hB (by omega) ho with h₁ | h₂
  · exact ⟨_,h₁,hc,by omega⟩
  · have hd : Earlier e (2*B-a) (3*B-2*a) :=
      ⟨(s.order_last _).mpr ho,by have := hk.2; omega⟩
    have := hmax _ h₂ (hd.left hc.symm)
    omega

/-- A maximum of a preferred grandchild forces the third term, not just
a disjunction: the fourth would sit in a strictly later residue class. -/
theorem reflect (hf : S.Finite) (hl : Low S T) (h : Law e S)
    (hb : b ∈ S) (hb' : 2*T < b)
    (hm : ∀ z ∈ S, z%16 = b%16 → z ≤ b)
    (ha : a ∈ S) (haT : a ≤ T) (hab : code e a < code e b)
    (hd : Earlier e b (3*b-2*a)) : 2*b-a ∈ S := by
  obtain ⟨_,_,hlo,hup,_⟩ := hl 0
  rcases h a ha b hb (by omega) hab with hc | hx
  · exact hc
  · obtain ⟨z,hz,hz',hz''⟩ := outrun hf hl h hx (by omega) hd
    have := hm z hz hz'
    omega

end Erdos195.Packets.Fan
