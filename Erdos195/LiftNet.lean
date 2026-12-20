import Erdos195.ZoomNet

/-! # Two reflections recover the bit lost in a projection. -/

namespace Erdos195.Cascade.View

variable {v : View} {f g h a b c x y r : ℤ} {t T L H k : ℕ}

structure Reflector (v : View) (f : ℤ) (t T : ℕ) (b : ℤ) : Prop where
  slow : b%2 ≠ f
  old : v.p b < v.n
  reflects : ∀ a, a%2 = f → v.p a ≤ t → v.m a ≤ T → ¬ v.Bad a b →
    v.p (2*b-a) ≤ v.p b

def Supply (v : View) (f : ℤ) (t T : ℕ) : Prop :=
  ∃ b c, v.Reflector f t T b ∧ v.Reflector f t T c ∧ v.CleanB b ∧ v.CleanB c ∧
    ∃ i : ℤ, c-b = 16*v.w+32*v.w*i

/-- A ready node at one fixed global cut. The early points are at or before t;
all points at least as large as the slow maximum are at or after t. -/
structure Engine (v : View) (f : ℤ) (t T : ℕ) (z : ℤ) : Prop where
  fast : v.Fast f
  low : v.Net t T 5
  peak : v.Peak f z
  big : 2*T < v.m z
  wide : v.D ≤ 1 ∨ 3*T < v.m z
  late : v.Late t (v.m z)
  both : v.Supply f t T

variable {z : ℤ}

/-- The time of the later reflector bounds a new low net of the original
depth, not one bit shallower. -/
theorem Engine.lift (E : v.Engine f t T z) :
    ∃ b, b%2 ≠ f ∧ v.p b < v.n ∧ v.CleanB b ∧
      (v.down f).Net (v.p b) (2*v.m z+T) 5 := by
  obtain ⟨B,C,hB,hC,cB,cC,j,hBC⟩ := E.both
  obtain ⟨b,hb,hb',cb,hB',hC'⟩ :
      ∃ b, b%2 ≠ f ∧ v.p b < v.n ∧ v.CleanB b ∧ v.p B ≤ v.p b ∧ v.p C ≤ v.p b := by
    rcases le_total (v.p B) (v.p C) with h | h
    · exact ⟨C,hC.slow,hC.old,cC,h,le_rfl⟩
    · exact ⟨B,hB.slow,hB.old,cB,le_rfl,h⟩
  refine ⟨b,hb,hb',cb,?_⟩
  intro r
  obtain ⟨a,ha,ha',i,har⟩ := E.low (2*B-(2*r+f))
  norm_num at har
  have := E.fast.lo
  have := E.fast.hi
  have he : a%2 = f := by rw [har]; simp only [mul_assoc]; omega
  have hu := (hB.reflects a he ha ha' (cB _)).trans hB'
  have hv := (hC.reflects a he ha ha' (cC _)).trans hC'
  have := E.peak.2.2 _ hB.old hB.slow
  have := E.peak.2.2 _ hC.old hC.slow
  have hm := v.mag3 a B
  have hn := v.mag3 a C
  have hc : C = B+(16*v.w+32*v.w*j) := by omega
  rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with hi | hi
  · have h₁ : 2*B-a = 2*(r+2^5*v.w*(-(i/2)))+f := by
      rw [har]; nth_rw 1 [hi]; ring
    rw [h₁] at hu hm
    exact ⟨_,hu,show v.m (2*(r+2^5*v.w*(-(i/2)))+f) ≤ _ by omega,-(i/2),rfl⟩
  · have h₂ : 2*C-a = 2*(r+2^5*v.w*(j-i/2))+f := by
      rw [har,hc]; nth_rw 1 [hi]; ring
    rw [h₂] at hv hn
    exact ⟨_,hv,show v.m (2*(r+2^5*v.w*(j-i/2))+f) ≤ _ by omega,j-i/2,rfl⟩

/-- Points in the slow-fast grandchild beyond the maximum in slow-slow
can be used as reflectors. Only the presence of the fourth term must
be excluded. -/
theorem reflector_of_peak (hf : v.Fast f)
    (hw : (v.down (1-f)).Peak g y)
    (h₁ : x%2 = g) (ho : (v.down (1-f)).p x < v.n)
    (ht : t ≤ (v.down (1-f)).p x) (hT : 2*T < (v.down (1-f)).m x)
    (hm : (v.down (1-f)).m y < (v.down (1-f)).m x) :
    v.Reflector f t T (2*x+(1-f)) := by
  have := hf.lo
  have := hf.hi
  have hs : (2*x+(1-f))%2 ≠ f := by omega
  refine ⟨hs,ho,?_⟩
  intro a ha hat ham hclear
  change 2*T < v.m (2*x+(1-f)) at hT
  have hg : Gap v.p v.D v.axis a (2*x+(1-f)) :=
    .inl ⟨hat.trans ht,by change v.m a < v.m (2*x+(1-f)); omega,
      .inr (by change 2*v.m a < v.m (2*x+(1-f)); omega)⟩
  rcases hf.resolve ha hs hg ho hclear with hc | hd
  · exact hc
  · let d := 3*x+(1-f)-a
    have he : 3*(2*x+(1-f))-2*a = 2*d+(1-f) := by unfold d; ring
    have hdp : d%2 ≠ g := by unfold d; omega
    rw [he] at hd
    have hmax := hw.2.2 d hd hdp
    have hmg := v.mag4 a (2*x+(1-f))
    rw [he] at hmg
    change v.m (2*d+(1-f)) ≤ v.m (2*y+(1-f)) at hmax
    change v.m (2*y+(1-f)) < v.m (2*x+(1-f)) at hm
    omega

/-- High representatives of the fast half, except for at most K residues.
The extra factor in the modulus absorbs this loss at every new level. -/
def Stock (v : View) (g : ℤ) (H : ℕ) : Prop :=
  ∃ S : Finset ℤ, S.card ≤ v.K ∧
    ∀ r : ℤ, r%2 = g → r%(16*v.w) ∉ S →
    ∃ x : ℤ, v.p x < v.n ∧ H < v.m x ∧ ∃ i : ℤ, x = r+16*v.w*i

/-- Choose both lifts away from the missing residues and the exceptional
second endpoints in the parent. -/
theorem supply_of_stock (hf : v.Fast f)
    (hg : (v.down (1-f)).Fast g) (hw : (v.down (1-f)).Peak g y)
    (hi : (v.down (1-f)).Stock g H)
    (ht : ∀ x, H < (v.down (1-f)).m x → t ≤ (v.down (1-f)).p x)
    (hT : 2*T ≤ H) (hy : (v.down (1-f)).m y ≤ H) : v.Supply f t T := by
  let U := v.down (1-f)
  obtain ⟨S,hS,hgood⟩ := hi
  obtain ⟨_,B,_,hB,_,clean⟩ := hf.sieve
  let D := B.image (fun b => (b/2)%(16*v.w))
  have hD : D.card ≤ v.K := Finset.card_image_le.trans hB
  have hu : (S ∪ D).card ≤ 2*v.K := by
    have := Finset.card_union_le S D
    change S.card ≤ v.K at hS
    omega
  obtain ⟨r,hr,h0,h8,h₁,h₂⟩ := v.pick_lifts hg.lo hg.hi _ hu
  change r < 8*v.w at h8
  change r+8*v.w ∉ S ∪ D at h₂
  have get (a : ℤ) (ha : a%2 = g) (ha' : 0 ≤ a) (ha'' : a < 16*v.w)
      (hd : a ∉ S ∪ D) :
      ∃ b, v.Reflector f t T b ∧ v.CleanB b ∧
        ∃ i : ℤ, b = 2*(a+16*v.w*i)+(1-f) := by
    obtain ⟨x,hx,hx',i,hxi⟩ := hgood a ha (by
      change a%(16*v.w) ∉ S
      rw [Int.emod_eq_of_lt ha' ha'']
      exact (Finset.notMem_union.mp hd).1)
    change x = a+16*v.w*i at hxi
    have hxg : x%2 = g := by rw [hxi,mul_assoc]; omega
    have hR := reflector_of_peak hf hw hxg hx (ht _ hx') (hT.trans_lt hx') (hy.trans_lt hx')
    refine ⟨_,hR,clean _ hR.slow ?_,i,by rw [hxi]⟩
    intro hin
    have := hf.lo
    have := hf.hi
    have hdx : (2*x+(1-f))/2 = x := by omega
    apply (Finset.notMem_union.mp hd).2
    exact Finset.mem_image.mpr ⟨_,hin,by
      rw [hdx,hxi,Int.add_mul_emod_self_left,Int.emod_eq_of_lt ha' ha'']⟩
  obtain ⟨b,hb,cb,i,hi⟩ := get r hr h0 (by omega) h₁
  obtain ⟨c,hc,cc,j,hj⟩ := get (r+8*v.w) (by omega) (by omega) (by omega) h₂
  exact ⟨b,c,hb,hc,cb,cc,j-i,by rw [hi,hj]; ring⟩

theorem Engine.high (E : v.Engine f t T z) :
    (v.down f).Rich (2*v.m z-T) (v.D+4) := by
  have hn : v.Base t T (v.D+4+1) := by
    have := E.low.base
    rwa [show v.D+4+1 = 5+v.D by omega]
  have := E.big
  exact E.peak.spread E.fast hn (E.late _ le_rfl) E.big (by omega)

theorem Engine.clearance (E : v.Engine f t T z) :
    Room (v.down f).p v.n v.D (v.down f).axis ∧
    ∀ j, Room ((v.down f).down j).p v.n v.D ((v.down f).down j).axis := by
  have hn : (v.down f).Base t T (v.D+4) := by
    rw [Nat.add_comm]
    exact (E.low.down f).base
  have ht := (E.late _ le_rfl).trans_lt E.peak.2.1
  have := E.big
  have := E.wide
  have hu : v.D ≤ 1 ∨ 5*T < 2*v.m z-T := by omega
  exact ⟨hn.room E.high ht hu (by change v.D-1 ≤ v.D+4; omega),
    fun j => (hn.down j).room (E.high.down j) ht hu (by change v.D-1 ≤ v.D+3; omega)⟩

/-- Two amplifications pay for the return estimate. A positive depth
reserve supplies a third, paying for the stronger forward separation. -/
theorem Engine.deep (E : v.Engine f t T z) (j r : ℤ) :
    ∃ x, (((v.down f).down j).down r).p x < v.n ∧
      4*v.m z+T < (((v.down f).down j).down r).m x ∧
      (v.D = 0 ∨ 4*v.m z+3*T < (((v.down f).down j).down r).m x) := by
  let V := ((v.down f).down j).down r
  have hL := E.big
  have hw := E.wide
  have h₁ : V.Rich (2*v.m z-T) (v.D+2) := (E.high.down j).down r
  have hn : V.Base t T (v.D+2) := by
    rw [Nat.add_comm]
    exact (((E.low.down f).down j).down r).base
  have ht : V.Late t (v.m z) := ((E.late.down f).down j).down r
  obtain ⟨i,h₂⟩ := h₁.gain hn ht (by omega) (by omega) (by change v.D ≤ 1 ∨ _; omega)
    (by change v.D-1 ≤ v.D+1+1; omega) (U := 4*v.m z-3*T) (by omega)
  obtain ⟨u,h₃⟩ := h₂.gain (hn.down i) (ht.down i) (by omega) (by omega)
    (by change v.D ≤ 1 ∨ _; omega) (by change v.D-1 ≤ v.D+1; omega) (U := 8*v.m z-7*T) (by omega)
  by_cases hd : v.D = 0
  · obtain ⟨x,hx,hm,_⟩ := h₃ 0
    let y := 2*(2*x+u)+i
    change 8*v.m z-7*T ≤ V.m y at hm
    exact ⟨y,hx,show 4*v.m z+T < V.m y by omega,Or.inl hd⟩
  · have hn' : ((V.down i).down u).Base t T (v.D-1+1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v.D)]
      exact (hn.down i).down u
    have h₃' : ((V.down i).down u).Rich (8*v.m z-7*T) (v.D-1+1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v.D)]
      exact h₃
    obtain ⟨j',h₄⟩ := h₃'.gain hn' ((ht.down i).down u) (by omega) (by omega)
      (by change v.D ≤ 1 ∨ _; omega) (by change v.D-1 ≤ v.D-1+1; omega) (U := 16*v.m z-15*T) (by omega)
    obtain ⟨x,hx,hm,_⟩ := h₄ 0
    let y := 2*(2*(2*x+j')+u)+i
    change 16*v.m z-15*T ≤ V.m y at hm
    exact ⟨y,hx,show 4*v.m z+T < V.m y by omega,
      Or.inr (show 4*v.m z+3*T < V.m y by omega)⟩

end Erdos195.Cascade.View
