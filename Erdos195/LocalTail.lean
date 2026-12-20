import Erdos195.Interpolation
import Erdos195.Edges

/-! # Forced triples in bounded windows, and sharpness of the odd chord lemma -/

namespace Erdos195

variable {p : Ranking} {n : ℕ} {R : RelationZ} {B : ℤ}

theorem localized_triple (hp : Function.Injective p) (hB : 0 < B)
    (hb : BoundedCut p n B) (hc : Completion p n R) (hn : ¬ TripleCompletion p n) :
    ∃ a b : ℤ, InBox (-(7*B)) (119*B) a ∧ InBox (-(7*B)) (119*B) b ∧
      InBox (-(7*B)) (119*B) (2*b-a) ∧ n ≤ p a ∧ n ≤ p b ∧ n ≤ p (2*b-a) ∧
      R a b ∧ R b (2*b-a) := by
  by_contra ht
  apply hn
  refine (local_triple_completion_iff hp hB hb).mpr
    ⟨hc.closed hp,R,⟨hc.toLine,?_⟩,fun _ _ hd => hc.demands hd⟩
  exact fun a b ha hb' hz ha' hb'' hz' hab hbz =>
    ht ⟨a,b,ha,hb',hz,ha',hb'',hz',hab,hbz⟩

/-- At every sufficiently late cut and in every four-free completion,
there are disjoint new triples (one in each prescribed residue class)
within a linear enlargement of the prefix radius. -/
theorem local_outlying_triples (hp : Function.Injective p) (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R, Completion p n R → ∀ B : ℤ, 0 < B → BoundedCut p n B →
      ∀ r : Fin m, ∃ a b : ℤ,
        a%(m:ℤ) = r.val ∧ b%(m:ℤ) = r.val ∧ (2*b-a)%(m:ℤ) = r.val ∧
        InBox (-(7*B+7*m)) (119*B+120*m) a ∧
        InBox (-(7*B+7*m)) (119*B+120*m) b ∧
        InBox (-(7*B+7*m)) (119*B+120*m) (2*b-a) ∧
        n ≤ p a ∧ n ≤ p b ∧ n ≤ p (2*b-a) ∧ R a b ∧ R b (2*b-a) := by
  let q (r : Fin m) (x : ℤ) := p (r.val+(m:ℤ)*x)
  have hi (r : Fin m) : Function.Injective (q r) := by
    intro x y he
    exact mul_left_cancel₀ (by omega : (m:ℤ) ≠ 0) (add_left_cancel (hp he))
  choose N hN using fun r => eventually_no_triple_free_tail (hi r)
  refine ⟨Finset.univ.sup N,?_⟩
  intro n hn R h B hB hb r
  let A (x : ℤ) := (r.val:ℤ)+(m:ℤ)*x
  have hc := h.affine r.val m (by omega)
  have bad : ¬ TripleCompletion (q r) n := by
    rintro ⟨S,hs,ht⟩
    exact hN r n ((Finset.le_sup (f := N) (Finset.mem_univ r)).trans hn) _ hs ht
  let D := B/(m:ℤ)+1
  have hm' : 0 < (m:ℤ) := by omega
  have hD : 0 < D := by
    have := Int.ediv_nonneg hB.le hm'.le
    unfold D
    omega
  have hmul : B < D*(m:ℤ) ∧ D*(m:ℤ) ≤ B+m := by
    have hl := (Int.ediv_lt_iff_lt_mul hm').mp (show B/(m:ℤ) < D by unfold D; omega)
    have hu := (Int.le_ediv_iff_mul_le hm').mp (le_refl (B/(m:ℤ)))
    refine ⟨hl,?_⟩
    unfold D
    rw [add_mul,one_mul]
    omega
  have hd : BoundedCut (q r) n D := by
    intro x hx
    have hu := hb (A x) hx
    unfold InBox A at hu
    rw [mul_comm (m:ℤ)] at hu
    constructor
    · by_contra! hlt
      have := mul_le_mul_of_nonneg_right (show x ≤ -D-1 by omega) hm'.le
      rw [sub_mul,neg_mul,one_mul] at this
      omega
    · exact le_of_mul_le_mul_right (by omega : x*(m:ℤ) ≤ D*(m:ℤ)) hm'
  have lift (x : ℤ) (hx : InBox (-(7*D)) (119*D) x) :
      InBox (-(7*B+7*m)) (119*B+120*m) (A x) := by
    have hl := mul_le_mul_of_nonneg_right hx.1 hm'.le
    have hu := mul_le_mul_of_nonneg_right hx.2 hm'.le
    rw [neg_mul,mul_assoc] at hl
    rw [mul_assoc] at hu
    unfold InBox A
    rw [mul_comm (m:ℤ)]
    omega
  have hr (x : ℤ) : A x%(m:ℤ) = r.val := by
    unfold A
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  obtain ⟨a,b,ha,hb',hz,ha',hb'',hz',hab,hbz⟩ :=
    localized_triple (hi r) hD hd hc bad
  refine ⟨A a,A b,hr _,hr _,?_⟩
  rw [show 2*A b-A a = A (2*b-a) by unfold A; ring]
  exact ⟨hr _,lift _ ha,lift _ hb',lift _ hz,ha',hb'',hz',hab,hbz⟩

namespace Segment

/-- For every odd d ≥ 3 there is a triple-free order on [0,2d-1]
violating the odd-chord conclusion. The endpoint 2d cannot be omitted. -/
theorem sharp (d : ℤ) (hd : 3 ≤ d) (ho : d%2 = 1) :
    ∃ R, Segment R 0 (2*d-1) ∧ R 0 1 ∧ R d 0 := by
  let e : Preference := fun k r => if k = 0 then 0 else if r = 0 then 1 else d/2^k
  have hb : FirstBit e 0 d 0 := by
    refine ⟨by simp,?_⟩
    simp [key,e,ho]
  have hn : Neighbours e 0 d := by
    apply hb.neighbour
    intro j hj
    have hne : d%(2:ℤ)^j ≠ 0 := by
      intro hi
      obtain ⟨w,hw⟩ := pow_dvd_pow (2:ℤ) hj
      have hv := Int.emod_add_mul_ediv d ((2:ℤ)^j)
      rw [hi,zero_add] at hv
      have he : (2:ℤ)^j * (d/2^j) = 2*(w*(d/2^j)) := by
        rw [hw,pow_one,mul_assoc]
      omega
    simp [key,e,hj.ne',hne]
  let I : RelationZ := fun x y => x = 0 ∧ y = d
  let S := Reorder e I
  have hl : Line S := reorder_line (by rintro x y ⟨rfl,rfl⟩; exact hn)
  have hs : CleanOn (fun _ => 0) 0 S 0 (2*d-1) := by
    refine ⟨hl,?_⟩
    intro a b ha _ hc _ _ _ hab hbc
    have h₁ := hab.resolve_right (by
      intro hi
      unfold I at hi
      unfold InBox at hc
      omega)
    have h₂ := hbc.resolve_right (by
      intro hi
      unfold I at hi
      unfold InBox at ha
      omega)
    exact binary_no_three h₁.1 h₂.1
  refine ⟨S,⟨hl,?_⟩,Or.inl ⟨?_,?_⟩,Or.inr ⟨rfl,rfl⟩⟩
  · intro x t hx ht hu
    have := hs.turn (x := x) (y := x+t)
      (by unfold InBox; omega) (by unfold InBox; omega) (by unfold InBox; omega)
      le_rfl le_rfl le_rfl (by omega)
    rwa [show 2*(x+t)-x = x+2*t by ring] at this
  · exact (show FirstBit e 0 1 0 from ⟨by simp,by simp [key,e]⟩).lt
  · unfold I
    omega

end Segment
end Erdos195
