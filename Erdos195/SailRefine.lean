import Erdos195.SailFull

/-! # The short turn and packet tests form a directed family -/

namespace Erdos195.Sail
open Chord Tide Surf Shoal Finset

def Test.Refines (s t : Test) :=
  (∀ i, s.B i ≤ t.B i) ∧ (∀ i, t.a i ≤ s.a i) ∧ t.N ≤ s.N

variable {p : Ranking} {x u : ℤ} {m i j N b k : ℕ} {t v w : Test} {s : Kind}
  {E : Finset ℤ}

theorem Test.Refines.refl (t : Test) : t.Refines t :=
  ⟨fun _ => le_rfl,fun _ => le_rfl,le_rfl⟩

theorem Test.Refines.trans (h : w.Refines v) (g : v.Refines t) : w.Refines t :=
  ⟨fun i => (h.1 i).trans (g.1 i),fun i => (g.2.1 i).trans (h.2.1 i),g.2.2.trans h.2.2⟩

theorem Test.join (s t : Test) : ∃ v : Test, v.Refines s ∧ v.Refines t := by
  let f := fun i => min (s.B i) (t.B i)
  have he (i : ℕ) : 0 < f i := lt_min (s.pos i) (t.pos i)
  have hs : Summable (fun i => 1/f i) := by
    refine Summable.of_nonneg_of_le (fun i => (one_div_pos.mpr (he _)).le)
      (fun i => ?_) (s.sum.add t.sum)
    dsimp only [f];rw [min_def]
    split
    · exact le_add_of_nonneg_right (one_div_pos.mpr (t.pos _)).le
    exact le_add_of_nonneg_left (one_div_pos.mpr (s.pos _)).le
  exact ⟨⟨f,he,hs,_,Branch.cheap_add s.cheap t.cheap,max s.N t.N⟩,
    ⟨fun _ => min_le_left _ _,fun _ => Nat.le_add_right _ _,le_max_left _ _⟩,
    ⟨fun _ => min_le_right _ _,fun _ => Nat.le_add_left _ _,le_max_right _ _⟩⟩

theorem Cluster.weaken (h : Cluster p m j k u E) (hb : b ≤ k) :
    Cluster p m j b u E := by
  refine ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hb) h.size,
    h.window,h.match_low,?_,?_,h.direction⟩
  · intro x hx y hy
    rcases le_total x y with he|he
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hb)
        (sub_nonneg.mpr he)).trans (h.narrow x hx y hy)
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr he)).trans (by positivity)
  exact fun x hx y hy => (pow_dvd_pow _ (by omega : j+b+2 ≤ j+k+2)).trans (h.pin x hx y hy)

theorem timely.weaken {d : ℤ} (h : timely p N x d) (hi : i ≤ N) : timely p i x d :=
  ⟨hi.trans h.1,hi.trans h.2.1,hi.trans h.2.2⟩

theorem Test.Refines.weaken (h : v.Refines t) (e : prize p v s j u) :
    prize p t s j u := by
  obtain ⟨m,hm,hw,e⟩ := e
  refine ⟨m,h.2.2.trans hm,hw,?_⟩
  by_cases hs : s.1 = true
  · rw [ite_eq_left hs] at e ⊢
    obtain ⟨hl,i,b,he,hb,hb',F,hF,hg⟩ := e
    exact ⟨hl.trans (mul_le_mul_of_nonneg_left (h.1 m) (by positivity)),
      i,b,he,hb.trans (h.1 m),hb',F,hF.weaken (h.2.1 b),fun y hy =>
        ⟨(hg _ hy).1,(hg _ hy).2.weaken h.2.2⟩⟩
  rw [ite_eq_right hs] at e ⊢
  obtain ⟨hl,y,hy,hd,hs,ht⟩ := e
  exact ⟨hl.trans (h.1 m),y,hy,hd,hs,ht.weaken h.2.2⟩

theorem Test.directed {ι : Type} (f : ι → Test) (E : Finset ι) (t : Test) :
    ∃ v : Test, ∀ i ∈ E, v.Refines (f i) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨t,by simp⟩
  | @insert a E _ ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw,hw'⟩ := v.join (f a)
    refine ⟨w,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|he
    · exact hw'
    exact hw.trans (hv i he)

end Erdos195.Sail
