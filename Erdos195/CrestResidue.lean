import Erdos195.CoveCover
import Erdos195.GaleRays

/-! # Residue counts on adjacent intervals of arbitrary equal length -/

namespace Erdos195.Crest
open Erdos195.Gale Erdos195.Squall Finset

variable {c d a b n x y : ℕ}

theorem distinct (_hd : 0 < d) (h : x%d = y%d) (lo : x < y+d) (hi : y < x+d) :
    x=y := by
  rcases le_total x y with t|t
  · have := (Nat.modEq_iff_dvd' t).mp (show x ≡ y [MOD d] from h)
    by_contra ht
    have := Nat.le_of_dvd (show 0 < y-x by omega) this
    omega
  have := (Nat.modEq_iff_dvd' t).mp (show y ≡ x [MOD d] from h.symm)
  by_contra ht
  have := Nat.le_of_dvd (show 0 < x-y by omega) this
  omega

theorem single (hn : n ≤ d) (hd : 0 < d) : #(seen (Ico a (a+n)) d c) ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx,u⟩ := mem_filter.mp hx
  obtain ⟨hy,v⟩ := mem_filter.mp hy
  have := mem_Ico.mp hx
  have := mem_Ico.mp hy
  exact distinct hd (u.trans v.symm) (by omega) (by omega)

/-- Translate by the largest multiple of the modulus not exceeding
the distance between the two intervals. Only a short fringe is lost. -/
theorem almost (hd : 0 < d) (ha : a ≤ b) :
    #(seen (Ico a (a+n)) d c) ≤ #(seen (Ico b (b+n)) d c)+1 := by
  let S := seen (Ico a (a+n)) d c
  let L := (b-a)%d
  let M := d*((b-a)/d)
  have he : a+L+M=b := by
    have := Nat.mod_add_div (b-a) d
    unfold L M;omega
  have g : #{x ∈ S | x < a+L} ≤ 1 := by
    apply le_trans _ (single (n := L) (a := a) (c := c) (Nat.mod_lt _ hd).le hd)
    apply card_le_card
    intro x h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp u).1,h'⟩,v⟩
  have t : #{x ∈ S | ¬x < a+L} ≤ #(seen (Ico b (b+n)) d c) := by
    apply card_le_card_of_injOn (fun x => x+M)
    · intro x h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨u,v⟩ := mem_filter.mp h
      have := mem_Ico.mp u
      change x+M ∈ seen _ _ _
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by
        unfold M;rw [Nat.add_mul_mod_self_left,v]⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have := card_filter_add_card_filter_not (s := S) (fun x => x < a+L)
  change S.card ≤ _
  omega

theorem seen_add (S : Finset ℕ) (c : ℕ) (hd : 0 < d) :
    #(seen S d c) = #(seen S (d*2) c) + #(seen S (d*2) (c+d)) := by
  have sub : seen S d c ⊆ seen S (d*2) c ∪ seen S (d*2) (c+d) := by
    intro x h
    obtain ⟨hx,he⟩ := mem_filter.mp h
    let u := x%(d*2)
    let v := c%(d*2)
    have hu : u < d*2 := Nat.mod_lt _ (by omega)
    have hv : v < d*2 := Nat.mod_lt _ (by omega)
    have g : u%d=v%d := by unfold u v;rw [Nat.mod_mod_of_dvd x (dvd_mul_right d 2),
      Nat.mod_mod_of_dvd c (dvd_mul_right d 2),he]
    have eq : u=v ∨ u=v+d ∨ v=u+d := by
      by_cases t : u < v+d ∧ v < u+d
      · exact .inl (distinct hd g t.1 t.2)
      by_cases e : v+d ≤ u
      · exact .inr (.inl (distinct (x := u) (y := v+d) hd (by rw [Nat.add_mod_right];exact g) (by omega) (by omega)))
      exact .inr (.inr (distinct (x := v) (y := u+d) hd (by rw [Nat.add_mod_right];exact g.symm) (by omega) (by omega)))
    rcases eq with e|e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)
    all_goals
      apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hx,?_⟩
      change u=(c+d)%(d*2)
      rw [←Nat.mod_add_mod]
      change u=(v+d)%(d*2)
    · rw [←e,Nat.mod_eq_of_lt hu]
    · rw [e,add_assoc,←mul_two,Nat.add_mod_right,Nat.mod_eq_of_lt hu]
  exact le_antisymm ((card_le_card sub).trans (card_union_le ..)) (seen.split S c hd)

end Erdos195.Crest
