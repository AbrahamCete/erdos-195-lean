import Erdos195.BillowGauge

/-!
# Counting distinct outward triples, not just distinct steps

Double count the mixed-step packings by their shift and their
progression. An actual progression can occur at most once per
multiplier. Keeping the mixed pack saves a full factor of P B.
-/

namespace Erdos195.Billow

open Finset

variable {w : ℕ → ℕ} {X z L P B H : ℕ} {E : Finset ℕ}

open scoped Classical in
noncomputable def shots (w : ℕ → ℕ) (X z L H : ℕ) (E : Finset ℕ) :=
  ((Icc X (10*X)) ×ˢ Icc 1 (10*X)).filter fun e =>
    H < 2*e.2 ∧ Shot w X z L e.1 e.2 ∧ Disjoint (target e) E

private theorem tag {j : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}
    (service : ∀ i ∈ Ioc (H/2) H, (j i = i ∨ j i = H+i) ∧
      Volley w X z L (steps (64*P*B) (j i)) E (S i)) :
    ∑ i ∈ Ioc (H/2) H, (S i).card ≤ (shots w X z L H E).card * (262144*(64*P*B)) := by
  classical
  let A := Ioc (H/2) H
  let Q := Icc 1 (262144*(64*P*B))
  let f := fun t : Σ _ : ℕ, ℕ × ℕ => (t.2, t.2.2 / j t.1)
  have pay : ∀ i ∈ A, ∀ e ∈ S i,
      e ∈ shots w X z L H E ∧ e.2 / j i ∈ Q ∧ e.2 = e.2 / j i * j i := by
    intro i hi e he
    have := mem_Ioc.mp hi
    obtain ⟨ji,v⟩ := service i hi
    have jp : 0 < j i := by omega
    obtain ⟨q,hq,eq⟩ := mem_image.mp (v.steps _ he)
    have div : e.2 / j i = q := by rw [← eq, Nat.mul_div_cancel _ jp]
    refine ⟨?_,div.symm ▸ hq,by rw [div,eq]⟩
    have s := v.fires _ he
    have left := s.2.2.2 e.1 (by simp [marked])
    have right := s.2.2.2 (e.1+2*e.2) (by simp [marked])
    have bound := Nat.mul_le_mul_right (j i) (mem_Icc.mp hq).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨left.1,left.2.1⟩,
      mem_Icc.mpr ⟨s.1,by have := right.2.1; omega⟩⟩,by omega,s,v.clear _ he⟩
  have b : (A.sigma (α := fun _ => ℕ × ℕ) S).card ≤
      (shots w X z L H E ×ˢ Q).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,e⟩ h
      obtain ⟨hi,he⟩ := mem_sigma.mp h
      obtain ⟨ok,m,_⟩ := pay i hi e he
      exact mem_product.mpr ⟨ok,m⟩
    · rintro ⟨i,e⟩ hi ⟨v,g⟩ hv eg
      obtain ⟨rfl,eq⟩ := Prod.mk.inj eg
      obtain ⟨ii,ie⟩ := mem_sigma.mp hi
      obtain ⟨vv,ve⟩ := mem_sigma.mp hv
      change i ∈ A at ii
      change v ∈ A at vv
      obtain ⟨_,m,d⟩ := pay i ii e ie
      have l := (pay v vv e ve).2.2
      change e.2 / j i = e.2 / j v at eq
      rw [← eq] at l
      have je := Nat.mul_left_cancel (mem_Icc.mp m).1 (d.symm.trans l)
      have := (service i ii).1
      have := (service v vv).1
      have := mem_Ioc.mp ii
      have := mem_Ioc.mp vv
      have : i = v := by omega
      subst v
      rfl
  rw [card_sigma,card_product,show Q.card = 262144*(64*P*B) by
    unfold Q; rw [Nat.card_Icc]; omega] at b
  exact b


theorem Service.volume (s : Service w X z L P B H) (hh : 0 < H)
    (e : 64*P*B*H = L) (eq : P*L = X) (he : 2^32 * P^3 * B^2 * E.card ≤ X) :
    X^2 < 2^63 * P^6 * B^4 * (shots w X z L H E).card := by
  let A := Ioc (H/2) H
  have ne : A.Nonempty := ⟨H,mem_Ioc.mpr ⟨by omega,le_rfl⟩⟩
  have select : ∀ i ∈ A, ∃ d S, (d = i ∨ d = H+i) ∧
      Volley w X z L (steps (64*P*B) d) E S ∧ X < 2^32 * P^3 * B^2 * S.card := by
    intro i hi
    have := mem_Ioc.mp hi
    obtain ⟨d,g,r⟩ := s i (by omega) (by omega)
    obtain ⟨S,hs,sz⟩ := r E he
    exact ⟨d,S,g,hs,sz⟩
  choose! j S good using select
  have total := tag (j := j) (S := S) (B := B) (P := P)
    (fun i hi => ⟨(good i hi).1,(good i hi).2.1⟩)
  have pay : A.card*X < 2^32*P^3*B^2 *
      ((shots w X z L H E).card * (262144*(64*P*B))) := by
    calc
      _ = ∑ _ ∈ A, X := by simp
      _ < ∑ i ∈ A, 2^32*P^3*B^2 * (S i).card :=
        sum_lt_sum_of_nonempty ne fun i hi => (good i hi).2.2
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ total
  have enough : H ≤ 2*A.card := by unfold A; rw [Nat.card_Ioc]; omega
  have xh : X = 64*P^2*B*H := by rw [← eq,← e]; ring
  have pos : 0 < 64*P^2*B := by
    have pp : 0 < P := by
      by_contra! no
      simp [show P = 0 by omega] at pay
    have bp : 0 < B := by
      by_contra! no
      simp [show B = 0 by omega] at pay
    positivity
  calc
    _ = 64*P^2*B*(H*X) := by rw [← mul_assoc,xh]; ring
    _ ≤ 64*P^2*B*(2*A.card*X) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ enough)
    _ < _ := by
      rw [Nat.mul_assoc 2]
      apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_left pay (by decide : 0 < 2)) pos)
      ring


theorem Center.volume {j : ℕ} (c : Center w X z B)
    (hj : 20 ≤ j) (hs : 64 * (2^j)^2 * B ≤ X)
    (E : Finset ℕ) (he : 2^32 * (2^j)^3 * B^2 * E.card ≤ X) :
    ∃ L H : ℕ, 2^j * L = X ∧ 64 * 2^j * B * H = L ∧ 0 < H ∧
      X^2 < 2^63 * (2^j)^6 * B^4 * (shots w X z L H E).card := by
  obtain ⟨L,H,e,f,pos,s⟩ := c.run j hj hs
  exact ⟨L,H,e,f,pos,s.volume pos f e he⟩

end Erdos195.Billow
