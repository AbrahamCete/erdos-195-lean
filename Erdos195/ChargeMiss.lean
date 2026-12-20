import Erdos195.QuietWindow

/-! # A mistaken forecast costs a jump on that arithmetic line -/

namespace Erdos195.Parallel

open Torrent

variable {p : Ranking} {R : RelationZ} {n Q : ℕ} {M U V W B h x : ℤ}

private theorem first_jump (hU : 0 < U) (hu : U ≤ h) (hv : h ≤ V)
    (ht : Stable R U V B) (hx : x < B+h)
    (hm : ¬ (Sign R h x ↔ wave R B h x)) :
    ∃ z, x ≤ z ∧ z ≤ B ∧ (z = x ∨ x+h ≤ z) ∧ z%h = x%h ∧ Jump R h z := by
  have hw : 0 ≤ Wide V := by unfold Wide; nlinarith
  suffices hh : ∀ i : ℕ, ∀ y, B ≤ y+i → y < B+h →
      ¬ (Sign R h y ↔ wave R B h y) →
      ∃ z, y ≤ z ∧ z ≤ B ∧ (z = y ∨ y+h ≤ z) ∧ z%h = y%h ∧ Jump R h z by
    exact hh (B-x).toNat _ (by omega) hx hm
  intro i
  induction i with
  | zero =>
    intro y hy hy' hn
    exact False.elim (hn (ht.agree hU hu hv (by omega) (by omega)))
  | succ i ih =>
    intro y hy hy' hn
    have hh : y < B := lt_of_not_ge (fun h => hn (ht.agree hU hu hv h (by omega)))
    by_cases hj : Jump R h y
    · exact ⟨y,le_rfl,hh.le,Or.inl rfl,rfl,hj⟩
    have he : ¬ (Sign R h (y+h) ↔ wave R B h (y+h)) := by
      rw [ht.turn hU hu hv]
      unfold Jump at hj
      tauto
    obtain ⟨z,hz,hz',_,hc,hj⟩ := ih (y+h) (by omega) (by omega) he
    rw [Int.add_emod_right] at hc
    exact ⟨z,by omega,hz',Or.inr hz,hc,hj⟩

private theorem compact_mod {x y : ℤ} (hh : 10*M < h)
    (hx : -5*M ≤ x ∧ x ≤ 5*M) (hy : -5*M ≤ y ∧ y ≤ 5*M)
    (he : x%h = y%h) : x = y := by
  have hu : (x+5*M)%h = (y+5*M)%h := by
    rw [Int.add_emod,Int.add_emod y,he]
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hu
  omega

theorem few_misses (hM : 0 < M) (hU : 10*M < U) (hu : U ≤ h) (hv : h ≤ V)
    (ht : Stable R U V B) (h₁ : 5*M < B) (h₂ : B+Wide V+2*V ≤ W)
    (hb : ∀ x, p x < n → -M ≤ x ∧ x ≤ M)
    (hs : Few Q (Witness p n R M W h)) : Few Q (Miss p n R M (wave R B) h) := by
  have hi (x : ℤ) (hx : M < x) : n ≤ p x := le_of_not_gt (fun h => hx.not_ge (hb _ h).2)
  have hw : 0 ≤ Wide V := by unfold Wide; nlinarith
  have cost (x : ℤ) (hx : Miss p n R M (wave R B) h x) :
      ∃ z, z%h = x%h ∧ Witness p n R M W h z := by
    obtain ⟨hx,hx',hn,he⟩ := hx
    obtain ⟨z,hz,hz',ha,hc,hj⟩ := first_jump (by omega) hu hv ht (by omega) he
    have hzn : n ≤ p z := ha.elim (fun h => h.symm ▸ hn) (fun _ => hi _ (by omega))
    exact ⟨z,hc,by omega,by omega,hzn,hi _ (by omega),hi _ (by omega),hj⟩
  choose! f hf hf' using cost
  intro hmany
  apply hs
  apply hmany.map f _ hf'
  intro x y hx hy he
  apply compact_mod (show 10*M < h by omega) ⟨hx.1,hx.2.1⟩ ⟨hy.1,hy.2.1⟩
  rw [← hf x hx,← hf y hy,he]

end Erdos195.Parallel
