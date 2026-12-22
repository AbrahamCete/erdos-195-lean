import Erdos195.RillPanel

/-! # The lane cost is quadratic in the number of tested digits -/

namespace Erdos195.Rill

variable {J n d : ℕ} {R : RelationZ} {A : ℤ → Prop} {x r : ℤ}

private theorem up (v : Ladder (Panel J) R (n+1)) (h : Gain R (2*2^n) A)
    (hx : A x) (hi : R x (x+1)) (hr : Bit r) (he : x%2 ≠ r) (hd : d ≤ n) (hj : d ≤ J) :
    Cover (child A r) d (d+1) := by
  refine Exposed.words ?_ (v.down hr).far hd
  intro y hy
  obtain ⟨hl,hu⟩ := (h.down hr).stay hy
  refine ⟨hl,hu,?_⟩
  intro i ht hi'
  have hg := v.top
  rw [pow_succ'] at hg
  have hh := h.stay hx
  have hs := h.stay (x := 2*y+r) hy
  apply h.block (y := 2*y+r) hx hy
  refine hg.enter hh.1 hh.2 (by omega) (by omega) (by unfold Bit at hr;omega)
    i (by omega) hi ?_
  unfold Sub at hi'
  rw [show r+2*(2^n+1*(y-2^i))=2*2^n+(2*y+r)-2^(i+1) by ring,
      show r+2*(2^n+1*y)=2*2^n+(2*y+r) by ring] at hi'
  exact hi'

private theorem down (v : Ladder (Panel J) R (n+1)) (h : Gain R (2*2^n) A)
    (hx : A x) (hi : R (2*2^n+x-1) (2*2^n+x)) (hr : Bit r) (he : x%2 ≠ r)
    (hd : d ≤ n) (hj : d ≤ J) : Cover (child A r) d (d+1) := by
  let B (y : ℤ) := child A r (2^n-1-y)
  have ex : Exposed (Rev (Sub R r 2) (2^n)) n d B := by
    intro y hy
    obtain ⟨hl,hu⟩ := (h.down hr).stay (x := 2^n-1-y) hy
    refine ⟨by omega,by omega,?_⟩
    intro i ht hi'
    have hg := v.top
    rw [pow_succ'] at hg
    have hh := h.stay hx
    have hs := h.stay (x := 2*(2^n-1-y)+r) hy
    apply h.block (x := 2*(2^n-1-y)+r) hy hx
    refine hg.exit hs.1 hs.2 (by omega) (by omega) (by unfold Bit at hr;omega)
      i (by omega) ?_ hi
    unfold Rev Sub at hi'
    rw [show r+2*(2^n-1-y)=2*(2^n-1-y)+r by ring,
        show r+2*(2^n-1-(y-2^i))=2*(2^n-1-y)+r+2^(i+1) by ring] at hi'
    exact hi'
  refine (ex.words (v.down hr).near.rev hd).map (fun y => 2^n-1-y)
    (fun _ _ g => (Int.ModEq.refl _).sub g) ?_
  intro y hy
  exact ⟨2^n-1-y,by unfold B; rwa [show 2^n-1-(2^n-1-y)=y by omega],by omega⟩

private theorem sparse (v : Ladder (Panel J) R (n+1)) (h : Gain R (2*2^n) A)
    (hd : d ≤ n) (hj : d ≤ J) : ∃ r, Bit r ∧ Cover (child A r) d (d+1) := by
  by_cases ha : ∃ x, A x ∧ x%2=0
  · by_cases hb : ∃ y, A y ∧ y%2=1
    · have hv := v.top.rules
      rw [pow_succ'] at hv
      rcases h.trigger hv ha hb with ⟨x,hx,hi⟩|⟨x,hx,hi⟩
      · exact ⟨1-x%2,by unfold Bit;omega,
          up v h hx hi (by unfold Bit;omega) (by omega) hd hj⟩
      exact ⟨1-x%2,by unfold Bit;omega,
        down v h hx hi (by unfold Bit;omega) (by omega) hd hj⟩
    refine ⟨1,.inr rfl,(Cover.empty ?_ _).mono (by omega)⟩
    exact fun y hy => hb ⟨2*y+1,hy,by omega⟩
  refine ⟨0,.inl rfl,(Cover.empty ?_ _).mono (by omega)⟩
  exact fun y hy => ha ⟨2*y+0,hy,by omega⟩

/-- Descend in the unrestricted branch only, charging at most
d+1 words for the other branch. -/
theorem Gain.digits (h : Gain R (2^n) A) (v : Ladder (Panel J) R n)
    (hd : d ≤ n) (hj : d ≤ J) : Cover A d ((d+1)^2) := by
  induction d generalizing R n A with
  | zero => simpa using Cover.zero A
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ'] at h
      obtain ⟨r,hr,hc⟩ := sparse v h (d := d) (by omega) (by omega)
      have hr' : Bit (1-r) := by unfold Bit at *;omega
      exact (Cover.split hr hc (ih (h.down hr') (v.down hr') (by omega) (by omega))).mono
        (by nlinarith)

theorem Gain.batches {b k : ℕ} (h : Gain R (2^(J*k)) A) (v : Ladder (Panel J) R (J*k))
    (hc : (J+1)^2 ≤ b) : Cover A (J*k) (b^k) := by
  induction k generalizing R A with
  | zero => simpa using Cover.zero A
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm] at h v ⊢
    rw [pow_succ']
    refine ((h.digits v (d := J) (by omega) le_rfl).mono hc).blocks ?_
    intro r hr hr'
    rw [pow_add] at h
    exact ih (h.sub hr hr') (v.sub hr hr')

end Erdos195.Rill
