import Erdos195.EscapePhase

/-!
# A predecessor in one of every three specified lanes

The predecessor runs at least 3/2 as far as the delayed point. Addressing
it modulo eight will let us make two of these gains while changing scale
by a factor of only two.
-/

namespace Erdos195.Escape

variable {p : Ranking} {x b j T : ℤ}

structure Ready (p : Ranking) (j T : ℤ) : Prop where
  road : Road p
  pos : 1 ≤ T
  sign : ∀ x : ℤ, T ≤ x → (p x < p (x+1) ↔ x%2 = j)
  gate : ∀ x : ℤ, T ≤ x → Gate p x

theorem Phase.ready (e : Phase p j) (h : Road p) : ∃ T, Ready p j T := by
  obtain ⟨A,hA⟩ := e.sign
  obtain ⟨B,hB⟩ := h.nodes.root
  exact ⟨max 1 (max A B),h,by omega,fun _ hu => hA _ (by omega),
    fun _ hu => hB _ (by omega)⟩

theorem Ready.spray (h : Ready p j T) (hb : 10*T+300 ≤ b) (he : b%2 ≠ j)
    (hx : 3*b ≤ 2*x) (hu : 5*(x+16) ≤ 8*b) (hp : x%2 = j) :
    ∃ c : ℤ, x ≤ c ∧ c ≤ x+16 ∧ c%8 = x%8 ∧ p c < p b := by
  let c (i : ℤ) := x+8*i
  let a (i : ℤ) := 2*b-c i
  -- Apply the three-lane argument to the reverse of both rank rows.
  obtain ⟨i,u,v,hi,hi',hu₁,hu₂,hv₁,hv₂,ha,hc⟩ :=
    lanes (α := ℕᵒᵈ) (fun z => p (a z)) (fun z => p (c z))
      (fun _ _ hz => by have := h.road.inj hz; unfold a c at this; omega)
      (fun _ _ hz => by have := h.road.inj hz; unfold c at this; omega)
  change p (a i) < p (a u) at ha
  change p (c i) < p (c v) at hc
  have ht := h.pos
  have hs : T ≤ a i := by unfold a c; omega
  have hc' : T ≤ c i := by unfold c; omega
  have h₁ : p (a i) < p b := (h.gate (a i) hs).high
    (by unfold a c; omega) (by unfold a c; omega) (by unfold a c; omega)
    ha ((h.sign (b-1) (by omega)).mpr (by omega) |>.trans_le (by simp))
    (by unfold a c; omega) (by unfold a c; omega) (by unfold a c; omega)
  let d := 2*c i-b
  have hd : (d-1)%2 = j := by
    rw [show d-1 = (b-1) + 2*(c i-b) by unfold d; omega,Int.add_mul_emod_self_left]
    omega
  have h₂ : p (c i) < p d := (h.gate (c i) hc').high
    (by unfold d c; omega) (by unfold d c; omega) (by unfold d c; omega)
    hc ((h.sign (d-1) (by unfold d c; omega)).mpr hd |>.trans_le (by simp))
    (by unfold c; omega) (by unfold c; omega) (by unfold c; omega)
  refine ⟨c i,by unfold c; omega,by unfold c; omega,by unfold c; omega,?_⟩
  apply (lt_or_gt_of_ne (h.road.inj.ne (show c i ≠ b by unfold c; omega))).resolve_right
  intro hl
  have hq := h.road.up (a i) (b-a i) (by omega) (by unfold a c; omega)
  rw [show a i+(b-a i) = b by omega,
      show a i+2*(b-a i) = c i by unfold a; omega,
      show a i+3*(b-a i) = d by unfold a d; omega] at hq
  exact hq h₁ hl h₂

theorem Ready.hit (h : Ready p j T) (hb : 10*T+300 ≤ b) (he : b%2 ≠ j)
    (r : ℤ) (hr : r%2 = j) :
    ∃ c : ℤ, 3*b ≤ 2*c ∧ c%8 = r%8 ∧ p c < p b := by
  let x := 2*b-b/2 + (r-(2*b-b/2))%8
  have hx : 3*b ≤ 2*x := by unfold x; omega
  have hu : 5*(x+16) ≤ 8*b := by have := h.pos; unfold x; omega
  obtain ⟨c,hc,_,hr',hp⟩ := h.spray hb he hx hu (by unfold x; omega)
  exact ⟨c,by omega,by unfold x at hr'; omega,hp⟩

theorem Ready.cost (h : Ready p j T) (hb : 10*T+300 ≤ b) (he : b%2 ≠ j)
    (hj : 0 ≤ j ∧ j < 2) : b ≤ 1024*(p b:ℤ) := by
  by_contra! hsmall
  let A := Fin (p b + 1)
  let x (i : A) := 2*b-b/2 + (j-(2*b-b/2))%2 + 24*(i.val:ℤ)
  have hr (i : A) : ∃ c, x i ≤ c ∧ c ≤ x i + 16 ∧ c%8 = x i%8 ∧ p c < p b := by
    have := i.isLt
    have := h.pos
    exact h.spray hb he (by unfold x; omega) (by unfold x; omega) (by unfold x; omega)
  choose c hc hu _ hp using hr
  let f (i : A) : Fin (p b) := ⟨p (c i),hp i⟩
  have hf : Function.Injective f := by
    intro i k hfk
    have eq := h.road.inj (show p (c i) = p (c k) from congrArg Fin.val hfk)
    have h₁ := hc i
    have h₂ := hu i
    have h₃ := hc k
    have h₄ := hu k
    unfold x at h₁ h₂ h₃ h₄
    exact Fin.ext (by omega)
  have := Fintype.card_le_of_injective f hf
  simp [A] at this

end Erdos195.Escape
