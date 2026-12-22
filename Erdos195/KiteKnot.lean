import Erdos195.KiteFit

/-! # Tie two anchor bills using one increasing map on an integer interval -/

namespace Erdos195.Kite

/-- A monotone map of a nonempty finite interval has a fixed point. -/
theorem tie {L U : ℤ} {F : ℤ → ℤ} (h : L ≤ U) (m : Monotone F)
    (b : ∀ i, L ≤ i → i ≤ U → L ≤ F i ∧ F i ≤ U) :
    ∃ i, L ≤ i ∧ i ≤ U ∧ F i = i := by
  classical
  have v : ∃ n : ℕ, ∃ i, L ≤ i ∧ i ≤ U ∧ F i ≤ i ∧ (i-L).toNat = n :=
    ⟨_,U,h,le_rfl,(b U h le_rfl).2,rfl⟩
  obtain ⟨i,a,c,d,e⟩ := Nat.find_spec v
  obtain ⟨x,y⟩ := b i a c
  have := Nat.find_min' v ⟨F i,x,y,m d,rfl⟩
  exact ⟨i,a,c,by omega⟩

/-- On one ray the extra digit is its own anchor bill. Above three it is
instead the digit coming from the opposite ray. -/
def face (σ e f : ℤ) := if σ = 1 then f else e

structure Pass (σ S E P w e f : ℤ) : Prop where
  low : E ≤ e
  high : e ≤ 1000*S*E
  digit : e%3 = (σ*w)%3
  error : 0 ≤ σ*trim σ P w (face σ e f) e ∧
    σ*trim σ P w (face σ e f) e ≤ 18*P

variable {σ S T D G E P w v : ℤ}

theorem Price.self (p : Price S T D G E P) (h : Limit S D w) :
    ∃ e, ∀ f, Pass (-1) S E P w e f := by
  let F := fit (-1) P w (-1*w)
  have m : Monotone F := fun _ _ i => fit_up p.pos i
  obtain ⟨e,a,b,c⟩ := tie p.limit.1 m (fun _ x y => p.clip (Or.inl rfl) h x y _)
  have z : e%3 = (-1*w)%3 := by
    conv_lhs => rw [← c]
    exact fit_residue
  have k := fit_error (w:=w) (e:=e) (r:=-1*w) (Or.inl rfl) p.pos
  change 0 ≤ -1*trim (-1) P w (F e) e ∧ -1*trim (-1) P w (F e) e ≤ 18*P at k
  rw [c] at k
  exact ⟨e,fun f => ⟨a,b,z,by simpa [face] using k⟩⟩

theorem Price.cross (p : Price S T D G E P) (h : Limit S D w)
    (i : Limit S D v) :
    ∃ e f, Pass 1 S E P w e f ∧ Pass 1 S E P v f e := by
  let F := fit 1 P w (1*v)
  let H := fit 1 P v (1*w)
  have m : Monotone (H ∘ F) := fun _ _ a => fit_down p.pos (fit_down p.pos a)
  have f : ∀ x, E ≤ x → x ≤ 1000*S*E → E ≤ F x ∧ F x ≤ 1000*S*E :=
    fun _ x y => p.clip (Or.inr rfl) h x y _
  obtain ⟨e,a,b,c⟩ := tie p.limit.1 m fun x u l =>
    p.clip (Or.inr rfl) i (f x u l).1 (f x u l).2 _
  change H (F e) = e at c
  have z : e%3 = (1*w)%3 := by
    conv_lhs => rw [← c]
    exact fit_residue
  have k := fit_error (w:=v) (e:=F e) (r:=1*w) (Or.inr rfl) p.pos
  change 0 ≤ 1*trim 1 P v (H (F e)) (F e) ∧ 1*trim 1 P v (H (F e)) (F e) ≤ 18*P at k
  rw [c] at k
  exact ⟨e,F e,⟨a,b,z,fit_error (Or.inr rfl) p.pos⟩,
    ⟨(f e a b).1,(f e a b).2,fit_residue,k⟩⟩

theorem Price.knot (p : Price S T D G E P) (s : Side σ)
    (h : Limit S D w) (i : Limit S D v) :
    ∃ e f, Pass σ S E P w e f ∧ Pass σ S E P v f e := by
  rcases s with rfl|rfl
  · obtain ⟨e,a⟩ := p.self h
    obtain ⟨f,b⟩ := p.self i
    exact ⟨e,f,a f,b e⟩
  exact p.cross h i

end Erdos195.Kite
