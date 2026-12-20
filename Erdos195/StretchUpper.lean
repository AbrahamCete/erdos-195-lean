import Erdos195.StretchBins

/-!
# Uniform gaps for both kinds of spatial extrema
-/

namespace Erdos195.Stretch

variable {R : RelationZ} {a b : ℤ}

theorem left_record (r : ℕ) :
    ∃ n : ℤ, 0 < n ∧ ∀ R : RelationZ, Line R → Safe 0 R →
      ∀ a : ℤ, ∃ x, a < x ∧ x ≤ a+n ∧ Initial R r x := by
  classical
  obtain ⟨W,hw⟩ := Barrage.colour_interval 4 (Fin (r+1))
  have hw' : 0 < W := by
    obtain ⟨_,_,_,hd,hu,_⟩ := hw (fun _ => 0)
    omega
  let w := (r:ℤ)+1
  refine ⟨W*w,by unfold w; positivity,?_⟩
  intro R h hs a
  by_contra! hn
  choose u hu using fun i : ℕ => bin h (a+1+i*w) r
  let f := fun i : ℕ => a+1+i*w+(u i).val
  have hr := row (w := w) rfl h f hu hn
  obtain ⟨b,d,c,hd,_,hc⟩ := hw u
  have ht (i : ℕ) (hi : i < 4) :
      f (b+d*i) = a+1+((b:ℤ)+d*i)*w+c.val := by
    unfold f
    rw [(hc i hi).2]
    push_cast
    rfl
  have hh (i : ℕ) (hi : i < 3) : R (f (b+d*i)) (f (b+d*(i+1))) := by
    apply hr _ _ _ (hc _ (by omega)).1
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h₀ := hh 0 (by decide)
  have h₁ := hh 1 (by decide)
  have h₂ := hh 2 (by decide)
  have h₃ : f (b+d*2) = 2*f (b+d*1)-f (b+d*0) := by
    rw [ht 2 (by decide), ht 1 (by decide), ht 0 (by decide)]
    push_cast
    ring
  have h₄ : f (b+d*3) = 3*f (b+d*1)-2*f (b+d*0) := by
    rw [ht 3 (by decide), ht 1 (by decide), ht 0 (by decide)]
    push_cast
    ring
  change R _ (f (b+d*2)) at h₁
  change R _ (f (b+d*3)) at h₂
  rw [h₃] at h₁ h₂
  rw [h₄] at h₂
  exact hs _ _ (by simp) h₀ h₁ h₂

theorem affine (hs : Safe 0 R) (a b : ℤ) :
    Safe 0 (fun x y => R (a+b*x) (a+b*y)) := by
  intro x y _ hx hy hz
  rw [show a+b*(2*y-x) = 2*(a+b*y)-(a+b*x) by ring] at hy hz
  rw [show a+b*(3*y-2*x) = 3*(a+b*y)-2*(a+b*x) by ring] at hz
  exact hs _ _ (by simp) hx hy hz

theorem reverse (hs : Safe 0 R) : Safe 0 (fun x y => R y x) := by
  intro x y _ hx hy hz
  apply hs _ _ (by simp) hz
  · rw [show 2*(2*y-x)-(3*y-2*x) = y by ring]; exact hy
  · rw [show 2*(2*y-x)-(3*y-2*x) = y by ring,
      show 3*(2*y-x)-2*(3*y-2*x) = x by ring]; exact hx

theorem between (h : Line R) {r x y : ℤ} (hxy : x ≤ y) (hx : Initial R r x)
    (hy : ∀ t, y < t → t ≤ y+r → R y t) :
    ∃ z, x ≤ z ∧ z ≤ y ∧ Valley R r z := by
  obtain ⟨z,hz⟩ := earliest h x y hxy
  have hz₁ := hz.1
  have hz₂ := hz.2.1
  refine ⟨z,hz₁,hz₂,?_⟩
  intro t ht hu hn
  by_cases h₁ : t < x
  · have ht' := hx t (by omega) h₁
    by_cases he : z = x
    · rwa [he]
    · exact h.trans (hz.precedes h le_rfl hxy he) ht'
  by_cases h₂ : y < t
  · have ht' := hy t h₂ (by omega)
    by_cases he : z = y
    · rwa [he]
    · exact h.trans (hz.precedes h hxy le_rfl he) ht'
  exact hz.precedes h (by omega) (by omega) hn

theorem upper (r : ℕ) :
    ∃ n : ℤ, 0 < n ∧ ∀ R : RelationZ, Line R → Safe 0 R →
      ∀ a : ℤ, ∃ x, a < x ∧ x ≤ a+n ∧ Valley R r x := by
  obtain ⟨n,hn,hu⟩ := left_record r
  refine ⟨2*n,by omega,?_⟩
  intro R h hs a
  obtain ⟨x,hx,hx',hi⟩ := hu R h hs a
  let S : RelationZ := fun i j => R (-i) (-j)
  have hl : Line S := h.pull neg_injective
  have hp : Safe 0 S := by simpa [S] using affine hs 0 (-1)
  obtain ⟨y,hy,hy',hj⟩ := hu S hl hp (-a-2*n-1)
  have hr : ∀ t, -y < t → t ≤ -y+r → R (-y) t := by
    intro t ht ht'
    simpa [S] using hj (-t) (by omega) (by omega)
  obtain ⟨z,hz,hz',hv⟩ := between h (by omega) hi hr
  exact ⟨z,by omega,by omega,hv⟩

theorem lattice (r : ℕ) :
    ∃ n : ℤ, 0 < n ∧ ∀ R : RelationZ, Line R → Safe 0 R →
      ∀ a b : ℤ, b ≠ 0 → ∃ x y : ℤ, 0 < x ∧ x ≤ n ∧ 0 < y ∧ y ≤ n ∧
        Valley (fun i j => R (a+b*i) (a+b*j)) r x ∧
        Valley (fun i j => R (a+b*j) (a+b*i)) r y := by
  obtain ⟨n,hn,hu⟩ := upper r
  refine ⟨n,hn,?_⟩
  intro R h hs a b hb
  have hl : Line (fun i j => R (a+b*i) (a+b*j)) :=
    h.pull (s := fun i => a+b*i) (fun _ _ he => mul_left_cancel₀ hb (add_left_cancel he))
  obtain ⟨x,hx,hx',hv⟩ := hu _ hl (affine hs a b) 0
  obtain ⟨y,hy,hy',hw⟩ := hu _ hl.rev (reverse (affine hs a b)) 0
  exact ⟨x,y,hx,by omega,hy,by omega,hv,hw⟩

end Erdos195.Stretch
