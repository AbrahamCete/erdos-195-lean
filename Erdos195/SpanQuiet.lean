import Erdos195.SpanLine
import Erdos195.BranchInvoice

/-! # A comparison budget rules out bursts and yields a global compass -/

namespace Erdos195.Branch
open Surge Flare Tide

variable {p : Ranking} {M : Budget}

private theorem reserve (M : Budget) (k : ℕ) :
    ∃ a : ℕ → ℕ, Cheap a ∧ ∀ j, 2*fee M (k+(j+2)) ≤ 2^(a j) := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (4*M.scale) (by decide : (1:ℤ) < 2)
  refine ⟨fun j => (j+(2+k+L))+M.rate (j+(2+k)),
    cheap_add (cheap_linear _) (cheap_shift M.cheap _),fun j => ?_⟩
  dsimp only
  let m := j+(2+k)
  rw [show k+(j+2) = m by unfold m;omega,show j+(2+k+L)=m+L by unfold m;omega,
    show j+(2+k)=m by rfl,fee,pow_add _ (m+L),pow_add _ m L]
  have h₀ := Grid.step (k := m)
  have h₁ := Grid.step (k := M.rate m)
  have h₂ := mul_le_mul_of_nonneg_right hL.le
    (by positivity : 0 ≤ (2:ℤ)^m+2^(M.rate m))
  have h₃ := le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℤ)^m) h₁
  have h₄ := le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℤ)^(M.rate m)) h₀
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity : (0:ℤ) ≤ 2^L)]

private theorem heavy {i j : ℕ} (hm : 10^26 ≤ M.scale) (hi : i ≤ j) :
    108*(2:ℤ)^i ≤ fee M j := by
  have h := mul_le_mul (by omega : 108 ≤ M.scale)
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hi) (by positivity) (by omega)
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by omega))

theorem Ample.no_burst (h : Ample p M) (h4 : FourFree p) (hm : 10^26 ≤ M.scale)
    (k : ℕ) (r : ℤ) : ¬ Burst (zoom p k r) := by
  intro hh
  obtain ⟨a,ha,hh'⟩ := reserve M k
  obtain ⟨j,X,E,_,hX,_,hE,_⟩ := hh a ha 0 0 (2*|r|)
  have hs : 1 < E.card := lt_of_le_of_lt (one_le_pow₀ (by decide)) hE.size
  obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ E, ∃ y ∈ E, x < y := by
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hs
    rcases lt_or_gt_of_ne hxy with e|e
    · exact ⟨x,hx,y,hy,e⟩
    · exact ⟨y,hy,x,hx,e⟩
  have hl := (hE.window x hx).1
  have ht := (hE.window y hy).2
  obtain ⟨s,hr⟩ := hE.pinned
  let d : ℤ := 2^(j+2)
  have hd : 0 < d := by unfold d; positivity
  have hv : d ∣ y-x := dvd_trans (pow_dvd_pow _ (by omega : j+2 ≤ j+4+a j))
    (Int.modEq_iff_dvd.mp ((hr x hx).trans (hr y hy).symm))
  obtain ⟨g,hg⟩ := hv
  have hgp := pos_of_mul_pos_right (show 0 < d*g by omega) hd.le
  have hh₀ : 2*fee M (k+(j+2)) ≤ x :=
    (hh' j).trans ((le_mul_of_one_le_right (by positivity) (show 1 ≤ y-x by omega)).trans
      ((hE.narrow _ hx _ hy).trans hl))
  obtain ⟨D,n,hD,w⟩ := h.view (r := r) (k := k)
    (show x=2^(j+2)*(0:ℤ)+x by ring) (by omega) hh₀
  have hh₁ : 108*d ≤ fee M (k+(j+2)) := heavy hm (by omega)
  let q := zoom p k r
  let P := zoom q (j+2) x
  have hf : FourFree P := affine_free (affine_free h4 k r) (j+2) x
  have he : d*g+x=y := by omega
  rcases hE.direction with hr|hr
  · have h₁ : Asc P 0 1 := by
      simpa [Asc,P,zoom,mul_comm ((2:ℤ)^(j+2)) 2,add_comm,q] using hr _ hx
    have h₂ : Asc P g 1 := by
      change q (d*g+x) < q (d*(g+1)+x) ∧ q (d*(g+1)+x) < q (d*(g+2*1)+x)
      rw [he,show d*(g+1)+x=y+d by linarith,show d*(g+2*1)+x=y+2*d by linarith]
      exact hr _ hy
    have := w.spacing (by omega) (fun u _ v _ => hf u v) hgp h₁ h₂
    change 3*x ≤ d*D at hD
    linarith [mul_lt_mul_of_pos_left this hd]
  · apply no_unit_fall w.toRun (by omega : (0:ℤ)-100 ≤ 0)
    simpa [Desc,zoom,mul_comm ((2:ℤ)^(j+2)) 2,add_comm] using hr _ hx

theorem Ample.calm (h : Ample p M) (hp : Function.Injective p) (h4 : FourFree p)
    (hm : 10^26 ≤ M.scale) : Calm p := by
  apply (calm_or_storm hp).resolve_right
  rintro ⟨k,r,e⟩
  exact e.elim (h.no_line hp h4 k r) (h.no_burst h4 hm k r)

theorem breakdown (hp : Function.Injective p) (h4 : FourFree p)
    (hm : 10^26 ≤ M.scale) (e : Ample p M) (w : Ample (Beacon.rev p) M) : False :=
  no_supply hm (compass hp h4 (e.calm hp h4 hm) (w.calm (Beacon.rev_inj hp)
    (reverse_free h4) hm)) e w

end Erdos195.Branch
