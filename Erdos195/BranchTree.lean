import Erdos195.BranchDebt

/-!
# A finite returning tree at one cut

The left call takes place in the slow child. Project the whole return
into the fast child, then start the right call at its *new* height.
Thus the debt differences telescope, although the two calls are in
disjoint residue classes. A cell too close to an unfunded descendant
is a leaf as well; its lost mass is paid by the cell's defect weight.
-/

namespace Erdos195.Branch.Grid
open Beacon

variable {M : Budget} {j L H Y B : ℤ} {k d r t n y z a : ℕ} {v : Grid M k}

private def Earn (v : Grid M k) (n : ℕ) (j H : ℤ) (y d r : ℕ) : Prop :=
  ∃ (Y : ℤ) (t z : ℕ), H ≤ Y ∧ M.tier z ≤ Y ∧ 2 ≤ t ∧ t ≤ r ∧
    Return v n j H Y t d ∧ mass d r / 2^k ≤ M.debt y - M.debt z + 2^17*v.tax

private theorem terminal (s : Stock v n L H d) (hd : 15 ≤ d) (hr : 2 ≤ r)
    (hj : Phase v.q j) (lv : v.Live 16) (hp : 128*fee M (k+16) ≤ H) (hy : M.tier y ≤ H)
    (h : d ≤ 15 ∨ r ≤ 2 ∨ H < 128*fee M (k+17) ∨ ¬v.Live 17) : Earn v n j H y d r := by
  obtain ⟨Y,hY,w⟩ := leaf s hd hj lv hp
  have := s.pos
  refine ⟨Y,2,y+1,by omega,by rw [M.tier_succ];omega,le_rfl,hr,w,?_⟩
  have hw := M.drop y k
  by_cases hv : v.Live 17
  · have := v.tax_nonneg
    apply le_trans _ (hw.trans (le_add_of_nonneg_right (by positivity)))
    apply div_le_div_of_nonneg_right _ (by positivity)
    split
    · exact mass_le _ _
    · rename_i hne
      have ht := h.imp_right fun h => h.imp_right fun h => h.resolve_right (not_not.mpr hv)
      have := M.afford v.pos.le (le_of_not_gt hne)
      exact mass_zero (by omega)
  have he : 0 ≤ M.debt y - M.debt (y+1) := le_trans (by split_ifs <;> positivity) hw
  apply le_trans _ (le_add_of_nonneg_left he)
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
  rw [show (2:ℝ)^17*v.tax*2^k = v.tax*2^(k+17) by rw [pow_add];ring]
  exact (mass_le d r).trans (lt_of_not_ge hv).le

private theorem combine (hs : Split v.w) (j : ℤ) {i : ℕ} (hd : 16 ≤ d) (hr : 3 ≤ r)
    (h : mass (d-1) (d-2) / 2^(k+1) ≤ M.debt y - M.debt i + 2^17*(v.down (1-j)).tax)
    (h' : mass (d+2) (r-1) / 2^(k+1) ≤ M.debt i - M.debt z + 2^17*(v.down j).tax) :
    mass d r / 2^k ≤ M.debt y - M.debt z + 2^17*v.tax := by
  have hb := add_le_add h h'
  rw [←add_div] at hb
  refine le_trans ?_ (hb.trans ?_)
  · rw [pow_succ]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (mass_split hd hr) (by positivity : 0 ≤ (2:ℝ)^k)]
  · linarith [v.tax_split hs j]

private theorem trim {e : ℕ} (s : Return v n j H Y t d) (he : e ≤ d) :
    Return v n j H Y t e := by
  obtain ⟨b,T,hb,ht,hg,hs,hh⟩ := s
  exact ⟨b,T,hb,ht,hg,hs.weaken he,hh.weaken he⟩

private theorem grow (hs : Split v.w) (b : ℕ) (hB : ∀ x : ℤ, B ≤ x → n ≤ v.p x) (hb : B ≤ (k:ℤ)+b)
    (s : Stock v n L H d) (hd : 15 ≤ d) (hr : 2 ≤ r) (hj : Phase v.q j)
    (lv : v.Live 16) (hp : 128*fee M (k+16) ≤ H) (hy : M.tier y ≤ H) : Earn v n j H y d r := by
  induction b generalizing k v j L H d r y with
  | zero =>
    obtain ⟨_,_,_,_,_,_,hh⟩ := s
    obtain ⟨x,hx⟩ := hh 0
    have h₀ : (k:ℤ) < 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    have := fee_mono v.pos.le (show k ≤ k+16 by omega)
    have := v.enough
    exact False.elim (not_le_of_gt hx.1 (hB (v.u (0+2^d*x)) (by have := hx.2;omega)))
  | succ b ih =>
    by_cases h : d ≤ 15 ∨ r ≤ 2 ∨ H < 128*fee M (k+17) ∨ ¬v.Live 17
    · exact terminal s hd hr hj lv hp hy h
    push Not at h
    have ls := h.2.2.2
    have hd' : 16 ≤ d := by omega
    have hr' : 3 ≤ r := by omega
    obtain ⟨l,hl⟩ := (ls.down (1-j)).phase
    have h₁ := (s.trim (show d-1+1 ≤ d by omega)).down (1-j)
    have hh : 128*fee M (k+1+16) ≤ H := show 128*fee M (k+17) ≤ H by omega
    obtain ⟨U,t,i,hU,hi,ht,ht',w,he⟩ := ih (v := v.down (1-j)) hs hB (by omega)
      h₁ (by omega) (by omega : 2 ≤ d-2) hl (ls.down _) hh hy
    have := fee_mono v.pos.le (show k+2 ≤ k+16 by omega)
    obtain ⟨V,hV,hv⟩ := fork s (lv.trim (by decide)) (by omega) hj hl w (by omega) (by omega)
    obtain ⟨q,hq⟩ := (ls.down j).phase
    obtain ⟨W,u,z,hW,hz,hu,hu',g,he'⟩ := ih (v := v.down j) hs hB (by omega)
      (hv.trim (show d+2 ≤ t+1+(d-1) by omega)) (by omega) (by omega : 2 ≤ r-1)
      hq (ls.down _) (by omega) (hi.trans hV)
    exact ⟨W,u+1,z,by omega,hz,by omega,by omega,
      trim (g.up hj.bit (by omega : H ≤ V)) (by omega), combine hs j hd' hr' he he'⟩

/-- At each fixed level the high threshold of a sufficiently rich state
is uniformly bounded, independently of the chronological cut. -/
theorem ceiling (M : Budget) (k : ℕ) : ∃ U : ℤ, ∀ (v : Grid M k) (n : ℕ) (L H : ℤ),
    Split v.w → v.Live 19 → Stock v n L H 23 → H < U := by
  obtain ⟨y,hy⟩ := M.small (show (0:ℝ) < (1/4) / 2^k by positivity)
  refine ⟨max (128*fee M (k+16)) (M.tier y),fun v n L H hs lv s => ?_⟩
  by_contra! h
  obtain ⟨j,hj⟩ := lv.phase
  obtain ⟨B,hB⟩ := prior v.east.inj n
  obtain ⟨_,_,z,_,_,_,_,_,he⟩ := grow hs B.toNat hB (by omega)
    s (by decide) (by decide : 2 ≤ 5) hj (lv.trim (by decide)) (by omega) (by omega : M.tier y ≤ H)
  have hv : 2^17 * v.tax ≤ (1/4:ℝ) / 2^k := by
    apply (le_div_iff₀ (by positivity)).mpr
    unfold Live at lv
    rw [pow_add] at lv
    linarith
  have hh := div_lt_div_of_pos_right seed_mass (by positivity : 0 < (2:ℝ)^k)
  rw [show (1:ℝ)/2=1/4+1/4 by norm_num,add_div] at hh
  linarith [M.nonneg z]

end Erdos195.Branch.Grid
