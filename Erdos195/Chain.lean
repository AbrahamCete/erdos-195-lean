import Erdos195.Markers
import Erdos195.Stages

/-!
# Alternating independent packets

In the limit a point uses its first eligible row, not every row
in whose support it appears. In particular, reusing an old marker
causes no duplicate in the enumeration.
-/

namespace Erdos195.Packets

open Island Ray Thin

structure Row where
  K : ℕ
  p : Data
  cover : Covers p (K+1)
  packet : Packet p
  service : Service p (central K)

structure Chain where
  rows : ℕ → Row
  next : ∀ i, 100*((rows i).p.cap + (rows i).K + 2) < (rows (i+1)).K
  align : ∀ i, Aligned (rows (i+1)).p (dual (rows i).p.e) (rows (i+1)).K

theorem Cofinal.chain (H : Cofinal) : Nonempty Chain := by
  have supply (k : ℕ) (q : Preference) : ∃ t : Row, k < t.K ∧ Aligned t.p q t.K := by
    obtain ⟨p,hc,hp,hs,h⟩ := H.align (k+1) q (k+2)
    exact ⟨⟨k+1,p,hc,hp,hs⟩,Nat.lt_succ_self k,h⟩
  obtain ⟨r,_,_⟩ := supply 0 (fun _ _ => 0)
  have succ (t : Row) := supply (100*(t.p.cap + t.K + 2)) (dual t.p.e)
  choose step h₁ h₂ using succ
  let rows : ℕ → Row := Nat.rec r (fun _ t => step t)
  exact ⟨⟨rows, fun i => h₁ (rows i), fun i => h₂ (rows i)⟩⟩

namespace Chain

variable (p : Chain) {i j : ℕ} {a b x y : ℤ}

abbrev K (i : ℕ) := (p.rows i).K
abbrev D (i : ℕ) := (p.rows i).p

theorem grows (i : ℕ) : 100*((p.D i).cap+p.K i+2) < p.K (i+1) := p.next i

theorem inc : StrictMono p.K := strictMono_nat_of_lt_succ fun i => by
  have := p.grows i
  omega

def Fits (i : ℕ) (x : ℤ) := orient i x ∈ (p.D i).S

theorem fits_of_small (hx : 0 ≤ orient i x) (hb : (orient i x).natAbs ≤ p.K i) :
    p.Fits i x := (p.rows i).cover _ hx (by change orient i x < ((p.K i+1:ℕ):ℤ); omega)

theorem exists_stage (x : ℤ) : ∃ i, p.Fits i x := by
  let i := x.natAbs+1
  have hh := orient_size i x
  have h₁ : i ≤ p.K i := p.inc.id_le i
  have h₂ : i+1 ≤ p.K (i+1) := p.inc.id_le (i+1)
  rcases le_or_gt 0 (orient i x) with h | h
  · exact ⟨i,p.fits_of_small h (by unfold i at *; omega)⟩
  refine ⟨i+1,p.fits_of_small ?_ ?_⟩ <;> rw [orient_succ] <;> unfold rev
  · omega
  · unfold i at *
    omega

noncomputable def stage (x : ℤ) : ℕ := by
  classical
  exact Nat.find (p.exists_stage x)

theorem fits (x : ℤ) : p.Fits (p.stage x) x := by
  classical
  exact Nat.find_spec (p.exists_stage x)

theorem first (h : p.Fits i x) : p.stage x ≤ i := by
  classical
  exact Nat.find_min' (p.exists_stage x) h

noncomputable def visit (i : ℕ) (x : ℤ) := p.stage (orient i x)

theorem here (h : p.visit i x = i) : x ∈ (p.D i).S := by
  have he := p.fits (orient i x)
  change orient (p.visit i x) (orient i x) ∈ (p.D (p.visit i x)).S at he
  rwa [h,orient_twice] at he

theorem by_now (h : x ∈ (p.D i).S) : p.visit i x ≤ i := by
  apply p.first
  simpa only [Fits,orient_twice]

theorem present (h : i ≤ p.visit i x) (hx : x ∈ (p.D i).S) : p.visit i x = i :=
  le_antisymm (p.by_now hx) h

theorem small_next (h : p.stage x = i) : 100 * (x.natAbs+1) < p.K (i+1) := by
  have h₀ := p.fits x
  rw [h] at h₀
  have := (p.D i).bounded _ h₀
  have := orient_size i x
  have := p.grows i
  omega

theorem old (h : p.visit i x < i) : x.natAbs ≤ p.K i := by
  have := p.small_next (show p.stage (orient i x) = p.visit i x from rfl)
  have := p.inc.monotone (show p.visit i x+1 ≤ i from h)
  have := orient_size i x
  omega

/-- An old positive marker's entire opposite-side neighbourhood up to
twice its magnitude has been visited strictly before this stage. -/
theorem prior (ha : p.visit i a < i) (hx : x < 0) (hl : -2*a ≤ x) :
    p.visit i x < i := by
  let j := p.visit i a
  have hj : j < i := ha
  have he := ((p.D j).bounded _ (p.fits (orient i a))).1
  change 0 ≤ orient j (orient i a) at he
  have hg : j+1 < i := by
    by_contra! h
    have hji : i = j+1 := by omega
    rw [hji, orient_succ] at he
    have hor : orient j (rev (orient j a)) = rev a := by
      unfold orient
      split <;> simp
    rw [hor] at he
    unfold rev at he
    omega
  have hsame : orient j (orient i x) = x := by
    unfold orient rev at *
    split_ifs at he ⊢ <;> omega
  refine lt_of_le_of_lt (p.first (i := j+1) (x := orient i x) (p.fits_of_small ?_ ?_)) hg
  · rw [orient_succ,hsame]
    unfold rev
    omega
  · have := p.small_next (show p.stage (orient i a) = j from rfl)
    have := orient_size i a
    rw [orient_succ,hsame]
    unfold rev
    omega

def Near (i : ℕ) (x : ℤ) := 10*x.natAbs ≤ p.K (i+1)

theorem negative (hf : i < p.visit i x) (hn : p.Near i x) (hx : x < 0) :
    p.visit i x = i+1 := by
  have hu : p.visit i x ≤ i+1 := by
    apply p.first
    apply p.fits_of_small <;> rw [orient_succ,orient_twice] <;> unfold rev
    · omega
    · unfold Near at hn; omega
  omega

theorem positive (hf : i < p.visit i x) (hn : p.Near i x) (hx : 0 ≤ x) :
    p.visit i x = i+2 := by
  have hu : p.visit i x ≤ i+2 := by
    apply p.first
    apply p.fits_of_small <;> rw [orient_two,orient_twice]
    · omega
    · have : p.K (i+1) < p.K (i+2) := p.inc (by omega)
      unfold Near at hn
      omega
  have he : p.visit i x ≠ i+1 := by
    intro h
    have hi := ((p.D (p.visit i x)).bounded _ (p.fits (orient i x))).1
    change 0 ≤ orient (p.visit i x) (orient i x) at hi
    rw [h,orient_succ,orient_twice] at hi
    unfold rev at hi
    omega
  omega

theorem shallow {k : ℕ} (s : Split k x y) (hx : p.Near i x) (hy : p.Near i y) :
    k < p.K (i+1) := by
  have h : p.K (i+1) < 2^p.K (i+1) := Nat.lt_two_pow_self
  unfold Near at *
  apply s.low
  omega

end Chain
end Erdos195.Packets
