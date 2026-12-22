import Erdos195.SquallCount

/-! # Outward transport at an arbitrary modulus and a single time cut -/

namespace Erdos195.Squall
open Erdos195.Span Finset

noncomputable def flag (M : ℕ → Prop) (i : ℕ) : ℕ := by
  classical
  exact if M i then 1 else 0

def blank (_ : ℕ) : Prop := False

noncomputable def density (M : ℕ → Prop) (d : ℕ) :=
  (count (flag M) 0 d:ℝ) / d

noncomputable def mass (p : Ranking) (M : ℕ → Prop) (T X : ℕ) :=
  (count (tick p M T) (2*X) (2*X):ℝ) / (2*X)

variable {p : Ranking} {X d B a b c n T i : ℕ} {M : ℕ → Prop} {f : ℕ → ℕ}

theorem density.card (M : ℕ → Prop) (d : ℕ) :
    density M d = by classical exact (#{i ∈ range d | M i}:ℝ)/d := by
  classical
  simp only [density,count,flag,zero_add,sum_boole,Nat.cast_id]

theorem density.le (M : ℕ → Prop) (d : ℕ) : density M d ≤ 1 := by
  by_cases h : d=0
  · simp [density,h]
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
  rw [one_mul]
  exact_mod_cast count.unit (f := flag M) (by intro i;unfold flag;split <;> omega) 0 d

theorem Period.equal (e : Period M d) (a : ℕ) :
    count (flag M) a d = count (flag M) 0 d := by
  have hh : count (flag M) d a = count (flag M) 0 a := by
    refine sum_congr rfl fun i _ => ?_
    have he : M (d+i) ↔ M (0+i) :=
      e (by rw [add_comm d,zero_add,Nat.add_mod_right])
    unfold flag
    split_ifs <;> grind
  have h := count.add (flag M) 0 a d
  rw [add_comm a,count.add,zero_add,zero_add,hh] at h
  omega

theorem Period.cost (e : Period M d) (hd : 0 < d) (a n : ℕ) :
    d*count (flag M) a n ≤ n*count (flag M) 0 d + d*d := by
  let k := n/d
  have h : count (flag M) a (d*k) = k*count (flag M) 0 d := by
    rw [count.mult]
    simp only [e.equal,sum_const,card_range,smul_eq_mul]
  have hu : count (flag M) a n ≤ k*count (flag M) 0 d + d := by
    conv => lhs;rw [←Nat.div_add_mod n d, count.add,h]
    exact Nat.add_le_add_left ((count.unit (f := flag M)
      (by intro i;unfold flag;split <;> omega) _ _).trans (Nat.mod_lt n hd).le) _
  apply (Nat.mul_le_mul_left d hu).trans
  rw [mul_add,←mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_div_le ..)) _

theorem mass.le (p : Ranking) (M : ℕ → Prop) (T X : ℕ) :
    mass p blank T X ≤ mass p M T X := by
  have h : count (tick p blank T) (2*X) (2*X) ≤ count (tick p M T) (2*X) (2*X) :=
    sum_le_sum fun _ _ => tick_mono fun _ g => False.elim g
  unfold mass
  gcongr

theorem mass.mono {N : ℕ → Prop} (h : ∀ i, M i → N i) :
    mass p M T X ≤ mass p N T X := by
  unfold mass count
  gcongr
  exact tick_mono h

theorem mass.extra {N : ℕ → Prop} (hd : 0 < d) (hb : 0 < B) (h : B*d ≤ X) (e : Period M d) :
    mass p (fun i => M i ∨ N i) T X ≤ mass p N T X + density M d + 1/B := by
  have hx : 0 < X := lt_of_lt_of_le (Nat.mul_pos hb hd) h
  let v := count (flag M) (2*X) (2*X)
  have hc : count (tick p (fun i => M i ∨ N i) T) (2*X) (2*X) ≤
      count (tick p N T) (2*X) (2*X) + v := by
    unfold v count
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold tick flag
    split_ifs <;> grind
  have he : (d:ℝ)*v ≤ (2*X:ℝ)*count (flag M) 0 d + d*d := by
    exact_mod_cast e.cost hd (2*X) (2*X)
  have hu : (v:ℝ) / (2*X) ≤ density M d + 1/B := by
    unfold density
    have hh : (B:ℝ)*d ≤ X := by exact_mod_cast h
    field_simp
    linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ B),
      mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ d),show (0:ℝ) ≤ X*d by positivity]
  unfold mass
  rw [add_assoc]
  apply le_trans _ (add_le_add_right hu _)
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem mass.bound (hd : 0 < d) (hb : 0 < B) (h : B*d ≤ X) (e : Period M d) :
    mass p M T X ≤ mass p blank T X + density M d + 1/B := by
  refine le_trans ?_ (mass.extra (p := p) (T := T) hd hb h e)
  exact mass.mono fun _ => Or.inl

theorem Deal.drop (q : Deal X d B) (hp : Function.Injective p) (h4 : Protected p X)
    (z : Covers p X d B M) (T : ℕ) :
    mass p M T X ≤ mass p M T (2*X) + 66/B := by
  have hb := q.pos
  have hx : 0 < X := (Nat.mul_pos q.mesh q.size).trans_le q.short
  let f := tick p M T
  have hh : 2*B*count f (2*X) (2*X) ≤ B*count f (4*X) (4*X)+264*X := by
    have h₁ := q.move hp h4 z (a := 2*X) (D := 2*X) (t := 2*X) le_rfl (by omega) T
    have h₂ := q.move hp h4 z (a := 2*X) (D := 4*X) (t := 2*X) le_rfl (by omega) T
    have he : count f (4*X) (4*X) = count f (4*X) (2*X)+count f (6*X) (2*X) := by
      have he := count.add f (4*X) (2*X) (2*X)
      rwa [show 4*X+2*X=6*X by omega,show 2*X+2*X=4*X by omega] at he
    rw [show 2*X+2*X=4*X by omega] at h₁
    rw [show 2*X+4*X=6*X by omega] at h₂
    rw [he,mul_add,mul_assoc]
    unfold f
    omega
  have hr : 2*(B:ℝ)*count f (2*X) (2*X) ≤ B*count f (4*X) (4*X)+264*X := by
    exact_mod_cast hh
  unfold mass
  rw [show 2*(2*X)=4*X by omega]
  push_cast
  change (count f (2*X) (2*X):ℝ)/(2*X) ≤ (count f (4*X) (4*X):ℝ)/(2*(2*X))+66/B
  field_simp
  linarith

theorem fall (hp : Function.Injective p) (h4 : Protected p X)
    (hd : 0 < d) (hb : 0 < B) (hf : Fits X d B) (T : ℕ) :
    mass p blank T X ≤ mass p blank T (2*X) + density (Hit p X d B) d + 67/B := by
  obtain ⟨q⟩ := deal hd hb hf
  have hm : Period (Hit p X d B) d := fun _ _ e => ⟨fun h => h.modulo e,fun h => h.modulo e.symm⟩
  have ht := q.drop hp h4 (M := Hit p X d B) ⟨hm,fun _ => id⟩ T
  have hi := mass.bound (p := p) (T := T) hd hb
    ((Nat.mul_le_mul_left B (Nat.le_mul_of_pos_right _ q.size)).trans
      (q.small.trans (show X ≤ 2*X by omega))) hm
  rw [show (67:ℝ)/B = 1/(B:ℝ) + 66/B by rw [←add_div];norm_num]
  rw [←add_assoc]
  exact (mass.le ..).trans (ht.trans (add_le_add_left hi _))

end Erdos195.Squall
