import Erdos195.PivotPath
import Erdos195.PivotCertificate

/-!
# Projection along a finite orbit

The two lanes use the maximum rank in a column along the moving
offsets U and the rank at the stationary offset B. Two exposed
ramps whose projected marks disagree will meet at one actual integer:
the recombination identity is `2*B-U(j+1) = 3*U(j)-2*B`.
-/

namespace Erdos195.Pivot

open Ray Finset

structure Grid (p : Ranking) (n W T : ℕ) : Prop where
  large : W < T
  inside : ∀ i u : ℤ, i.natAbs ≤ 12 → 0 ≤ u → u < W → p (i*T+u) < n
  outside : ∀ i u : ℤ, 59 < i.natAbs → i.natAbs ≤ 295 → 0 ≤ u → u < W → n ≤ p (i*T+u)
  start : ∀ i u v : ℤ, i ≠ 0 → i.natAbs ≤ 59 → 0 ≤ u → u < W → 0 ≤ v → v < W →
    p v < p (i*T+u)

structure Orbit (p : Ranking) (n W T k : ℕ) (A B : ℤ) where
  S : Set ℤ
  r : ℕ
  l : ℕ
  U : ℕ → ℤ
  lt : l < r
  split : Split k A B
  step : (2:ℤ)^(k+1) ∣ (T:ℤ)
  base : B ∈ S
  range : ∀ u ∈ S, 0 ≤ u ∧ u < W
  fast : ∀ j ≤ r, U j ∈ S
  side : ∀ j ≤ r, Face k A (U j)
  third : ∀ j < r, 2*U j-B ∈ S
  last : ∀ j < r, 3*U j-2*B ∈ S
  extra : ∀ j < r, 3*B-2*U (j+1) ∈ S
  match_at : ∀ j < r, 2*B-U (j+1) = 3*U j-2*B
  status : ∀ i : ℤ, i.natAbs ≤ 295 → ∀ u ∈ S, p (i*T+u) < n ↔ p (i*T+B) < n
  aligned : ∀ i j : ℤ, i.natAbs ≤ 59 → j.natAbs ≤ 59 → ∀ u ∈ S,
    p (i*T+u) < p (j*T+u) ↔ p (i*T+B) < p (j*T+B)
  repeat_at : ∀ i j : ℤ, i.natAbs ≤ 59 → j.natAbs ≤ 59 →
    (p (i*T+U r) < p (j*T+B) ↔ p (i*T+U l) < p (j*T+B))

variable {p : Ranking} {n W T k : ℕ} {A B : ℤ}

private theorem col_unique {i j u v : ℤ} (h : i*T+u = j*T+v)
    (hu : 0 ≤ u ∧ u < T) (hv : 0 ≤ v ∧ v < T) : i = j ∧ u = v := by
  have he : (i-j)*T = v-u := by rw [sub_mul]; omega
  have hb : (i-j).natAbs * T = (v-u).natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs he
  have hij : i = j := by
    by_contra hn
    have := Nat.mul_le_mul_right T (show 1 ≤ (i-j).natAbs from by omega)
    omega
  subst j
  exact ⟨rfl,by omega⟩

namespace Orbit

variable (o : Orbit p n W T k A B)

def time (i : ℤ) (u : ℕ) :=
  if u = 0 then (Finset.range o.r).sup (fun j => p (i*T+o.U j)) else p (i*T+B)

theorem slow (i : ℤ) : o.time i 1 = p (i*T+B) := by simp [time]

theorem max_le (i : ℤ) (j : ℕ) (hj : j < o.r) :
    p (i*T+o.U j) ≤ o.time i 0 := by
  simp only [time, ite_true]
  exact le_sup (f := fun z => p (i*T+o.U z)) (mem_range.mpr hj)

theorem hit (i : ℤ) : ∃ j < o.r, o.time i 0 = p (i*T+o.U j) := by
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image (Finset.range o.r)
    (fun z => p (i*T+o.U z)) ⟨o.l,mem_range.mpr o.lt⟩
  refine ⟨j,mem_range.mp hj,le_antisymm ?_ (o.max_le _ _ (mem_range.mp hj))⟩
  simp only [time, ite_true]
  exact Finset.sup_le h

theorem point (i : ℤ) (u : ℕ) (hu : u ≤ 1) : ∃ x ∈ o.S,
    Face k (if u = 0 then A else B) x ∧ o.time i u = p (i*T+x) := by
  rcases (show u = 0 ∨ u = 1 from by omega) with rfl | rfl
  · obtain ⟨j,hj,h⟩ := o.hit i
    exact ⟨_,o.fast j hj.le,o.side j hj.le,h⟩
  · exact ⟨_,o.base,Face.refl _ _,o.slow i⟩

theorem distinct (hp : Function.Injective p) (hW : W < T) (i : ℤ) (u : ℕ)
    (j : ℤ) (v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (hn : i ≠ j ∨ u ≠ v) :
    o.time i u ≠ o.time j v := by
  obtain ⟨x,hx,hf,h⟩ := o.point i u hu
  obtain ⟨y,hy,hg,g⟩ := o.point j v hv
  obtain ⟨ha,hb⟩ := o.range _ hx
  obtain ⟨hc,hd⟩ := o.range _ hy
  rw [h,g]
  intro he
  obtain ⟨rfl,rfl⟩ := col_unique (hp he) ⟨ha,by omega⟩ ⟨hc,by omega⟩
  rcases (show (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) from by omega) with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Face.ne o.split hf hg rfl
  · exact Face.ne o.split hg hf rfl

theorem initial (g : Grid p n W T) (i : ℤ) (u v : ℕ) (hn : i ≠ 0)
    (hi : i.natAbs ≤ 59) (hu : u ≤ 1) (hv : v ≤ 1) : o.time 0 v < o.time i u := by
  obtain ⟨x,hx,_,hx'⟩ := o.point i u hu
  obtain ⟨y,hy,_,hy'⟩ := o.point 0 v hv
  rw [hx',hy',zero_mul,zero_add]
  exact g.start _ _ _ hn hi (o.range _ hx).1 (o.range _ hx).2 (o.range _ hy).1 (o.range _ hy).2

theorem same (i : ℤ) (u : ℕ) (hi : i.natAbs ≤ 295) (hu : u ≤ 1) :
    o.time i u < n ↔ p (i*T+B) < n := by
  obtain ⟨x,hx,_,h⟩ := o.point i u hu
  rw [h]
  exact o.status _ hi _ hx

theorem agree (i j : ℤ) (hi : i.natAbs ≤ 59) (hj : j.natAbs ≤ 59) :
    o.time i 0 < o.time j 0 ↔ p (i*T+B) < p (j*T+B) := by
  constructor
  · intro h
    obtain ⟨z,hz,h'⟩ := o.hit j
    apply (o.aligned _ _ hi hj _ (o.fast z hz.le)).mp
    exact (o.max_le i z hz).trans_lt (h.trans_eq h')
  · intro h
    obtain ⟨z,hz,h'⟩ := o.hit i
    rw [h']
    exact ((o.aligned _ _ hi hj _ (o.fast z hz.le)).mpr h).trans_le (o.max_le j z hz)

theorem closes (hc : Closed p n) (g : Grid p n W T) (i j : ℤ)
    (hi : i.natAbs ≤ 59) (hj : j.natAbs ≤ 59) (hk : (2*j-i).natAbs ≤ 59)
    (hij : o.time i 0 < o.time j 0) (hjk : o.time j 0 < o.time (2*j-i) 0)
    (hold : p ((2*j-i)*T+B) < n) :
    p ((3*j-2*i)*T+B) < n ∧ o.time (3*j-2*i) 0 < o.time (2*j-i) 0 := by
  have h := hc _ _ ((o.agree _ _ hi hj).mp hij)
  rw [show 2*(j*T+B)-(i*T+B) = (2*j-i)*T+B by ring,
      show 3*(j*T+B)-2*(i*T+B) = (3*j-2*i)*T+B by ring] at h
  have hl := h ((o.agree _ _ hj hk).mp hjk) hold
  have hm := hl.trans hold
  have hb : (3*j-2*i).natAbs ≤ 59 := by
    by_contra! hbig
    exact not_lt_of_ge (g.outside _ B hbig (by omega)
      (o.range _ o.base).1 (o.range _ o.base).2) hm
  exact ⟨hm,(o.agree _ _ hb hk).mpr hl⟩

end Orbit
end Erdos195.Pivot
