import Erdos195.PivotOrbit

/-!
# Synchronising the two ramps

It is not enough for two abstract Boolean labels to disagree. The
disagreement needs to be at the same unvisited integer, which may depend
on the maximum selected on a different column. The repeated matrix
allows a one-step lookahead even at the last maximiser.
-/

namespace Erdos195.Pivot

open Ray

variable {p : Ranking} {n W T k : ℕ} {A B : ℤ}

private theorem expand {u : ℤ} (s : Split k A B) (h : Face k A u) :
    Face k B (2*u-B) ∧ Face k B (3*B-2*u) ∧ Face k A (3*u-2*B) := by
  obtain ⟨r,a,b,_,_,_,ha,hb⟩ := s
  obtain ⟨j,hj⟩ := h
  have he := eq_add_of_sub_eq hj
  rw [ha,pow_succ] at he
  rw [he,hb,ha]
  refine ⟨⟨a-b+2*j,?_⟩,⟨b-a-2*j,?_⟩,⟨a-b+3*j,?_⟩⟩ <;> ring

namespace Orbit

variable (o : Orbit p n W T k A B)

/-- A mark means that some exposed pair on lanes 0,1 projects to
this third column. -/
def mark (x : ℤ) := ∃ i j : ℤ, i.natAbs ≤ 59 ∧ j.natAbs ≤ 59 ∧ i ≠ j ∧
  p (j*T+B) < n ∧ o.time i 0 < o.time j 1 ∧
  ¬ p ((2*j-i)*T+B) < n ∧ ¬ p ((3*j-2*i)*T+B) < n ∧ x = 2*j-i

theorem lookahead {i j : ℤ} (hi : i.natAbs ≤ 59) (hj : j.natAbs ≤ 59)
    (h : o.time i 0 < o.time j 1) (z : ℕ) (hz : z < o.r) :
    p (i*T+o.U (z+1)) < p (j*T+B) := by
  rw [o.slow] at h
  rcases Nat.lt_or_eq_of_le hz with he | he
  · exact (o.max_le i (z+1) he).trans_lt h
  · change z+1 = o.r at he
    rw [he]
    exact (o.repeat_at i j hi hj).mpr ((o.max_le i _ o.lt).trans_lt h)

theorem fresh (g : Grid p n W T) {i u : ℤ} (hi : i.natAbs ≤ 295)
    (hu : u ∈ o.S) (h : ¬ p (i*T+B) < n) :
    n ≤ p (i*T+u) ∧ Shell W T (i*T+u) := by
  have hh := o.range _ hu
  refine ⟨le_of_not_gt (fun hm => h ((o.status _ hi _ hu).mp hm)),
    i,u,lt_of_not_ge ?_,hi,hh.1,hh.2,rfl⟩
  exact fun hs => h (g.inside _ _ hs (o.range _ o.base).1 (o.range _ o.base).2)

theorem ramp (g : Grid p n W T) {i j u v : ℤ} (hi : i.natAbs ≤ 59)
    (hj : j.natAbs ≤ 59) (hv : v ∈ o.S) (hc : 2*v-u ∈ o.S) (hd : 3*v-2*u ∈ o.S)
    (hold : p (j*T+B) < n) (hlt : p (i*T+u) < p (j*T+v))
    (h₁ : ¬p ((2*j-i)*T+B) < n) (h₂ : ¬p ((3*j-2*i)*T+B) < n) :
    Demand p n ((2*j-i)*T+(2*v-u)) ((3*j-2*i)*T+(3*v-2*u)) ∧
    Shell W T ((2*j-i)*T+(2*v-u)) ∧ Shell W T ((3*j-2*i)*T+(3*v-2*u)) := by
  obtain ⟨hxc,hc'⟩ := o.fresh g (by omega) hc h₁
  obtain ⟨hxd,hd'⟩ := o.fresh g (by omega) hd h₂
  refine ⟨?_,hc',hd'⟩
  unfold Demand
  rw [show 3*((2*j-i)*T+(2*v-u))-2*((3*j-2*i)*T+(3*v-2*u)) = i*T+u by ring,
      show 2*((2*j-i)*T+(2*v-u))-((3*j-2*i)*T+(3*v-2*u)) = j*T+v by ring]
  exact ⟨hlt,(o.status _ (by omega) _ hv).mpr hold,hxc,hxd⟩

theorem join (g : Grid p n W T) (a b : ℤ) (ha : a.natAbs ≤ 59)
    (hb : b.natAbs ≤ 59) (hold : p (b*T+B) < n) (hab : o.time a 1 < o.time b 0)
    (h₁ : ¬p ((2*b-a)*T+B) < n) (h₂ : ¬p ((3*b-2*a)*T+B) < n)
    (hm : o.mark (3*b-2*a)) : Turn p n W T k A B := by
  obtain ⟨i,j,hi,hj,_,hj',hij,hc,hd,he⟩ := hm
  obtain ⟨z,hz,hz'⟩ := o.hit b
  rw [o.slow,hz'] at hab
  obtain ⟨hzx,hsz,hsx⟩ := o.ramp g ha hb (o.fast z hz.le) (o.third z hz) (o.last z hz)
    hold hab h₁ h₂
  have ht : 2*B-o.U (z+1) ∈ o.S := (o.match_at z hz).symm ▸ o.last z hz
  obtain ⟨hxy,_,hsy⟩ := o.ramp g hi hj o.base ht (o.extra z hz)
    hj' (o.lookahead hi hj hij z hz) hc hd
  rw [← he,o.match_at z hz] at hxy
  have hw := expand o.split (o.side z hz.le)
  have hy := (expand o.split (o.side (z+1) hz)).2.1
  exact ⟨_,_,_,hsx,hsy,hsz,hw.2.2.move o.step _,hy.move o.step _,hw.1.move o.step _,hxy,hzx⟩

theorem turn (hp : Function.Injective p) (hc : Closed p n)
    (g : Grid p n W T) (o : Orbit p n W T k A B) : Turn p n W T k A B := by
  by_contra ht
  apply impossible
  refine {
    time := o.time
    old := fun i => p (i*T+B) < n
    mark := o.mark
    inside := fun i hi => g.inside i B hi (o.range _ o.base).1 (o.range _ o.base).2
    outside := fun i hi hj => not_lt_of_ge
      (g.outside i B hi hj (o.range _ o.base).1 (o.range _ o.base).2)
    distinct := o.distinct hp g.large
    start := o.initial g
    prior := ?_
    agree := ?_
    closed := o.closes hc g
    send := ?_
    take := ?_ }
  · intro i u j v hi hj hu hv hij hj'
    exact (o.same i u (by omega) hu).mp (hij.trans ((o.same j v (by omega) hv).mpr hj'))
  · intro i j hi hj _ _ hij
    rw [o.slow,o.slow]
    exact (o.agree _ _ hi hj).mp hij
  · exact fun i j hi hj hn ho h h₁ h₂ => ⟨i,j,hi,hj,hn,ho,h,h₁,h₂,rfl⟩
  · exact fun a b ha hb _ ho h h₁ h₂ hm => ht (o.join g a b ha hb ho h h₁ h₂ hm)

end Orbit
end Erdos195.Pivot
