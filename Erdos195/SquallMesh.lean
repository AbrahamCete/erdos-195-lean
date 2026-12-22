import Erdos195.SquallTrim

/-! # Vertex-cover bounds on every sublattice and at every zoom -/

namespace Erdos195.Squall
open Erdos195.Span Finset

/-- Neither the mesh nor the zoom has to be dyadic. -/
def Room (X P D B : ℕ) := 2^98*D*B^3*P^2 ≤ X

def Mesh (p : Ranking) (X P D B : ℕ) (a : Tile) :=
  Rise p X a ∧ D ∣ a.2 ∧ Short X P (2*D*B) a.2

structure Fit (X P D B : ℕ) where
  Y : ℕ
  L : ℕ
  R : ℕ
  n : ℕ
  r : ℕ
  s : ℕ
  suite : Suite Y P L R n r s D
  height : Y ≤ X
  lower : 2*X ≤ 3*Y
  thin : B*(X-Y) ≤ X
  budget : 8*(2*B*P)*D*w^s ≤ R
  step : Short X P (2*D*B) (1048576*R)

variable {p : Ranking} {X Y P B D L n R k t G Q m : ℕ} {E : Finset ℕ}

theorem Short.mono (h : Short X P B t) (hx : X ≤ Y) (hb : B ≤ G) (hv : Q ≤ t) :
    Short Y P G Q := by
  unfold Short at *
  apply le_trans (Nat.pow_le_pow_left hv deg) (h.trans _)
  gcongr

theorem Room.fit (h : Room X P D B) (hp : 0 < P) (hd : 0 < D) (hb : 0 < B) :
    Nonempty (Fit X P D B) := by
  let Z := X/P
  have hh : 2^92*D*(8*(2*B*P))*(2*B)^2 ≤ Z := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [show 2^92*D*(8*(2*B*P))*(2*B)^2*P=2^98*D*B^3*P^2 by ring]
    exact h
  obtain ⟨q⟩ := plan hd (by positivity) (by positivity) hh
  obtain ⟨r,hq⟩ := q.width
  have hm : q.m=2^r := by exact_mod_cast hq
  let R := D*q.m
  let n := Z/R
  let L := n*R
  let Y := L*P
  have hr : 0 < R := Nat.mul_pos hd (by rw [hm];positivity)
  have hl : L ≤ Z := Nat.div_mul_le_self ..
  have hz : Z*P ≤ X := Nat.div_mul_le_self ..
  have hy : Y ≤ X := (Nat.mul_le_mul_right P hl).trans hz
  have hroom : 2097152*R*B ≤ Z := by
    rw [show 2097152*R*B=1048576*(D*q.m)*(2*B) by unfold R;ring]
    exact q.room
  have room : 2097152*R ≤ L := by
    apply Nat.mul_le_mul_right R
    exact (Nat.le_div_iff_mul_le hr).mpr ((Nat.le_mul_of_pos_right _ hb).trans hroom)
  have lp : 0 < L := by omega
  have hn : n ≤ u^q.k := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [mul_comm _ n]
    change L ≤ D*q.m*u^q.k
    have := q.gap
    omega
  have lo : X < Y+R*P := by
    have hz' : X/P < (Z/R+1)*R := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul] at hz'
    rw [show Y+R*P=(Z/R*R+R)*P by unfold Y L n;ring]
    exact (Nat.div_lt_iff_lt_mul hp).mp hz'
  have hu : 2097152*(R*P)*B ≤ X := by
    rw [show 2097152*(R*P)*B=2097152*R*B*P by ring]
    exact (Nat.mul_le_mul_right _ hroom).trans hz
  have hx : 2*X ≤ 3*Y := by
    have := (Nat.le_mul_of_pos_right _ hb).trans hu
    omega
  have thin : B*(X-Y) ≤ X := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right B (by omega)).trans hu
  refine ⟨⟨Y,L,R,n,r,q.k,⟨rfl,hp,lp,hd,by unfold R;rw [hm],rfl,room,hn⟩,hy,hx,thin,?_,?_⟩⟩
  · rw [mul_comm _ D,mul_assoc]
    exact Nat.mul_le_mul_left _ q.price
  · have step := q.step
    unfold Fast at step
    rw [show D*(8*(2*B*P))=1*(8*(2*D*B*P)) by ring] at step
    exact (Fast.short step rfl).mono hz le_rfl le_rfl


/-- For the rounded interval we only use protection at distance X/2. -/
def Far (p : Ranking) (X : ℕ) := Protected p (↑(X/2:ℕ))

theorem Far.at (h : Far p X) (hy : 2*X ≤ 3*Y) : Protected p Y :=
  fun a b ha hb hc hd => h a b (by omega) (by omega) (by omega) (by omega)

theorem Fit.small (q : Fit (2^k) P D B) : q.r ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  have hh : 2^q.r ≤ q.R := by
    rw [q.suite.width];exact Nat.le_mul_of_pos_left _ q.suite.mesh
  have := q.suite.room'
  have := q.height
  omega

theorem Pulse.mesh (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (hb : 0 < B) (hz : 0 < P) (hd : 0 < D)
    (hf : Room (2^k) P D B) (e : k*E.card ≤ P*D) :
    ∃ a : Tile, Mesh p (2^k) P D B a ∧ Disjoint (sites a) E := by
  obtain ⟨q⟩ := hf.fit hz hd hb
  by_contra help
  have bad : Cover p q.Y (1048576*q.R) D E := by
    intro x t hx hu pos hi dv h₃
    by_contra he
    have low := q.lower
    have hig := q.height
    have ha : Rise p (2^k) (x,t) := ⟨by change 2^k ≤ x;omega,
      by change x+2*t ≤ 10*2^k;omega,pos,h₃⟩
    exact help ⟨(x,t),⟨ha,dv,q.step.mono le_rfl le_rfl hi⟩,clear_iff.mpr he⟩
  have ht := h.trim (q.suite.length.trans_le q.suite.small) q.height hb q.thin
  have hi := q.suite.force hp (h4.at q.lower) ht (by positivity) q.budget bad
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ q.small).trans e)) hi

theorem Pulse.mesh_pack (h : Pulse p (2^k) B) (hp : Function.Injective p)
    (h4 : Far p (2^k)) (hb : 0 < B) (hz : 0 < P) (hd : 0 < D)
    (hf : Room (2^k) P D B) (e : k*(E.card+3*m) ≤ P*D) :
    ∃ S : Finset Tile, S.card=m+1 ∧ Pack S E (Mesh p (2^k) P D B) :=
  pack (fun _ => h.mesh hp h4 hb hz hd hf) e

end Erdos195.Squall
