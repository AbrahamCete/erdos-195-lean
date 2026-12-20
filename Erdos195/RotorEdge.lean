import Erdos195.RotorPin

/-!
# Charging from the last of two opposite odd visits

The two extreme witnesses in class 2 mod 4 need not be comparable
in size.  Orient the coordinates by their signed imbalance against
the odd visit.  This buys the full factor two even after reserving
an arbitrary additive margin.
-/

namespace Erdos195.Rotor

def Rim (p : Ranking) (R b P : ℤ) : Prop :=
  P%4 = 2 ∧ 3*R ≤ 2*P ∧ p P < p b ∧ ∀ x : ℤ, P < x → x%4 = 2 → p b < p x

structure Base (p : Ranking) (k W : ℕ) (n J : ℤ) : Prop where
  inj : Function.Injective p
  free : FourFree p
  pool : Pool k W
  pos : 0 < k
  avoid : ¬ Run p k W n J
  prev : History p n J
  floor : 0 < n
  fund : 10000*((W:ℤ)+1) ≤ J

namespace Base

variable {p : Ranking} {k W : ℕ} {n J : ℤ} (f : Base p k W n J)

include f in
theorem neg : Base (fun x => p (-x)) k W n J := by
  refine ⟨?_,?_,f.pool,f.pos,fun h => f.avoid h.neg,?_,f.floor,f.fund⟩
  · intro x y he
    exact neg_injective (f.inj he)
  · simpa only [zero_add,neg_one_mul] using affine_fourFree f.free 0 (-1)
  intro a z ha hb hz
  exact f.prev _ _ (by omega) (by omega) (by omega)

variable {R b P N : ℤ}

include f in
theorem arm (hr : 100000*(n+J+1) ≤ R) (ho : R%2 = 1) :
    ∃ x : ℤ, 3*R ≤ 2*x ∧ x%4 = 2 ∧ p x < p R := by
  have hn := f.floor
  have hj := f.fund
  let X := fun i : ℤ => 4*((R-4*J)/8)+4*i
  have ok (i : ℤ) (hi : 0 ≤ i) (hi' : i < W) : Window n J (X i) R := by
    unfold X Window
    refine ⟨by omega,by omega,Or.inl (by omega),by omega,Or.inr ⟨ho,Or.inl ?_⟩⟩
    omega
  have lit := trial f.inj f.avoid X (fun _ => R) 4 0 (by unfold Tilt; decide)
    (by intro i; unfold X; constructor <;> ring) ok
  obtain ⟨i,hi,hi',he⟩ := f.pool.one lit
  have hist : p (2*X i-R) < p (X i) := by
    apply f.prev
    all_goals unfold X; omega
  exact ⟨2*R-X i,by unfold X; omega,by unfold X; omega,
    jump f.inj f.free hist he (by omega) (by omega)⟩

include f in
theorem rim (hr : 100000*(n+J+1) ≤ R) (ho : R%2 = 1) (hb : b%2 = 1) (hl : p R ≤ p b) :
    ∃ P : ℤ, Rim p R b P := by
  obtain ⟨x,hx,he,hp⟩ := f.arm hr ho
  have hn := f.floor
  have hj := f.fund
  obtain ⟨P,⟨hp',hp₀,hp₁⟩,max⟩ := max_abs f.inj (p b) (fun y => 0 < y ∧ y%4 = 2)
    ⟨x,hp.trans_le hl,by omega,he⟩
  have := max x (hp.trans_le hl) ⟨by omega,he⟩
  refine ⟨P,hp₁,by omega,hp',fun y hy hy' => ?_⟩
  rcases lt_trichotomy (p b) (p y) with l | e | l
  · exact l
  · have eq := f.inj e
    omega
  have := max y l ⟨by omega,hy'⟩
  omega

include f in
theorem block (hr : 100000*(n+J+1) ≤ R) (hb : -R ≤ b ∧ b ≤ R) (ho : b%2 = 1)
    (hp : Rim p R b P) (hN : Rim (fun x => p (-x)) R (-b) N)
    (side : 4*P ≤ 4*N+7*b) : False := by
  obtain ⟨_,hP,_,fresh⟩ := hp
  obtain ⟨hn₀,hN',first,_⟩ := hN
  simp only [neg_neg] at first
  have hj := f.fund
  have hn := f.floor
  let c := 4*((b-4*J+7)/8)
  let o := 2*b-c
  let m := (2*N+c-J-4*W)/1440
  have hc : -4*J ≤ 2*c-b ∧ 2*c-b ≤ -4*J+7 := by unfold c; omega
  have hm : 2*N+c-J-4*W-1440 < 1440*m ∧ 1440*m ≤ 2*N+c-J-4*W := by
    unfold m
    omega
  have anchor : o+c = 2*b := by unfold o; omega
  have s : Scene p k W n J :=
    ⟨f.inj,f.free,f.pool,f.pos,f.avoid,f.prev,hn,hj,b,N,c,o,m,ho,hn₀,by omega,first,
     fun x hx hx' => fresh _ (by omega) hx',by unfold c; omega,anchor,hc,by omega,
     by omega,by omega,by omega,by omega⟩
  exact s.blocked

include f in
theorem impossible : False := by
  let R := 100000*(n+J+1)+1
  let b := if p R ≤ p (-R) then -R else R
  have hn := f.floor
  have hj := f.fund
  have hr : 100000*(n+J+1) ≤ R := by unfold R; omega
  have ho : R%2 = 1 := by unfold R; omega
  have hb : (b = R ∨ b = -R) ∧ p R ≤ p b ∧ p (-R) ≤ p b := by
    unfold b
    split <;> omega
  have odd : b%2 = 1 := by omega
  obtain ⟨P,hp⟩ := f.rim hr ho odd hb.2.1
  obtain ⟨N,hN⟩ := f.neg.rim (b := -b) hr ho (by omega) (by simpa using hb.2.2)
  by_cases side : 4*P ≤ 4*N+7*b
  · exact f.block hr (by omega) odd hp hN side
  exact f.neg.block (b := -b) (N := P) hr (by omega) (by omega) hN (by simpa using hp) (by omega)

end Base
end Erdos195.Rotor
