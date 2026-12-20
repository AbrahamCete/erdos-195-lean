import Erdos195.SwitchTile
import Erdos195.Enumerate

/-!
# Realizing the tile as a prefix of a genuine permutation

Only the prefix will be certified. Nothing is asserted about the order
of the unused points other than that they occur later.
-/

namespace Erdos195.Switch

open scoped Classical

/-- Nodes of the negative-first assembly. The root law need hold only
when there are old points of both signs. -/
structure Layout (p : Ranking) (N : ℕ) (f : ℤ) : Prop where
  bit : f = 0 ∨ f = 1
  first : Apart p N
  pos : Sorted p N f
  neg : ∀ x y, x%2 = f → y%2 ≠ f → x < 0 → y < 0 → p x < N → p y < N → p y < p x
  law : Mixed p N → Root {x | p x < N} f

namespace Tile

private def flip (e : Preference) : Preference := fun k r => 1-e k r

private noncomputable def stamp (T : Tile) (x : ℤ) : ℕ :=
  if x ∈ T.S then (if x < 0 then 0 else 1) else x.natAbs + 2

private noncomputable def key (T : Tile) (x : ℤ) : Lex (ℕ × Lex (ℕ → Bool)) :=
  toLex (T.stamp x,code (if x ∈ T.S ∧ x < 0 then flip T.e else T.e) x)

private theorem injective (T : Tile) : Function.Injective T.key := by
  intro x y he
  have hh := Prod.mk.inj (congrArg ofLex he)
  change T.stamp x = T.stamp y ∧
    code (if x ∈ T.S ∧ x < 0 then flip T.e else T.e) x =
    code (if y ∈ T.S ∧ y < 0 then flip T.e else T.e) y at hh
  have heq : (x ∈ T.S ∧ x < 0) ↔ (y ∈ T.S ∧ y < 0) := by
    have := hh.1
    unfold stamp at this
    split_ifs at this <;> simp_all only [and_self, and_false, false_and]
  have hc := hh.2
  simp only [heq] at hc
  exact code_injective _ hc

private theorem proper (T : Tile) (x : ℤ) : {y | T.key y < T.key x}.Finite := by
  let m : ℤ := T.stamp x
  apply (T.finite.union (Set.finite_Icc (-m) m)).subset
  intro y hy
  by_cases hm : y ∈ T.S
  · exact .inl hm
  right
  have h : T.stamp y ≤ T.stamp x := by
    rcases Prod.Lex.lt_iff.mp hy with h | h
    · exact h.le
    · exact h.1.le
  rw [stamp,ite_eq_right hm] at h
  change -m ≤ y ∧ y ≤ m
  unfold m
  omega

private theorem ordering (T : Tile) :
    ∃ e : ℕ ≃ ℤ, ∀ {x y : ℤ}, e.symm x < e.symm y ↔ T.key x < T.key y := by
  obtain ⟨e,he⟩ := enumerate_key T.key T.injective T.proper
  refine ⟨e, ?_⟩
  have ht {x y} (h : e.symm x < e.symm y) : T.key x < T.key y := by simpa using he h
  intro x y
  refine ⟨ht, fun h => ?_⟩
  rcases lt_trichotomy (e.symm x) (e.symm y) with l | l | l
  · exact l
  · exact (h.ne (congrArg T.key (e.symm.injective l))).elim
  · exact (lt_asymm h (ht l)).elim

/-- The order on the tile, including the two raw priorities. -/
structure Draw (T : Tile) (p : Ranking) (N : ℕ) : Prop where
  seen : ∀ x, p x < N ↔ x ∈ T.S
  first : Apart p N
  pos : ∀ x y, 0 ≤ x → 0 ≤ y → x ∈ T.S → y ∈ T.S →
    code T.e x < code T.e y → p x < p y
  neg : ∀ x y, x < 0 → y < 0 → x ∈ T.S → y ∈ T.S →
    code (flip T.e) x < code (flip T.e) y → p x < p y

theorem draw (T : Tile) : ∃ (e : ℕ ≃ ℤ) (N : ℕ), T.Draw e.symm N := by
  obtain ⟨e,he⟩ := T.ordering
  obtain ⟨Y,hY⟩ := T.upper
  have hmiss : ∃ j, e j ∉ T.S :=
    ⟨e.symm Y, by simpa using (show Y ∉ T.S from fun h => (hY Y h).false)⟩
  let N := Nat.find hmiss
  have hit (x : ℤ) : e.symm x < N ↔ x ∈ T.S := by
    constructor
    · intro hx
      by_contra hn
      have hh : e (e.symm x) ∉ T.S := by simpa
      exact hx.not_ge (Nat.find_min' hmiss hh)
    · intro hx
      have ha : e N ∉ T.S := Nat.find_spec hmiss
      suffices h : e.symm x < e.symm (e N) by simpa using h
      apply he.mpr
      exact Prod.Lex.lt_iff.mpr (.inl (by
        change T.stamp x < T.stamp (e N)
        rw [stamp,ite_eq_left hx,stamp,ite_eq_right ha]
        split <;> omega))
  refine ⟨e,N,hit,?_,?_,?_⟩
  · intro x y hx hy hx' hy'
    apply he.mpr
    exact Prod.Lex.lt_iff.mpr (.inl (by
      change T.stamp x < T.stamp y
      simp [stamp,(hit x).mp hx',(hit y).mp hy',hx,not_lt.mpr hy]))
  · intro x y hx hy hx' hy' hh
    apply he.mpr
    apply Prod.Lex.lt_iff.mpr
    right
    simpa [key,stamp,hx',hy',not_lt.mpr hx,not_lt.mpr hy] using hh
  · intro x y hx hy hx' hy' hh
    apply he.mpr
    apply Prod.Lex.lt_iff.mpr
    right
    simpa [key,stamp,hx',hy',hx,hy] using hh

theorem Draw.layouts {T : Tile} {p : Ranking} {N : ℕ} (h : T.Draw p N) :
    Nodes (fun q => ∃ f, Layout q N f) p := by
  intro k r hr hu
  let f := T.e k r % 2
  have hf : f = 0 ∨ f = 1 := Int.emod_two_eq_zero_or_one _
  have hn {i : ℤ} (hi : i < 0) : 2^k*i+r < 0 := by
    have H := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega)
      (by positivity : 0 ≤ (2:ℤ)^k)
    rw [mul_neg_one] at H
    omega
  have hp {i : ℤ} (hi : 0 ≤ i) : 0 ≤ 2^k*i+r :=
    add_nonneg (mul_nonneg (by positivity) hi) hr
  refine ⟨f,hf,?_,?_,?_,?_⟩
  · intro x y hx hy
    exact h.first _ _ (hn hx) (hp hy)
  · intro x y hx hy hx' hy' ha hb
    apply h.pos _ _ (hp hx') (hp hy') ((h.seen _).mp ha) ((h.seen _).mp hb)
    rw [code_split T.e k r (by omega : x%2 ≠ y%2),bit_canonical _ k hr hu]
    exact hx
  · intro x y hx hy hx' hy' ha hb
    apply h.neg _ _ (hn hy') (hn hx') ((h.seen _).mp hb) ((h.seen _).mp ha)
    rw [code_split (flip T.e) k r (by omega : y%2 ≠ x%2),bit_canonical _ k hr hu]
    unfold flip
    unfold f at hx
    omega
  · have eq : {x | zoom p k r x < N} = fibre T.S k r := by
      ext x
      exact h.seen _
    intro hm
    rw [eq]
    obtain ⟨⟨x,hx,hx'⟩,y,hy,hy'⟩ := hm
    exact T.ready k r hr hu ⟨⟨x,(h.seen _).mp hx',hx⟩,y,(h.seen _).mp hy',hy⟩

end Tile

end Erdos195.Switch
