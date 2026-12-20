import Erdos195.LedgeMerge

/-!
# An acyclic construction of the four finite corners

The smaller negative width is supplied at bounded cost, regardless
of the positive demand from the opposite child. The latter is allowed
to be an arbitrary valid mask, including a reflected one.
-/

namespace Erdos195.Switch.Ledge

variable {a b n m f t X : ℤ}

private theorem piece (hU : Uniform t X) (m : ℤ) (hm : 0 ≤ m) :
    ∃ (p : Ranking) (K : ℕ), Box p 1 K ∧ Solid p 1 ∧ Zone p 1 t m ∧
      ∀ x, p x < 1 → -X ≤ x := by
  obtain ⟨T,ht,hX⟩ := hU m hm
  obtain ⟨e,N,hd⟩ := T.draw
  obtain ⟨_,hr⟩ := certified hd.layouts
  let p : Ranking := fun x => if e.symm x < N then 0 else 1
  have he (x : ℤ) : e.symm x < N ↔ p x < 1 := by unfold p; split <;> omega
  have hs (x : ℤ) : p x < 1 ↔ x ∈ T.S := (he x).symm.trans (hd.seen x)
  obtain ⟨K,hK⟩ := Ray.finite_bound T.finite
  exact ⟨p,K,fun x hx => hK x ((hs x).mp hx),(tight_solid hr).transfer he,
    fun x hl hu => (hs x).mpr (ht x hl hu),fun x hx => hX _ ((hs x).mp hx)⟩

namespace Mask

theorem mirror (h : Mask a b) : Mask b a := by
  obtain ⟨p,K,hp,hs,hz⟩ := h
  exact ⟨_,K+1,hp.mirror,hs.mirror,hz.mirror⟩

theorem trim (h : Mask a b) (ha : n ≤ a) (hb : m ≤ b) : Mask n m := by
  obtain ⟨p,K,hp,hs,hz⟩ := h
  exact ⟨p,K,hp,hs,hz.trim ha hb⟩

theorem strip (hn : n ≤ 9) (hm : 0 ≤ m) : Mask n m := by
  obtain ⟨p,K,hp,hs,hz,_⟩ := piece Uniform.nine m hm
  exact ⟨p,K,hp,hs,hz.trim hn le_rfl⟩

theorem join (hf : f = 0 ∨ f = 1)
    (ht : 0 ≤ t) (ha : 0 ≤ a) (hm : 0 ≤ m) (ht' : (n+f)/2 ≤ t)
    (ha' : (n+1-f)/2 ≤ a) (hX : 2*X-2*f ≤ a)
    (hU : Uniform t X) (h : Mask a ((m+f)/2)) : Mask n m := by
  obtain ⟨q,K,hK,hq,w⟩ := h
  obtain ⟨p,M,hM,hp,z,hn⟩ := piece hU (2*(K:ℤ)+2) (by omega)
  exact ⟨_,_,braid.bound hM hK,braid.join hf hp hq hn hK z w ht (by omega) hX,
    braid.cover hf z w hK ht' ha' le_rfl ha⟩

theorem centre : Mask 19 19 := by
  have h : Mask 62 9 := (strip le_rfl (by decide : (0:ℤ) ≤ 62)).mirror
  apply join (f := 0) _ _ _ _ _ _ _ Uniform.nine h <;> decide

private theorem next : Mask 13 39 := by
  have h : Mask 16 19 := centre.trim (by decide) le_rfl
  apply join (f := 0) _ _ _ _ _ _ _ Uniform.six h <;> decide

theorem third : Mask 17 27 := by
  have h : Mask 32 13 := next.mirror.trim (by decide) le_rfl
  apply join (f := 0) _ _ _ _ _ _ _ Uniform.eight h <;> decide

theorem second : Mask 13 55 := by
  have h : Mask 16 27 := third.trim (by decide) le_rfl
  apply join (f := 0) _ _ _ _ _ _ _ Uniform.six h <;> decide

theorem first : Mask 10 110 := by
  have h : Mask 12 55 := second.trim (by decide) le_rfl
  apply join (f := 1) _ _ _ _ _ _ _ Uniform.five h <;> decide

theorem fourth : Mask 19 21 := by
  have h : Mask 62 10 := first.mirror.trim (by decide) le_rfl
  apply join (f := 0) _ _ _ _ _ _ _ Uniform.nine h <;> decide

theorem build (h : Wing n m) (hm : 0 ≤ m) : Mask n m := by
  rcases h with h | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact strip h hm
  · exact first.trim a b
  · exact second.trim a b
  · exact third.trim a b
  · exact fourth.trim a b

end Mask

theorem lower (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Region a b) : Mask a b := by
  rcases h with h | h
  · exact Mask.build h hb
  · exact (Mask.build h ha).mirror

end Erdos195.Switch.Ledge
