import Erdos195.MastStamp

/-! # Assign either sign to any one of the four outer comparisons -/

namespace Erdos195.Mast
open Erdos195.Keel

open Erdos195.RayMerge

variable {A B : Ray} {K N d z a h q : ℕ} {u : Bool}

private theorem back (f : Frame K N a h) (hz : z < d) (p : 0 < q) :
    d-1-z+slot q true a h*d = other a h d z+(q-1)*(h*d) := by
  have b := (f.bounds hz).2.2.1
  have ah := f.2.1
  rw [add_mul,one_mul] at ah
  have c := Nat.le_mul_of_pos_left h p
  have v : (q*h-a-1)*d+(a*d+d)=q*h*d := by
    rw [show a*d+d=(a+1)*d by ring,←add_mul,show q*h-a-1+(a+1)=q*h by omega]
  have e : q*h*d=h*d+(q-1)*(h*d) := by
    rw [mul_assoc,←one_add_mul,show 1+(q-1)=q by omega]
  unfold first at b
  simp only [slot,↓reduceIte]
  omega

private theorem code {s : Bool} {x y : ℕ} (h : Sign s x y) : decide (x<y)=s := by
  cases s <;> simp only [Sign,Bool.false_eq_true,↓reduceIte] at h <;> simp <;> omega

private theorem flipped {s : Bool} {x y : ℕ} (h : Sign (!s) x y) : decide (y<x)=s := by
  apply code
  cases s <;> exact h

theorem Sights.aim (f : Sights K N q u) (p : 0 < q) (e : q ≤ 2)
    (ha : Function.Injective A) (ca : RayMerge.Clean A)
    (hb : Function.Injective B) (cb : RayMerge.Clean B) (s : Bool) (hz : z < d) :
    ∃ a h : ℕ, Frame K N a h ∧
      outer q u (word A B (first a d z) (other a h d z)) = s := by
  cases u
  · obtain ⟨a,h,g,b⟩ := f.ray ha ca s z (show 0<d by omega)
    refine ⟨a,h,g,?_⟩
    have r := (g.bounds hz).2.2.1
    rw [show z+(slot q false a h+h)*d=first a d z+(q+1)*(h*d) by
      simp only [slot,Bool.false_eq_true,↓reduceIte,first];ring,
      show z+slot q false a h*d=first a d z+q*(h*d) by
        simp only [slot,Bool.false_eq_true,↓reduceIte,first];ring] at b
    have v := code b
    rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;>
      simpa only [outer,word,right,tip,r,Bool.false_eq_true,↓reduceIte,one_mul,
        one_add_one_eq_two,show 2+1=3 by decide,show (2:ℕ)≠1 by decide] using v
  obtain ⟨a,h,g,b⟩ := f.ray hb cb (!s) (d-1-z) (show 0<d by omega)
  refine ⟨a,h,g,?_⟩
  have r := (g.bounds hz).2.2.1
  rw [add_mul,←add_assoc,back g hz p] at b
  have v := flipped b
  rcases (show q=1 ∨ q=2 by omega) with rfl|rfl <;>
    simpa only [outer,word,left,far,r,↓reduceIte,show (2:ℕ)≠1 by decide,
      Nat.sub_self,show (2:ℕ)-1=1 by decide,zero_mul,add_zero,one_mul,two_mul,add_assoc] using v

end Erdos195.Mast
