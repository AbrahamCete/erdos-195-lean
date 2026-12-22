import Erdos195.TorqueBolt

/-!
# An opposite pair, a genuine switch and the two fresh orders

The switches are not obtained by raising the cut or by changing
the peak. The product representation displays equality of the
two-adic valuations without a bound on the power of two in d.
-/

namespace Erdos195.Torque
open RayMerge Sprocket Winch Beacon

def Linked (d : ℕ) (u v : Edge) : Prop :=
  ∃ (k : ℤ) (_ : k ∈ ([1,2,4,8] : List ℤ)) (m n : ℕ),
    u.2 = d*k*(2*(m:ℤ)+1) ∧ v.2 = -(d*k)*(2*(n:ℤ)+1)

structure Cluster (p : Ranking) (T g r : ℕ) (y : ℤ) (d : ℕ) (u v w : Edge) : Prop where
  site : Site (-1-r) g y d
  peak : Peak (line p y d) T
  front : First (line p y d) T
  back : Last (line p y d) T
  pos : Bolt p T g r y d u
  neg : Bolt p T g r y d v
  link : Linked d u v
  seam : Bolt p T g r y d w
  facing : Facing w

variable {p : Ranking} {T g r d N : ℕ} {y : ℤ} {u v w : Edge}

theorem cluster_at (a : Function.Injective p) (f : FourFree p) (s : Site (-1-r) g y d)
    (b : Peak (line p y d) T) : ∃ u v w, Cluster p T g r y d u v w := by
  have P := s.pos
  have j := line_inj a (by omega : (d:ℤ) ≠ 0) y
  have l' := line_free f y d
  obtain ⟨c,e⟩ := b.opposite j l'
  obtain ⟨w,t,l⟩ := aligned a f s b
  obtain ⟨k,i,⟨j,h₁,m,⟨u₁,v₁,w₁,x₁⟩,a₁,b₁,c₁⟩,
      ⟨j',h₂,n,⟨u₂,v₂,w₂,x₂⟩,a₂,b₂,c₂⟩⟩ :=
    switches j l' b
  have q : Swing (line p y d) T j h₁ := ⟨u₁,v₁,w₁,a₁,b₁,c₁⟩
  have q' : Swing (line p y d) T j' h₂ := ⟨u₂,v₂,w₂,a₂,b₂,c₂⟩
  refine ⟨_,_,w,s,b,c,e,q.bolt s b,q'.bolt s b,⟨k,i,m,n,?_,?_⟩,t,l⟩
  · dsimp only
    rw [x₁,mul_assoc]
  dsimp only
  rw [x₂,← mul_assoc,mul_neg]

theorem cluster (a : Function.Injective p) (f : FourFree p) (h : 0 < g)
    (z : Seed p T (-1-r) g) :
    ∃ y d u v w, Cluster p T g r y d u v w := by
  obtain ⟨y,d,s,b⟩ := mesh a h z
  exact ⟨y,d,cluster_at a f s b⟩

theorem Cluster.signs (b : Cluster p T g r y d u v w) : 0 < u.2 ∧ v.2 < 0 := by
  obtain ⟨k,i,m,n,x,z⟩ := b.link
  have l : 0 < k := by simp at i; omega
  have o : 0 < (d:ℤ) * k := mul_pos (by have := b.site.pos; omega) l
  rw [x,z]
  exact ⟨mul_pos o (by omega),mul_neg_of_neg_of_pos (by omega) (by omega)⟩

/-- Move the seam to the start or end of the old triple. These two
adjacent exterior splits give direct pushes in opposite directions. -/
theorem Cluster.opposed (b : Cluster p T g r y d u v w) :
    let l := line p (y-d) 1
    let r := line p (y+d+1) 1
    Through (right l) (left l) T (u.1-(y-d)).toNat (-1-(u.1-(y-d)-u.2)).toNat ∧
    Through (left r) (right r) T (-1-(v.1-(y+d+1))).toNat (v.1-(y+d+1)-v.2).toNat := by
  obtain ⟨s,t⟩ := b.signs
  have := b.site.pos
  have := b.pos.close
  have := b.pos.lower
  have := b.neg.close
  have := b.neg.lower
  exact ⟨(b.pos.beam.translate (y-d)).positive (by omega) (by omega),
    (b.neg.beam.translate (y+d+1)).negative (by omega) (by omega)⟩

theorem Cluster.mixed (b : Cluster p T g r y d u v w) (k : r < g) :
    Through (right p) (left p) T w.1.toNat (-1-(w.1-w.2)).toNat ∨
    Through (left p) (right p) T (-1-w.1).toNat (w.1-w.2).toNat :=
  b.seam.sends b.site k b.facing

end Erdos195.Torque
