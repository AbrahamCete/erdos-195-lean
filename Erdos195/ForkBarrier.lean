import Erdos195.Pivots
import Erdos195.PacketSharp

/-!
# General packets are not cofinal

This uses only the unordered disjunction `fork`. It does not impose
a binary internal order or a downward-closure condition.
-/

namespace Erdos195.Packets.Fan

variable {e : Preference} {S : Set ℤ} {T x y a b r : ℤ}

def Child (e : Preference) (S : Set ℤ) := {x : ℤ | 2*x + F e ∈ S}

theorem finite_child (hf : S.Finite) (e : Preference) : (Child e S).Finite :=
  Set.Finite.preimage (f := fun x => 2*x + F e) (fun x _ y _ he => by
    change 2*x+F e = 2*y+F e at he
    omega) hf

theorem Law.child (h : Law e S) : Law (sub e (F e)) (Child e S) := by
  intro a ha b hb hl he
  have hf := F_bound e
  have hu := h (2*a+F e) ha (2*b+F e) hb (by omega)
    ((child_lt e hf.1 hf.2 a b).mpr he)
  rw [show 2*(2*b+F e)-(2*a+F e) = 2*(2*b-a)+F e by ring,
      show 3*(2*b+F e)-2*(2*a+F e) = 2*(3*b-2*a)+F e by ring] at hu
  exact hu

theorem lift_pair (hf : S.Finite) (hl : Low S T) (h : Law e S)
    {q B C : ℤ} (hq : Pivot e q)
    (hB : Peak S q B) (hC : Peak S (q+8) C)
    (hBT : 2*T < B) (hCT : 2*T < C) :
    Low (Child e S) (max B C) := by
  intro r
  have hf' := F_bound e
  obtain ⟨a,ha,ha₀,haT,har⟩ := hl (2*B-(2*r+F e))
  have hap : a%2 = F e := by omega
  have hb := hB.mod
  have hc := hC.mod
  have hb' : Pivot e B := hq.lift (by omega)
  have hc' : Pivot e C := hq.lift (by omega)
  have h₁ := reflect hf hl h hB.mem hBT hB.top ha haT
    (at_zero hap hb'.1).1 (hb'.after hap)
  have h₂ := reflect hf hl h hC.mem hCT hC.top ha haT
    (at_zero hap hc'.1).1 (hc'.after hap)
  let u := B - (a+F e)/2
  let v := C - (a+F e)/2
  have hu : 2*u+F e = 2*B-a := by unfold u; omega
  have hv : 2*v+F e = 2*C-a := by unfold v; omega
  have hc₁ : u%8 = r%8 := by omega
  have hc₂ : (v-u)%16 = 8 := by unfold u v; omega
  rcases show u%16 = r%16 ∨ v%16 = r%16 by omega with hr | hr
  · exact ⟨u,show 2*u+F e ∈ S by rwa [hu],by omega,by omega,hr⟩
  · exact ⟨v,show 2*v+F e ∈ S by rwa [hv],by omega,by omega,hr⟩

/-- Two intermediate residues more than double the required margin
for moving from the root to its fast child. -/
theorem amplify (hf : S.Finite) (hl : Low S T) (h : Law e S)
    {u v B : ℤ} (hu : u%2 ≠ F e) (huv : Earlier e u v)
    (hvB : Earlier e v B) (hB : B ∈ S) (hBT : 2*T < B) :
    ∃ z ∈ Child e S, Late (sub e (F e)) z ∧ 2*B < z := by
  obtain ⟨_,_,hlo,hup,_⟩ := hl 0
  obtain ⟨x,hx,hxv,hxB⟩ := outrun hf hl h hB hBT hvB
  obtain ⟨y,hy,hyu,hyx⟩ := outrun hf hl h hx (by omega) (huv.right hxv)
  obtain ⟨w,hw⟩ := late_exists (sub e (F e))
  have hF := F_bound e
  obtain ⟨z,hz,hzw,hzy⟩ := outrun hf hl h hy (by omega)
    (at_zero (x := 2*w+F e) (by omega) (by omega))
  refine ⟨z/2,show 2*(z/2)+F e ∈ S by rwa [show 2*(z/2)+F e = z by omega],?_,by omega⟩
  obtain ⟨hw₁,hw₂⟩ := hw
  unfold Late
  rw [show z/2%2 = w%2 by omega]
  exact ⟨hw₁,by omega⟩

def Trigger (e : Preference) (S : Set ℤ) (T : ℤ) : Prop :=
  Low S T ∧ ∃ x ∈ S, Late e x ∧ 2*T < x

theorem descend (hf : S.Finite) (h : Law e S) (ht : Trigger e S T) :
    ∃ U, Trigger (sub e (F e)) (Child e S) U := by
  obtain ⟨hl,x,hx,hx',hxT⟩ := ht
  obtain ⟨q,u,v,hq,huv,hv,hv',hu⟩ := bridge e
  obtain ⟨B,hB,hB'⟩ := peak hf hl h hx hxT (hq.early hx')
  obtain ⟨C,hC,hC'⟩ := peak hf hl h hx hxT
    ((hq.lift (y := q+8) (by omega)).early hx')
  obtain ⟨_,_,hlo,hup,_⟩ := hl 0
  refine ⟨max B C,lift_pair hf hl h hq hB hC (by omega) (by omega),?_⟩
  rcases le_total C B with hle | hle
  · rw [max_eq_left hle]
    exact amplify hf hl h hu huv (hv.right hB.mod) hB.mem (by omega)
  · rw [max_eq_right hle]
    exact amplify hf hl h hu huv (hv'.right hC.mod) hC.mem (by omega)

theorem escape (hf : S.Finite) (h : Law e S) (ht : Trigger e S T) (n : ℕ) :
    ∃ x ∈ S, (n:ℤ) < x := by
  induction n generalizing S e T with
  | zero =>
    obtain ⟨hl,x,hx,_,hxT⟩ := ht
    obtain ⟨_,_,hlo,hup,_⟩ := hl 0
    exact ⟨_,hx,by omega⟩
  | succ n ih =>
    obtain ⟨U,hU⟩ := descend hf h ht
    obtain ⟨x,hx,hx'⟩ := ih (finite_child hf e) h.child hU
    have := F_bound e
    exact ⟨2*x+F e,hx,by omega⟩

/-- No finite fan covers the first 35 nonnegative integers. -/
theorem no_cover (hf : S.Finite) (h : Law e S) (hc : ∀ x : ℤ, 0 ≤ x → x < 35 → x ∈ S) :
    False := by
  have hl : Low S 15 :=
    fun r => ⟨r%16,hc _ (by omega) (by omega),by omega,by omega,by omega⟩
  obtain ⟨z,hz₁,hz₂⟩ := late_exists e
  let x := 31+(z-31)%4
  have hx : x ∈ S := hc x (by unfold x; omega) (by unfold x; omega)
  have he : x%2 = z%2 := by unfold x; omega
  have ht : Trigger e S 15 :=
    ⟨hl,x,hx,by unfold Late; rw [he]; exact ⟨hz₁,by unfold x; omega⟩,by unfold x; omega⟩
  obtain ⟨B,_,_,_,hm⟩ := top (W := fun _ => True) hf hx trivial
  obtain ⟨y,hy,hB⟩ := escape hf h ht B.natAbs
  have := hm _ hy trivial
  omega

end Erdos195.Packets.Fan

namespace Erdos195

theorem packet_bound {p : Packets.Data} {n : ℕ} (h : Packets.Packet p)
    (hc : Packets.Covers p n) : n ≤ 34 := by
  by_contra hn
  exact Packets.Fan.no_cover p.finite (fun _ ha _ hb => Packets.fork h ha hb)
    (fun x hx hy => hc x hx (by omega))

theorem not_cofinal : ¬ Packets.Cofinal := by
  intro h
  obtain ⟨p,hc,hp⟩ := h 35
  have := packet_bound hp hc
  omega

end Erdos195
