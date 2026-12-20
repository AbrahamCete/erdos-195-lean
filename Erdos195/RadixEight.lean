import Erdos195.RadixAudit

/-! # A radix-8 seed of radius 64 for odd parts through 7 -/

namespace Erdos195.Radix.Eight

def seed : Packet where
  R := 8
  L := 8
  ranks := 261331958536092204041722688717625791661665436958963936711610909912002324341931990671623081026579942010368993368618716087921220810506391685943355889730392935640731220731724069275111585304105043933432581972079293305591296344535749852443177593656533514984438122028081063836
  points := 228754703034494473056368983822369872497387526800295297874992888701755659909656829941819510557157925932044237041954123483141326864981140529425940500218208429884220173224018588748516366737723403784260555299821704362007092834048635178424525494860546586003212886013910278080
  lanes := 5535502

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem ok : seed.data.Valid :=
  seed.valid (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem origin : ok.enum 0 = 0 := by
  apply ok.enum.symm.injective
  rw [Equiv.symm_apply_apply]
  change 0 = ok.rank 0
  rw [ok.base_eq (by decide +kernel)]
  decide +kernel

theorem orbit1 : Orbit ok.enum.symm 1 :=
  ok.orbit (m := 7) (e := 3) (by decide +kernel)

theorem orbit3 : Orbit ok.enum.symm 3 :=
  ok.orbit (m := 7) (e := 3) (by decide +kernel)

theorem orbit5 : Orbit ok.enum.symm 5 :=
  ok.orbit (m := 7) (e := 3) (by decide +kernel)

theorem orbit7 : Orbit ok.enum.symm 7 :=
  ok.orbit (m := 7) (e := 3) (by decide +kernel)

end Erdos195.Radix.Eight
