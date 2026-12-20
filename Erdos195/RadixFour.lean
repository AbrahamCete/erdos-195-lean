import Erdos195.RadixAudit

/-! # A radix-4 seed of radius 64 for odd parts through 5 -/

namespace Erdos195.Radix.Four

def seed : Packet where
  R := 16
  L := 4
  ranks := 225083178274153424562910224451835499149623308917944111532799793316149461303197923196037033920312064678116259204031422657210360757473731807622546132681342587529161602420103885988766235962496195985694291499094067962254047501907927422544194004990902736389066905531781436624
  points := 331528185316750605860789329290421088825358100690367267660416707115123117805796738480627827313129925842158721680391238631309886192217009468545924406525245734181374246870639060224167010507873272185113061877460068616454797267046152100593139597901649362831372600937234243520
  lanes := 216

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
  ok.orbit (m := 7) (e := 2) (by decide +kernel)

theorem orbit3 : Orbit ok.enum.symm 3 :=
  ok.orbit (m := 7) (e := 2) (by decide +kernel)

theorem orbit5 : Orbit ok.enum.symm 5 :=
  ok.orbit (m := 7) (e := 2) (by decide +kernel)

end Erdos195.Radix.Four
