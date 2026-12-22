import Erdos195.AlbumSignal
import Erdos195.ArmSharp
import Erdos195.BeaconMixed
import Erdos195.CornerLand
import Erdos195.CornerMass
import Erdos195.CornerSharp
import Erdos195.CrossingVariation
import Erdos195.DirectionSharp
import Erdos195.DrumPattern
import Erdos195.DrumSharp
import Erdos195.EndpointRay
import Erdos195.EndpointSharp
import Erdos195.FibreSpectrum
import Erdos195.FixedInward
import Erdos195.FixedOutwardNat
import Erdos195.FloodNat
import Erdos195.FoldAnchor
import Erdos195.FoldExample
import Erdos195.HalfLine
import Erdos195.HarbourLaw
import Erdos195.HingeDensity
import Erdos195.HingeSharp
import Erdos195.LedgeSharp
import Erdos195.LocalTail
import Erdos195.MirrorBanach
import Erdos195.MirrorCube
import Erdos195.MirrorMass
import Erdos195.MirrorProportions
import Erdos195.Monochrome
import Erdos195.Multiplier
import Erdos195.NearGrid
import Erdos195.OctaveFan
import Erdos195.PaletteCap
import Erdos195.ParallelSteps
import Erdos195.PivotCommon
import Erdos195.PivotLattice
import Erdos195.PivotSharp
import Erdos195.PrismLimit
import Erdos195.RadixSpectrum
import Erdos195.Rails
import Erdos195.Reduction
import Erdos195.RotorPalette
import Erdos195.RotorTernary
import Erdos195.ShortNat
import Erdos195.ShortcutPath
import Erdos195.SieveLevels
import Erdos195.SieveSpectrum
import Erdos195.Signed
import Erdos195.StackDelete
import Erdos195.StackShell
import Erdos195.StretchPacking
import Erdos195.StretchUpper
import Erdos195.StripPacking
import Erdos195.SurgeLock
import Erdos195.FlareRays
import Erdos195.BranchPair
import Erdos195.SpanPair
import Erdos195.RillPair
import Erdos195.ShoalPair
import Erdos195.SwellPair
import Erdos195.SurfShore
import Erdos195.SailRays
import Erdos195.BillowRays
import Erdos195.ReefRays
import Erdos195.AtollRays
import Erdos195.JettyRays
import Erdos195.SquallRays
import Erdos195.GaleRays
import Erdos195.CoveCover
import Erdos195.CrestRays
import Erdos195.KeelFull
import Erdos195.MastPair
import Erdos195.SparGrid
import Erdos195.YardGrid
import Erdos195.BowFleet
import Erdos195.CraneFront
import Erdos195.FoamFleet
import Erdos195.KiteRose
import Erdos195.WharfFleet
import Erdos195.SwapExample
import Erdos195.SwapSharp
import Erdos195.SwitchSharp
import Erdos195.TideNat
import Erdos195.TunnelChord
import Erdos195.TwinRays
import Erdos195.Universal
import Erdos195.WakeNat
import Erdos195.Wave3

/-!
# Erdős Problem 195: verified partial results

This file imports the whole development. The common language is the
list-based predicate from Formal Conjectures, in `Erdos195.FC`.

The exact research target from `FormalConjectures/ErdosProblems/195.lean`
is quoted below, not declared. Neither possible numerical answer is
asserted. See `Erdos195.three_or_four`, `Erdos195.three_iff` and
`Erdos195.four_iff` for the unconditional conclusions about the supremum.

```lean
theorem erdos_195 :
    erdos_195.answer = sSup {k : ℕ | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k} := by
```
-/
