import SignedChart
import ReferenceCount
import OrdinaryRegion
import AddedStar
import OriginalProjection
import RawProjection
import CutBySlots
import PhysicalControls
import CapClosedIntegral
import K036IncomingRetainedRegular
import K036IncomingRetainedTensor
import OutgoingRetainedCross
import K036AtlasHomAlgebra
import K036GapAlgebra
import ClosedCoreDiagonal
import OriginalDiagonal
import K036CylinderIncoming
import CapSelectedZero
import CapDiagonal
import PhysicalSeven
import TargetBackBound
import PhysicalMixed

noncomputable section

open Set MeasureTheory Topology
open scoped BigOperators

namespace Knot036.Chart

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open EndpointIndexContracts ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037SameWitness

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11500

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : PositiveNormalConvention S) (anchor : Circle)

local notation "X" => ActualTwoCapAttachment x d S.completion
local instance : TopologicalSpace X := Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space X := actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace X := actualTwoCapAttachment_compactSpace x d S.completion
local instance : MeasurableSpace X := borel _
local instance : BorelSpace X := ⟨rfl⟩

variable (w : Paired x d n S hn anchor) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "A" => w.Q.D7.native
local notation "ρ" => Analytic.W04.originalDensity x d n S anchor hn w.Q
local notation "density" => P044NativeKad.chartDensity x d n S hS hAb pos anchor hn w.Q hR

theorem kad_balance (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    (∑ l : Label (A), ∫ z in (A).domain (patch (A) l),
      factor (A) l z ^ 2 * ((ρ) (patch (A) l) z * (density) (patch (A) l) z)) =
      ∫ y, P044NativeKad.k_ad x d n S hS hAb pos anchor hn w.Q hR y ∂w.Q.mu := by
  let E : X → ℝ := P044NativeKad.k_ad x d n S hS hAb pos anchor hn w.Q hR
  have hRef := KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature.referenceCurvature_represents S a
  have hRead (j : (A).Chart) : EqOn (fun z => E ((A).projection j z)) ((density) j) ((A).domain j) :=
    fun z hz => P044NativeKad.k_ad_chart x d n S hS hAb pos anchor hn w.Q hR _ hRef j z hz
  have hc : Continuous E := chart_continuous x d n S anchor hn w.Q E (fun j =>
    (P044NativeKad.chartDensity_continuousOn x d n S hS hAb pos anchor hn w.Q hR _ hRef j).congr
      (hRead j))
  have hi : Integrable E w.Q.mu :=
    (Knot036.ReferenceIntegrals.ambient x d n hn S hS hAb pos anchor w hR a).1
  calc
    _ = ∑ l : Label (A), ∫ z in (A).domain (patch (A) l),
        factor (A) l z ^ 2 * ((ρ) (patch (A) l) z * E ((A).projection (patch (A) l) z)) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      refine setIntegral_congr_fun ((A).domain_open (patch (A) l)).measurableSet (fun z hz => ?_)
      exact congrArg (fun v : ℝ => factor (A) l z ^ 2 * ((ρ) (patch (A) l) z * v))
        (hRead (patch (A) l) hz).symm
    _ = _ := chart_signed x d n S anchor hn w.Q E hc hi

#print axioms kad_balance

end Knot036.Chart
end
