import P053CalibratedHodgeData
import P037NativeHodgeReadout

/-! The genuine positive Hodge data on the original sign-refined cover.
Both transport laws are the original P037 metric Hodge theorems. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053PositiveFlatHodge
open P037NativeAtlas P037OriginalFlat
open Geometry Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
local notation "A" => ofDiffeomorphicCover I C covers
local notation "F" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "R" => nativeAlternating x d S hS hAb anchor A 2
variable (g : NativeMetricData (ofDiffeomorphicCover I C covers))
include g

 def hodge : NativeHodgeTwoData A F :=
  P053CalibratedHodge.hodgeTwo I C covers F g (fun _ _ => 1)
    (fun _ => contDiffOn_const) (by intro i z hz; norm_num)

 theorem readback (i : ι) (z : NativeE 4) (T : NativeAlternating 4 2 (F i)) :
    (hodge x d S hS hAb anchor I C covers g).star i z T =
      nativeHodge2 x d S hS hAb anchor A g P053CalibratedHodge.e4 i z T :=
  P053CalibratedHodge.star_readback I C covers F g (fun _ _ => 1) i z T

 def laws (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers)) :
    NativeHodgeTwoLaws A F B R (hodge x d S hS hAb anchor I C covers g) where
  overlap a z hz T := by
    rw [readback,readback]
    exact nativeHodge2_arrow x d S hS hAb anchor A L g P053CalibratedHodge.e4 a z hz T
  deck i k z hz T := by
    rw [readback,readback]
    apply ContinuousAlternatingMap.ext
    intro v
    have h := nativeHodge2_deck_all_slots x d S hS hAb anchor A L g
      P053CalibratedHodge.e4 i k z hz T
      (fun j => ((A).deckDerivative i k z).symm (v j))
    rw [nativeAlternating_deck_all_slots x d S hS hAb anchor A 2 i k z hz]
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

#print axioms hodge
#print axioms readback
#print axioms laws
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053PositiveFlatHodge
end
