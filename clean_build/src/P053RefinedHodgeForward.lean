import P053RefinedHodgeDescent

/-! The original calibrated Hodge equation is preserved by the actual
orientation-sign refinement, using the same two-slot metric pullback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedHodgeForward
open Geometry Geometry.GG26CanonicalFibre P037OriginalFlat P037NativeAtlas
open P037OrientedCharts P037OrientedMetric P037OrientedGeometry P053RefinedCore
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM)
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source) (cal : CalibrationData I C)
  (ε : ι → NativeE 4 → ℝ)
  (hread : ∀ i (p : (C i).source), cal.sign i p = ε i (C i p.val))
  (g : NativeMetricData (ofDiffeomorphicCover I C cover))
local notation "plusC" => P037OrientedGeometry.charts I C cal
local notation "plusCover" => P037OrientedGeometry.charts_cover I C cal cover
local notation "plusG" => P037OrientedGeometry.metric I C cal cover g
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "std" => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

include hread in
theorem refine_selfDual (s : AtlasCore x d S hS hAb anchor I C cover 2)
    (hs : ∀ i z, z ∈ (C i).target →
      P037Hodge.calibratedHodge std (g.tensor i z) (ε i z) (s.val i z) = s.val i z)
    (a : ι × Bool) (z : NativeE 4) (hz : z ∈ (plusC a).target) :
    (P053PositiveFlatHodge.hodge x d S hS hAb anchor I plusC plusCover plusG).star a z
      ((refineCore x d S hS hAb anchor I C cover cal 2 s).val a z) =
      (refineCore x d S hS hAb anchor I C cover cal 2 s).val a z := by
  let E := signEquiv (m:=4) a.2
  let t := s.val a.1 (E.symm z)
  let r := (refineCore x d S hS hAb anchor I C cover cal 2 s).val a z
  have hzr : E.symm z ∈ (C a.1).target :=
    refined_target_raw I C cal.sign cal.locally_constant a z hz
  have hr : r = t.compContinuousLinearMap E.symm.toContinuousLinearMap :=
    refineField_on x d S hS hAb anchor I C cover cal 2 s a z hz
  have hc := P037RefinedHodge.actual_hodge_readback I C cal.sign cal.locally_constant
    ε hread cover g a z hz t
  have hp := hs a.1 (E.symm z) hzr
  have he : P037Hodge.calibratedHodge std (refinedTensor I C cover g a z) 1 r = r :=
    (congrArg (P037Hodge.calibratedHodge std (refinedTensor I C cover g a z) 1) hr).trans
      (hc.symm.trans
        ((congrArg (fun B : NativeAlternating 4 2 V =>
          B.compContinuousLinearMap E.symm.toContinuousLinearMap) hp).trans hr.symm))
  exact (P053PositiveFlatHodge.readback x d S hS hAb anchor I plusC plusCover
    plusG a z r).trans he

#print axioms refine_selfDual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedHodgeForward
