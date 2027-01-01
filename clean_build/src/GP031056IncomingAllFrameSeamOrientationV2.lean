import GP031056IncomingAngleTimeDifferential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042RadialV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031042Band
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043Outgoing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031043OverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031053
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031054
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031055

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open Geometry.GP01
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceUnknotNormalCoordinates
open Geometry.GG01.IncomingSign
open KnotHolonomy.Dots.Development.FlatCorrespondence
local notation "J" => SurfaceAngleTimeModel
local notation "RP" => 𝓘(ℝ,ℝ×ℝ)
def xyRows : (ℝ×ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![v.1,v.2]
  map_add' a b := by ext i; fin_cases i <;> rfl
  map_smul' r a := by ext i; fin_cases i <;> rfl
def cartesianArea : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap xyRows
theorem cartesianArea_value (v : Fin 2 → ℝ×ℝ) :
    cartesianArea v = (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2 := by
  change Matrix.det (fun i j : Fin 2 => xyRows (v i) j) = _
  rw [Matrix.det_fin_two]; dsimp [xyRows]; ring
theorem incomingAllFrameOrientation (p : ℝ × capAttachmentTimeOpen x d) :
    letI := G.surfaceCharts
    ∃ k > (0:ℝ), ∀ v : Fin 2 → ℝ×ℝ,
      cartesianArea (fun i => mfderiv J RP (diskXY x d) p (v i)) =
      k * G.surfaceOrientation.topForm (incomingRetainedAngleParam x d G p)
        (fun i => mfderiv J (𝓡 2) (incomingRetainedAngleParam x d G) p (v i)) := by
  let := G.surfaceCharts; let := G.surfaceManifold
  let A := cartesianArea.compLinearMap (mfderiv J RP (diskXY x d) p).toLinearMap
  let B := (G.surfaceOrientation.topForm (incomingRetainedAngleParam x d G p)).toAlternatingMap.compLinearMap
    (mfderiv J (𝓡 2) (incomingRetainedAngleParam x d G) p).toLinearMap
  let b := originalSurfaceTimeAngularBasis
  have a : 0 < A b := by
    change 0 < cartesianArea (fun i => mfderiv J RP (diskXY x d) p (b i))
    rw [cartesianArea_value]
    simp only [b,originalSurfaceTimeAngularBasis_apply]; exact (diskXY_originalFrame_positive x d p)
  have bpos : 0 < B b := by
    change 0 < G.surfaceOrientation.topForm _ (fun i => mfderiv J (𝓡 2) _ p (originalSurfaceTimeAngularBasis i))
    rw [originalSurfaceTimeAngularBasis_apply]
    exact incomingRetainedAngle_positive x d G p
  refine ⟨A b/B b,div_pos a bpos,?_⟩
  intro w
  change A w = A b / B b * B w
  have hA : A w = A b * b.det w := by exact congrArg (fun L : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ => L w) (A.eq_smul_basis_det b)
  have hB : B w = B b * b.det w := by exact congrArg (fun L : (ℝ×ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ => L w) (B.eq_smul_basis_det b)
  rw [hA,hB]; field_simp [bpos.ne']
#print axioms incomingAllFrameOrientation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031056
