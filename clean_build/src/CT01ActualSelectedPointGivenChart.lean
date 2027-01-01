import CT01ActualAffineChartRelative
import CT01ActualAbsolutePointReadback
import CT01ActualSmoothOrientationSection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSelectedPointGivenChart
open CT01ActualAffineChart CT01ActualAffinePair CT01ActualAffineChartRelative
open CT01ActualRetainedClockAngleSquare CT01OriginalOutgoingPointedProduct
open CT01ActualSmoothOrientationSection CT01ActualSmoothChartOverlap CT01ActualSmoothChartSign
open CT01ActualOutgoingAbsCoordinate CT01ActualAbsolutePointReadback
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingIntegerCoordinate
open CT01ActualPlaneCubeMark CT01IntegralPhysicalChartCompatibility
open CT01OriginalIntegralClockRectangle CT01OutgoingSameSeamSupportedChain
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open GP031044Record GP031045V2 GP031050
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem shiftAtZero_eq_cast {M : Type} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [FiniteDimensional ℝ M] (a : M) (h : a=0) :
    nativeChartShift 2 a 0 = (eqToHom (congrArg (integralLocalHomology 2) h)).hom := by
  subst a
  unfold nativeChartShift
  let f : C(M,M) := (Homeomorph.addRight ((0:M)-0) : M ≃ₜ M)
  have hf : f = ContinuousMap.id M := by
    apply ContinuousMap.ext
    intro z
    change z + ((0:M)-0) = z
    simp
  have go (g : C(M,M)) (hg : MapsTo g ({(0:M)}:Set M)ᶜ ({(0:M)}:Set M)ᶜ)
      (e : g = ContinuousMap.id M) :
      integralRelativeHomologyMap 2 g hg = LinearMap.id := by
    subst g
    exact integralRelativeHomologyMap_id 2 _
  exact (go f _ hf).trans (by simp)

section
variable {X M : Type} [TopologicalSpace X] [T1Space X]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]

/-- A literal centered chart cycle mark transfers without changing its
integral value under an actual positive smooth chart transition. -/
theorem cast_centered_chart_mark_eq_target
    (e f : OpenPartialHomeomorph X M) (q : X)
    (he : q∈e.source) (hf : q∈f.source) (hz : e q = 0)
    (hd : DifferentiableAt ℝ (CT01ActualSmoothChartOverlap.actualRelativeChartOverlap e f) (e q))
    (hpos : 0 < (fderiv ℝ (CT01ActualSmoothChartOverlap.actualRelativeChartOverlap e f) (e q)).det)
    (dim : Module.finrank ℝ M = 1+1)
    (u : integralLocalHomology 2 q) (μ : integralLocalHomology 2 (0:M))
    (read : (eqToHom (congrArg (integralLocalHomology 2) hz)).hom
      ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom u) = μ) :
    u = pointMarkInChart μ f q hf := by
  apply (physicalChartToZeroEquiv 2 f q hf).injective
  change physicalChartToZero 2 f q hf u = physicalChartToZero 2 f q hf (pointMarkInChart μ f q hf)
  have r := physicalChartToZero_readback_nativeChartShift 2 e q he u
  have s := DFunLike.congr_fun (shiftAtZero_eq_cast (e q) hz)
    ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom u)
  have c := DFunLike.congr_fun (physicalChartToZero_positive_overlap e f q he hf hd hpos 1 dim) u
  exact c.symm.trans (r.trans (s.trans (read.trans (pointMarkInChart_readBack μ f q hf).symm)))
end

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

/-- The exact chosen original signed chain has the original smooth positive
point mark, once the actual same-q affine chart transition is positive. -/
theorem original_signed_class_has_same_q_smooth_mark_of_positive_transition
    (P : GP01Data x d G) (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val)
    (Z : (chains Y).X 2) (hZ : (chains Y).d 2 1 Z=0)
    (U : (chains Y).X 3)
    (V : (chains (({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ:Set Y)).X 2)
    (h : let A : Set Y := ({sameOutgoingPoint x d G t η hη hlt}:Set Y)ᶜ
         Z - rectangleZ (exactNativeSquarePosting x d G t η hη hlt) =
           (chains Y).d 3 2 U + (push (subtypeInclusion A)).f 2 V) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    let e := originalOutgoingPointAffineChart x d G t η hη hlt
    let q := sameOutgoingPoint x d G t η hη hlt
    ∀ O : SmoothOrientation (n:=2) Y,
      DifferentiableAt ℝ (CT01ActualSmoothChartOverlap.actualRelativeChartOverlap e (surfacePointChart O q)) (e q) →
      0 < (fderiv ℝ (CT01ActualSmoothChartOverlap.actualRelativeChartOverlap e (surfacePointChart O q)) (e q)).det →
      integralAbsoluteToRelative 2 ({q}:Set Y)ᶜ (classOfActualClosedTwoChain x d G Z hZ) =
        literalSmoothPointMark O q := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  let e := originalOutgoingPointAffineChart x d G t η hη hlt
  let q := sameOutgoingPoint x d G t η hη hlt
  dsimp only
  intro O hd hpos
  obtain ⟨he,hz⟩ := originalOutgoingPointAffineChart_at_q x d G t η hη hlt
  let f := surfacePointChart O q
  let z := integralAbsoluteToRelative 2 ({q}:Set Y)ᶜ (classOfActualClosedTwoChain x d G Z hZ)
  have simple := original_closed_two_chain_same_q_class_readback x d G t η hη hlt Z hZ U V h
  have read := actual_affine_chart_reads_same_q_cube x d G t η hη hlt he hz
    (exactPostingMapsPuncture x d G t η hη hlt)
  have mark := (congrArg (fun u => (eqToHom (congrArg (integralLocalHomology 2) hz)).hom
    ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom u)) simple).trans read
  exact cast_centered_chart_mark_eq_target e f q he (surfacePointChart_source O q) hz hd hpos
    (by simp) z literalPlaneTwo mark

#print axioms cast_centered_chart_mark_eq_target
#print axioms original_signed_class_has_same_q_smooth_mark_of_positive_transition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSelectedPointGivenChart
