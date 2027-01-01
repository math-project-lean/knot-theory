import CT01ActualAffinePostingGerm
import CT01ActualSmoothChartOverlap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffinePostingFrame
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031044Record GP031045V2 GP031050
open KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open CT01ActualAffineClockLift CT01ActualAffineChart CT01ActualSquarePlaneAffine
open CT01ActualAffinePostingGerm
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingPointIso
open CT01ActualOutgoingPostedFrame CT01ActualRetainedClockAngleSquare
open CT01ActualSmoothChartOverlap CT01ActualSmoothChartSign CT01OriginalOutgoingPointedProduct
open CT01CurrentOutgoingPhysicalProductCollar
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

private theorem rescaled_positive_frame {W : Type} [AddCommMonoid W] [Module ℝ W]
    (A : W [⋀^Fin 2]→ₗ[ℝ] ℝ) (w : Fin 2 → W) (a : Fin 2 → ℝ)
    (ha : ∀ i,0 < a i) (h : 0 < A w) : 0 < A (fun i => a i • w i) := by
  rw [AlternatingMap.map_smul_univ,smul_eq_mul]
  exact mul_pos (Finset.prod_pos (fun i _ => ha i)) h

section
variable {ES HS S X : Type} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
    [TopologicalSpace HS] [TopologicalSpace S] [ChartedSpace HS S]
    [TopologicalSpace X] [ChartedSpace E X]
    (Iraw : ModelWithCorners ℝ ES HS)

private theorem coefficient_from_scaled_tangent
    (A : E → S) (N : S → X) (p : S) (hap : A 0 = p)
    (dA : MDifferentiableAt I2 Iraw A (0:E)) (dN : MDifferentiableAt Iraw I2 N (A 0))
    (L : E →L[ℝ] ES) (hd : mfderiv I2 Iraw A (0:E) = L)
    (w : Fin 2 → ES) (a : Fin 2 → ℝ) (ha : ∀ i, 0 < a i)
    (scale : ∀ i, L (EuclideanSpace.basisFun (Fin 2) ℝ i) = a i • w i)
    (O : SmoothOrientation (n:=2) X)
    (pos : 0 < O.topForm (N p) (fun i => mfderiv Iraw I2 N p (w i))) :
    MDifferentiableAt I2 I2 (N ∘ A) (0:E) ∧
      0 < nativeOrientationParameterCoefficient O (N ∘ A) 0 := by
  refine ⟨dN.comp 0 dA,?_⟩
  subst p
  let D := mfderiv Iraw I2 N (A 0)
  have comp : mfderiv I2 I2 (N ∘ A) (0:E) = D.comp L := by
    exact (mfderiv_comp (0:E) dN dA).trans (congrArg (fun Lx : E →L[ℝ] ES => D.comp Lx) hd)
  have eval (i : Fin 2) :
      nativeOrientationParameterTangent (N ∘ A) (0:E) (EuclideanSpace.basisFun (Fin 2) ℝ i) =
        a i • D (w i) := by
    change mfderiv I2 I2 (N ∘ A) (0:E) (EuclideanSpace.basisFun (Fin 2) ℝ i) = _
    exact (congrArg (fun B : E →L[ℝ] E => B (EuclideanSpace.basisFun (Fin 2) ℝ i)) comp).trans
      ((congrArg D (scale i)).trans (map_smul D (a i) (w i)))
  unfold nativeOrientationParameterCoefficient
  rw [funext eval]
  exact rescaled_positive_frame (O.topForm (N (A 0))).toAlternatingMap (fun i => D (w i)) a ha pos
end

theorem exactPlanePosting_positive_native_coefficient
    (P : GP01Data x d G) (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    let p : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
    ∀ O : SmoothOrientation (n:=2) Y,
    0 < O.topForm (actualPostedOutgoingAngle x d G p)
      (fun i => mfderiv J I2 (actualPostedOutgoingAngle x d G) p (originalSurfaceTimeAngularFrame i)) →
    MDifferentiableAt I2 I2 (exactPlaneOutgoingPosting x d G t η hη hlt) (0:E) ∧
      0 < nativeOrientationParameterCoefficient O (exactPlaneOutgoingPosting x d G t η hη hlt) (0:E) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  let p : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
  dsimp only
  intro O hpos
  let A := exactLiftedPlaneAngleClock x d t η hη hlt
  let N := actualPostedOutgoingAngle x d G
  have ha : A 0 = p := exactLiftedPlaneAngleClock_at_center x d t η hη hlt
  have dA : MDifferentiableAt I2 J A (0:E) :=
    (exactLiftedPlaneAngleClock_smooth x d t η hη hlt).mdifferentiableAt (by simp)
  have dN : MDifferentiableAt J I2 N (A 0) :=
    (actualPostedOutgoingAngle_smooth x d G P (A 0)).mdifferentiableAt (by simp)
  exact coefficient_from_scaled_tangent J A N p ha dA dN _
    (exactLiftedPlaneAngleClock_mfderiv x d t η hη hlt) originalSurfaceTimeAngularFrame
    (fun i => if i=0 then η/2 else Real.pi/2)
    (normalizedOutgoingRaw_basis_positive η hη) (normalizedOutgoingRaw_basis η) O hpos

#print axioms coefficient_from_scaled_tangent
#print axioms exactPlanePosting_positive_native_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffinePostingFrame
