import CT01ActualAffinePostingFrame
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineChartPositive
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031044Record GP031045V2 GP031050
open KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeParameterTopForm
open CT01ActualAffineClockLift CT01ActualAffineChart CT01ActualSquarePlaneAffine
open CT01ActualAffinePostingGerm CT01ActualAffinePostingFrame
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingPointIso
open CT01ActualOutgoingPostedFrame CT01ActualRetainedClockAngleSquare
open CT01ActualSmoothChartOverlap CT01ActualSmoothChartSign CT01OriginalOutgoingPointedProduct
open CT01CurrentOutgoingPhysicalProductCollar
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => SurfaceAngleTimeModel
local notation "I2" => 𝓡 2
section GenericCoefficient
local notation "V" => Model 2
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold I2 ∞ Y] [T2Space Y]

/-- The actual parameter derivative in the recalibrated physical point chart
is positive whenever the native ordered frame evaluates positively.
Uses only derivatives at the given point; no global chart assumption. -/
theorem ct08_param_positive_in_physical_point_chart
    (O : SmoothOrientation (n:=2) Y) (f : V → Y) (z : V)
    (df : MDifferentiableAt I2 I2 f z)
    (hp : 0 < nativeOrientationParameterCoefficient O f z) :
    DifferentiableAt ℝ ((surfacePointChart O (f z)) ∘ f) z ∧
    0 < (fderiv ℝ ((surfacePointChart O (f z)) ∘ f) z).det := by
  let p := f z
  let R := surfacePointCorrection O p
  let e := chartAt V p
  have hz : p ∈ (extChartAt I2 p).source := by
    rw [extChartAt_source]
    exact mem_chart_source V p
  have h := surfaceParam_clock O p f z df hz
  have de : DifferentiableAt ℝ (e ∘ f) z := by
    have m := ((contMDiffOn_chart (I:=I2) (n:=∞) (x:=p)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source V p))).mdifferentiableAt (by simp)
    have w := m.comp z df
    exact mdifferentiableAt_iff_differentiableAt.mp w
  have e' : (extChartAt I2 p) ∘ f = e ∘ f := rfl
  rw [e'] at h
  change DifferentiableAt ℝ ((R.toContinuousLinearMap : V → V) ∘ (e ∘ f)) z ∧
    0 < (fderiv ℝ ((R.toContinuousLinearMap : V → V) ∘ (e ∘ f)) z).det
  have dr := R.toContinuousLinearMap.hasFDerivAt (x:= e (f z))
  refine ⟨(dr.comp z de.hasFDerivAt).differentiableAt,?_⟩
  rw [(dr.comp z de.hasFDerivAt).fderiv]
  change 0 < LinearMap.det (R.toContinuousLinearMap.toLinearMap.comp
    (fderiv ℝ (e ∘ f) z).toLinearMap)
  rw [LinearMap.det_comp]
  let A := physicalSurfaceChartCoefficient O p p
  let D := (fderiv ℝ (e ∘ f) z).det
  let B := R.toContinuousLinearMap.det
  have a : 0 < A*D := h ▸ hp
  have b : 0 < B*A := surfacePointCorrection_pos O p
  change 0 < B*D
  have q := mul_pos b a
  rw [show (B*A)*(A*D) = (B*D)*A ^ 2 by ring] at q
  exact pos_of_mul_pos_left q (sq_nonneg A)

private theorem chartPositiveOfNativeGerm
    (O : SmoothOrientation (n:=2) Y) (F : V → Y) (q : Y) (e : OpenPartialHomeomorph Y V)
    (eq0 : F 0=q) (ec : e q=0) (dg : (↑e.symm : V → Y) =ᶠ[𝓝 (0:V)] F)
    (df : MDifferentiableAt I2 I2 F 0)
    (hf : 0 < nativeOrientationParameterCoefficient O F 0) :
    DifferentiableAt ℝ (actualRelativeChartOverlap e (surfacePointChart O q)) (e q) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e (surfacePointChart O q)) (e q)).det := by
  have out := ct08_param_positive_in_physical_point_chart O F 0 df hf
  rw [eq0] at out
  have eq : (actualRelativeChartOverlap e (surfacePointChart O q) : V → V) =ᶠ[𝓝 (0:V)]
      (surfacePointChart O q ∘ F) := dg.fun_comp (surfacePointChart O q)
  rw [ec]
  refine ⟨out.1.congr_of_eventuallyEq eq,?_⟩
  have det := congrArg (fun l : V →L[ℝ] V => l.det) (eq.fderiv_eq (𝕜 := ℝ))
  exact det.symm ▸ out.2

end GenericCoefficient

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

theorem original_affine_chart_transition_positive
    (P : GP01Data x d G) (t : T) (η : ℝ) (hη : 0<η) (hlt : η<t.val) :
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    let e := originalOutgoingPointAffineChart x d G t η hη hlt
    let q := sameOutgoingPoint x d G t η hη hlt
    let p : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
    ∀ O : SmoothOrientation (n:=2) Y,
    0 < O.topForm (actualPostedOutgoingAngle x d G p)
      (fun i => mfderiv J I2 (actualPostedOutgoingAngle x d G) p (originalSurfaceTimeAngularFrame i)) →
    DifferentiableAt ℝ (actualRelativeChartOverlap e (surfacePointChart O q)) (e q) ∧
      0 < (fderiv ℝ (actualRelativeChartOverlap e (surfacePointChart O q)) (e q)).det := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  let e := originalOutgoingPointAffineChart x d G t η hη hlt
  let q := sameOutgoingPoint x d G t η hη hlt
  let p : ℝ × T := (Real.pi,outgoingClock x d t η hη hlt bandMidClock)
  dsimp only
  intro O hpos
  let F := exactPlaneOutgoingPosting x d G t η hη hlt
  obtain ⟨dF,coeff⟩ := exactPlanePosting_positive_native_coefficient x d G P t η hη hlt O hpos
  have eq0 : F 0 = q := exactPlaneOutgoingPosting_zero x d G t η hη hlt
  have ec := (originalOutgoingPointAffineChart_at_q x d G t η hη hlt).2
  exact chartPositiveOfNativeGerm O F q e eq0 ec
    (exactPlaneOutgoingPosting_germ x d G t η hη hlt) dF coeff

#print axioms ct08_param_positive_in_physical_point_chart
#print axioms original_affine_chart_transition_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineChartPositive
