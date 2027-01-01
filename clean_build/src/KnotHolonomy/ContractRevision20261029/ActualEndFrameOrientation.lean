import KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates
import KnotHolonomy.ContractRevision20261020.NativeParameterTopForm

/-! Measurability of the actual product-frame orientation sign.
The sign is evaluated on the original orientation form and the original
smooth product frame. Its local determinant formula uses genuine fixed
chart coordinates. No preferred-selector regularity or chosen positive
orientation is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261029.ActualEndFrameOrientation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndTangentBasis NativeCovariantCalculus NativeGlobalChartFields
open NativeParameterTopForm NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedTangentCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (side : Bool) (anchor : physicalEndOpen G side)

/-- The original orientation evaluated on the actual outward product frame. -/
def actualEndFrameOrientationCoefficient (q : ASDGeometry.Complement G) : ℝ :=
  ASDGeometry.orientationForm G q (fun i => actualEndFrameField G nu z₀ side anchor i q)

def actualEndFrameOrientationSign (q : ASDGeometry.Complement G) : ℝ :=
  nativeScalarOrientationSign (actualEndFrameOrientationCoefficient G nu z₀ side anchor q)

/-- Direct fixed-chart coefficients of the same actual product frame. -/
def actualEndChartFrameMatrix (a q : ASDGeometry.Complement G) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
  ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a)
    (⟨q,actualEndFrameField G nu z₀ side anchor j q⟩ : TangentBundle (𝓡 4) _)).2 i

theorem actualEndFrameOrientationCoefficient_fixedChart
    (a q : ASDGeometry.Complement G)
    (hq : q ∈ (extChartAt (𝓡 4) a).source) :
    actualEndFrameOrientationCoefficient G nu z₀ side anchor q =
      nativeComplementOrientationCoefficient G a (extChartAt (𝓡 4) a q) *
        Matrix.det (actualEndChartFrameMatrix G nu z₀ side anchor a q) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hqb : q ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using hq
  let b := nativeOrientationChartBasis a q hq
  let v := fun j => actualEndFrameField G nu z₀ side anchor j q
  have hC : b.toMatrix v = actualEndChartFrameMatrix G nu z₀ side anchor a q := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (e.continuousLinearEquivAt ℝ q hqb).symm.toLinearEquiv).repr (v j) i = _
    simp only [Module.Basis.map_repr,LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv,ContinuousLinearEquiv.symm_symm,
      EuclideanSpace.basisFun_repr]
    change (e.continuousLinearEquivAt ℝ q hqb (v j)) i = _
    rfl
  have hb : (b : Fin 4 → TangentSpace (𝓡 4) q) =
      fun i => nativeFixedChartField a i q := funext (nativeOrientationChartBasis_apply a q hq)
  have h := congrArg (fun A : TangentSpace (𝓡 4) q [⋀^Fin 4]→ₗ[ℝ] ℝ => A v)
    ((ASDGeometry.orientationForm G q).toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
    Module.Basis.det_apply,smul_eq_mul] at h
  have hcoef : (ASDGeometry.orientationForm G q) (fun i => nativeFixedChartField a i q) =
      nativeComplementOrientationCoefficient G a (extChartAt (𝓡 4) a q) :=
    nativeOrientation_fixedChart_coefficient (nativeComplementSmoothOrientation G) a q hq
  rw [hC,hb,hcoef] at h
  exact h

variable (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)

/-- Only the actual smooth frame and original smooth orientation are used. -/
theorem actualEndFrameOrientationCoefficient_continuousOn
    (hnu : (nu : ℝ) ≠ 0) (a : ASDGeometry.Complement G) :
    ContinuousOn (actualEndFrameOrientationCoefficient G nu z₀ side anchor)
      (actualFixedEndChartBase E J side a) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let U := actualFixedEndChartBase E J side a
  let e := trivializationAt (Model 4) (TangentSpace (𝓡 4)) a
  have hmat (i j : Fin 4) : ContinuousOn
      (fun q => actualEndChartFrameMatrix G nu z₀ side anchor a q i j) U := by
    intro q hq
    have hs := (actualEndFrameField_contMDiffAt G nu z₀ hnu side anchor j q hq.2).continuousAt
    have hqb : q ∈ e.baseSet := nativeTensorChartBase_tangent AdjointModel a q hq.1
    have hc := (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr hqb)).comp hs
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).continuousAt.comp hc.snd).continuousWithinAt
  have hmat' : ContinuousOn (actualEndChartFrameMatrix G nu z₀ side anchor a) U :=
    continuousOn_pi.mpr (fun i => continuousOn_pi.mpr (hmat i))
  have ho : ContinuousOn
      (fun q => nativeComplementOrientationCoefficient G a (extChartAt (𝓡 4) a q)) U :=
    (nativeComplementOrientationCoefficient_contDiffOn G a).continuousOn.comp
      ((continuousOn_extChartAt a).mono (fun _ hq => hq.1.1))
      (fun _ hq => (extChartAt (𝓡 4) a).map_source hq.1.1)
  exact (ho.mul (continuous_id.matrix_det.comp_continuousOn hmat')).congr
    (fun q hq => actualEndFrameOrientationCoefficient_fixedChart G nu z₀ side anchor a q hq.1.1)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

theorem actualEndFrameOrientationSign_measurable_on_chart
    (hnu : (nu : ℝ) ≠ 0) (a : ASDGeometry.Complement G) :
    Measurable (fun q : actualFixedEndChartBase E J side a =>
      actualEndFrameOrientationSign G nu z₀ side anchor q.val) := by
  have hc : Continuous (fun q : actualFixedEndChartBase E J side a =>
      actualEndFrameOrientationCoefficient G nu z₀ side anchor q.val) :=
    (actualEndFrameOrientationCoefficient_continuousOn G nu z₀ side anchor E J hnu a).comp_continuous
      continuous_subtype_val (fun q => q.property)
  exact measurable_const.ite (isOpen_lt continuous_const hc).measurableSet measurable_const

/-- The sign is literally the retained product orientation at every end point. -/
theorem actualEndFrameOrientationSign_atPoint
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) :
    actualEndFrameOrientationSign G nu z₀ side anchor (nativeProductEndPoint G side p) =
      actualProductEndOrientationSign G nu z₀ side (p.1.val,p.2)
        ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property) := by
  simp only [actualEndFrameOrientationSign,actualEndFrameOrientationCoefficient,
    actualEndFrameField_atPoint,actualProductEndOrientationSign]
  rfl

#print axioms actualEndFrameOrientationCoefficient_continuousOn
#print axioms actualEndFrameOrientationSign_measurable_on_chart
#print axioms actualEndFrameOrientationSign_atPoint
end KnotHolonomy.ContractRevision20261029.ActualEndFrameOrientation
end
