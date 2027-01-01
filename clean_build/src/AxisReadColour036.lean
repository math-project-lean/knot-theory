import PhysicalBlocks
import ActualColour

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2640000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 10500

open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceActualCapNormalCharts SourceActualCapInteriorModel
open SourceCapFullDiskTransition SourceCapFilledProjectionNeighborhood SourceActualCapLocalNativeTube
open KnotHolonomy.ContractRevision20261110
open KnotHolonomy.Dots.SharedGeometry
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.Repair809

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)


open GG28Construction Geometry.GG02.NormalizedFamily809
open SourceActualDeckCharacter SourceActualDeckCurvature SourceAdjointTrace SourceIdentityHeatCurvature
open SourceCliffordTrace SourceHeatFourierBridge SourceFiniteFourier
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open Geometry.GG21PositiveAxisPoint Geometry.GG06.Rescue809
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)


open SourceActualTwoCapGluing001
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable [NeZero n]


open P030Original Real
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification

open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

def formScalar036 (v : AdjointModel) : ℝ := (modelMatrix v 0 0).im / (2*π)

def momentLaw (M : Hue) (r : ℝ) (v : AdjointModel) : Prop :=
  Matrix.trace (M * adjointMatrix (nativeHilbertEquiv v)) = -8*π*r * formScalar036 v

theorem formScalar_smul (v : AdjointModel) (a : ℝ) :
    formScalar036 (a • v) = a * formScalar036 v := by
  simp only [formScalar036, ← toMatrix_nativeHilbertEquiv, map_smul,
    Matrix.smul_apply, Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]
  ring

private theorem adjMatrix_smul (a : ℝ) (v : HilbertSU2) :
    adjointMatrix (a • v) = a • adjointMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [adjointMatrix,Matrix.smul_apply,Complex.real_smul] <;> ring

theorem momentLaw.zero (M : Hue) (r : ℝ) : momentLaw M r 0 := by
  have h : adjointMatrix 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [adjointMatrix]
  simp only [momentLaw, map_zero, h,mul_zero,Matrix.trace_zero,formScalar036,← toMatrix_nativeHilbertEquiv,
    Matrix.zero_apply,Complex.zero_im,zero_div]

theorem momentLaw.smul {M : Hue} {r : ℝ} {v : AdjointModel} (h : momentLaw M r v) (a : ℝ) :
    momentLaw M r (a • v) := by
  unfold momentLaw at *
  rw [formScalar_smul,map_smul,adjMatrix_smul,Matrix.mul_smul,Matrix.trace_smul,h,smul_eq_mul]
  ring

theorem root_moment (v : AdjointModel) (p : Completion.Surface d.disk) (m ell : ℕ)
    (hcomp : (n:ℝ)*(x.omega:ℝ) = (ell:ℝ))
    (h : Matrix.trace (nativeIsotropyComplex S.bundle (S.atlas.charts p) (-(m:ℤ)) *
        adjointComplex v) =
      virtualCurvatureCharacter (2*(S.atlas.charts p).ell)
        (SourceActualDeckCharacter.angle n (-(m:ℤ))) (-modelMatrix v 0 0)) :
    momentLaw (nativeIsotropyRealMatrix S.bundle (S.atlas.charts p) (-(m:ℤ)))
      (sin ((2*ell:ℕ) * deckAngle n m)) v := by
  have ha : SourceActualDeckCharacter.angle n (-(m:ℤ)) = -deckAngle n m := by
    unfold SourceActualDeckCharacter.angle deckAngle
    push_cast
    ring
  rw [nativeIsotropyComplex, adjointComplex, map_trace_mul_real,
    virtualCurvatureCharacter_eq, ha,chart_ell x d n S p ell hcomp,mul_neg ((2*ell:ℕ) : ℝ),Real.sin_neg] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.re_ofNat,Complex.im_ofNat] at hr
  unfold momentLaw formScalar036
  rw [hr]
  field_simp [Real.pi_ne_zero]
  <;> ring

#print axioms formScalar036
#print axioms momentLaw
#print axioms formScalar_smul
#print axioms momentLaw.zero
#print axioms momentLaw.smul
#print axioms root_moment
end Knot036.Chart
end
