import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.L2CompactKernel
import KnotHolonomy.Dots.Development.EuclideanDirac.MatrixTranslationContinuity
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Actual compact spatial smoothing kernels

For a scalar L² kernel k and an actual compactly supported smooth cutoff χ,
the operator obtained by integrating χ(z) k(·-z) ⊗ u(z) is compact on the
original complex physical L² space (with its real linear structure).
Translation continuity proves that the operator-valued kernel is continuous;
the cutoff makes it genuinely L²; simple-kernel approximation proves
compactness.  No compactness or finite-rank approximation is assumed.

The file constructs actual compact approximating operators.  Identifying
their approximation in the H¹-to-L² operator norm is still a separate step
in the native Rellich proof.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

/-- Literal spatial translation on scalar complex L². -/
def translateSpatialScalarL2 (z : Spatial) (k : Lp ℂ 2 (volume : Measure Spatial)) :
    Lp ℂ 2 (volume : Measure Spatial) :=
  Lp.compMeasurePreserving (fun x => x + -z)
    (measurePreserving_add_right volume (-z)) k

theorem translateSpatialScalarL2_ae (z : Spatial)
    (k : Lp ℂ 2 (volume : Measure Spatial)) :
    translateSpatialScalarL2 z k =ᵐ[volume] fun x => k (x - z) := by
  simpa [translateSpatialScalarL2, sub_eq_add_neg, Function.comp_def] using
    Lp.coeFn_compMeasurePreserving k (measurePreserving_add_right volume (-z))

@[simp] theorem norm_translateSpatialScalarL2 (z : Spatial)
    (k : Lp ℂ 2 (volume : Measure Spatial)) : ‖translateSpatialScalarL2 z k‖ = ‖k‖ :=
  Lp.norm_compMeasurePreserving k (measurePreserving_add_right volume (-z))

private def spatialScalarTranslationMaps : C(Spatial, C(Spatial, Spatial)) :=
  (ContinuousMap.mk (fun zx : Spatial × Spatial => zx.2 + -zx.1)
    (continuous_snd.add continuous_fst.neg)).curry

theorem continuous_translateSpatialScalarL2 (k : Lp ℂ 2 (volume : Measure Spatial)) :
    Continuous (fun z => translateSpatialScalarL2 z k) := by
  exact continuous_const.compMeasurePreservingLp spatialScalarTranslationMaps.continuous
    (fun z => measurePreserving_add_right volume (-z)) (by norm_num)

/-- The actual tensor map k ↦ (v ↦ k(·) • v), with both bilinear variables
bundled continuously by the existing pointwise L² construction. -/
def spatialScalarTensor : Lp ℂ 2 (volume : Measure Spatial) →L[ℂ]
    (ComplexForm →L[ℂ] SpatialL2) :=
  (((ContinuousLinearMap.lsmul ℂ ℂ (E := ComplexForm)).flip).compLpL₂ 2 volume).flip

theorem spatialScalarTensor_ae (k : Lp ℂ 2 (volume : Measure Spatial)) (v : ComplexForm) :
    spatialScalarTensor k v =ᵐ[volume] fun x => k x • v := by
  exact ((ContinuousLinearMap.lsmul ℂ ℂ (E := ComplexForm)).flip v).coeFn_compLp k

/-- The genuine operator-valued kernel of convolution after the supplied
input cutoff; every value is a concrete translated scalar tensor map. -/
def spatialCutoffSmoothingKernel (k : Lp ℂ 2 (volume : Measure Spatial))
    (chi : 𝓢(Spatial, ℂ)) (z : Spatial) : ComplexForm →L[ℝ] SpatialL2 :=
  (chi z • spatialScalarTensor (translateSpatialScalarL2 z k)).restrictScalars ℝ

theorem continuous_spatialCutoffSmoothingKernel (k : Lp ℂ 2 (volume : Measure Spatial))
    (chi : 𝓢(Spatial, ℂ)) : Continuous (spatialCutoffSmoothingKernel k chi) := by
  exact (ContinuousLinearMap.continuous_restrictScalars ℝ).comp
    (chi.continuous.smul
      (spatialScalarTensor.continuous.comp (continuous_translateSpatialScalarL2 k)))

theorem spatialCutoffSmoothingKernel_compactSupport
    (k : Lp ℂ 2 (volume : Measure Spatial)) (chi : 𝓢(Spatial, ℂ))
    (hc : HasCompactSupport chi) : HasCompactSupport (spatialCutoffSmoothingKernel k chi) := by
  exact (hc.smul_right (f' := fun z => spatialScalarTensor (translateSpatialScalarL2 z k))).comp_left
    (show (0 : ComplexForm →L[ℂ] SpatialL2).restrictScalars ℝ = 0 from rfl)

theorem spatialCutoffSmoothingKernel_memLp
    (k : Lp ℂ 2 (volume : Measure Spatial)) (chi : 𝓢(Spatial, ℂ))
    (hc : HasCompactSupport chi) : MemLp (spatialCutoffSmoothingKernel k chi) 2 volume :=
  (continuous_spatialCutoffSmoothingKernel k chi).memLp_of_hasCompactSupport
    (spatialCutoffSmoothingKernel_compactSupport k chi hc)

/-- A concrete compact smoothing operator on the actual physical L²
carrier.  Its definition uses the ordinary Bochner L² kernel pairing. -/
def spatialCutoffSmoothing (k : Lp ℂ 2 (volume : Measure Spatial))
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) : SpatialL2 →L[ℝ] SpatialL2 :=
  l2OperatorKernel volume
    ((spatialCutoffSmoothingKernel_memLp k chi hc).toLp (spatialCutoffSmoothingKernel k chi))

/-- Exact integral formula for the actual smoothing map. -/
theorem spatialCutoffSmoothing_apply (k : Lp ℂ 2 (volume : Measure Spatial))
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) (u : SpatialL2) :
    spatialCutoffSmoothing k chi hc u =
      ∫ z : Spatial, chi z • spatialScalarTensor (translateSpatialScalarL2 z k) (u z) := by
  rw [spatialCutoffSmoothing, l2OperatorKernel_apply]
  apply integral_congr_ae
  filter_upwards [(spatialCutoffSmoothingKernel_memLp k chi hc).coeFn_toLp] with z hz
  rw [hz]
  rfl

/-- Compactness is proved for every actual scalar L² kernel and actual
compact cutoff, without assuming native compact inclusion or Rellich. -/
theorem spatialCutoffSmoothing_isCompact (k : Lp ℂ 2 (volume : Measure Spatial))
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) :
    IsCompactOperator (spatialCutoffSmoothing k chi hc) :=
  l2OperatorKernel_isCompact volume _

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
