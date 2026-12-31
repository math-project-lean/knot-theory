import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.SpatialCompactSmoothing
import KnotHolonomy.Dots.Development.EuclideanDirac.ConvolutionPairing
import KnotHolonomy.Dots.Development.SingularAnalysis.LpDistributionCompatibility

/-!
# Identification of the compact kernel with actual convolution

The concrete compact kernel operator from `SpatialCompactSmoothing` equals
the existing physical L² convolution after the actual cutoff multiplier.
The proof compares their genuine tempered-distribution pairings and uses
the existing uniqueness theorem for locally integrable representatives.

Thus the previously defined, unchanged spatial convolution/cutoff operator
is proved compact.  Uniform approximation on H¹ bounded sets and the native
global compact inclusion remain subsequent steps.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

open Set Function Filter Topology MeasureTheory TemperedDistribution
open scoped ENNReal NNReal SchwartzMap

namespace KnotHolonomy.Dots.Development.FixedConeFamilyBridge

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.EuclideanDirac
open SU2OneForm SpatialHessian

theorem spatialCutoffSmoothing_integrable (k : Lp ℂ 2 (volume : Measure Spatial))
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) (u : SpatialL2) :
    Integrable (fun z : Spatial => chi z •
      spatialScalarTensor (translateSpatialScalarL2 z k) (u z)) volume := by
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.id ℝ (ComplexForm →L[ℝ] SpatialL2)).memLp_of_bilin 1
      (spatialCutoffSmoothingKernel_memLp k chi hc) (Lp.memLp u))

theorem schwartzL2Pairing_spatialScalarTensor (phi : 𝓢(Spatial, ℂ))
    (k : Lp ℂ 2 (volume : Measure Spatial)) (v : ComplexForm) :
    schwartzL2Pairing phi (spatialScalarTensor k v) = (∫ x : Spatial, phi x * k x) • v := by
  rw [schwartzL2Pairing_apply, ← integral_smul_const]
  apply integral_congr_ae
  filter_upwards [spatialScalarTensor_ae k v] with x hx
  rw [hx, smul_smul]

theorem scalarTranslatedKernel_pairing (k phi : 𝓢(Spatial, ℂ)) (z : Spatial) :
    (∫ x : Spatial, phi x * translateSpatialScalarL2 z (k.toLp 2 volume) x) =
      scalarSchwartzConvolution (reflectSchwartz k) phi z := by
  calc
    _ = ∫ x : Spatial, phi x * k (x - z) := by
      apply integral_congr_ae
      filter_upwards [translateSpatialScalarL2_ae z (k.toLp 2 volume),
        (measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae
          (k.coeFn_toLp 2 volume)] with x hx hk
      rw [hx]
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        congrArg (fun w : ℂ => phi x * w) hk
    _ = ∫ y : Spatial, phi (y + z) * k y := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x : Spatial => phi x * k (x - z)) z).symm
    _ = ∫ y : Spatial, k y * phi (z + y) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [add_comm y z, mul_comm]
    _ = _ := (scalarSchwartzConvolution_reflected_integral k phi z).symm

theorem spatialCutoffSmoothing_pairing (k phi : 𝓢(Spatial, ℂ))
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) (u : SpatialL2) :
    schwartzL2Pairing phi (spatialCutoffSmoothing (k.toLp 2 volume) chi hc u) =
      ∫ z : Spatial, chi z •
        (scalarSchwartzConvolution (reflectSchwartz k) phi z • u z) := by
  have hi : Integrable (fun z : Spatial => chi z •
      spatialScalarTensor (translateSpatialScalarL2 z (k.toLp 2 volume)) (u z)) volume :=
    spatialCutoffSmoothing_integrable (k.toLp 2 volume) chi hc u
  rw [spatialCutoffSmoothing_apply,
    ← (schwartzL2Pairing phi).integral_comp_comm (φ := fun z : Spatial => chi z •
      spatialScalarTensor (translateSpatialScalarL2 z (k.toLp 2 volume)) (u z)) hi]
  simp only [map_smul, schwartzL2Pairing_spatialScalarTensor, scalarTranslatedKernel_pairing]

/-- The actual compact kernel has the exact same distribution as the
previously defined convolution of the actual localized L² field. -/
theorem spatialCutoffSmoothing_distribution (k : 𝓢(Spatial, ℂ))
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) (u : SpatialL2) :
    (spatialCutoffSmoothing (k.toLp 2 volume) chi hc u : 𝓢'(Spatial, ComplexForm)) =
      distributionConvolution k (schwartzL2Product chi u : 𝓢'(Spatial, ComplexForm)) := by
  ext phi : 1
  rw [distributionConvolution_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  have hp := spatialCutoffSmoothing_pairing k phi chi hc u
  rw [schwartzL2Pairing_apply] at hp
  rw [hp]
  apply integral_congr_ae
  filter_upwards [schwartzL2Product_ae chi u] with z hz
  rw [hz, smul_comm]

/-- Equality in the original L² carrier, proved from actual locally
integrable distribution uniqueness. -/
theorem spatialCutoffSmoothing_eq_schwartzConvolutionL2
    (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k)
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) (u : SpatialL2) :
    spatialCutoffSmoothing (k.toLp 2 volume) chi hc u =
      schwartzConvolutionL2 k (schwartzL2Product chi u) := by
  apply Lp.ext
  apply LpDistributionCompatibility.ae_eq_of_distribution_eq
  rw [spatialCutoffSmoothing_distribution, schwartzConvolutionL2_distribution k hk]

/-- The unchanged physical convolution-after-cutoff operator is compact.
Every hypothesis concerns the actual scalar kernels; no analytic
compactness conclusion is an input. -/
theorem spatialCutoffConvolution_isCompact (k : 𝓢(Spatial, ℂ)) (hk : HasCompactSupport k)
    (chi : 𝓢(Spatial, ℂ)) (hc : HasCompactSupport chi) :
    IsCompactOperator
      (((schwartzConvolutionCLM k hk).restrictScalars ℝ).comp
        ((schwartzL2Product chi).restrictScalars ℝ)) := by
  have he : ((schwartzConvolutionCLM k hk).restrictScalars ℝ).comp
      ((schwartzL2Product chi).restrictScalars ℝ) =
      spatialCutoffSmoothing (k.toLp 2 volume) chi hc := by
    ext u : 1
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      schwartzConvolutionCLM_apply] using
      (spatialCutoffSmoothing_eq_schwartzConvolutionL2 k hk chi hc u).symm
  rw [he]
  exact spatialCutoffSmoothing_isCompact (k.toLp 2 volume) chi hc

end KnotHolonomy.Dots.Development.FixedConeFamilyBridge
