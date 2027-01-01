import KnotHolonomy.ContractRevision20261029.ActualWeakEndFirstJetL2
import KnotHolonomy.ContractRevision20261029.ActualWeakEndTimeForcing

/-! The actual vector-valued nonlinear Bianchi source, with genuine
L1 in original time of its original spatial L2 norm. Its vector
measurability comes from SAME-F weak Bianchi and SAME DF; its mixed
integrability comes from the already proved original aF envelope. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndBianchiTimeForcing
open ProductL2SliceNorm

private theorem productSliceL2Norm_mono_mul
    {X T Y Z : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (mu : Measure X) (eta : Measure T) [SFinite mu] [SFinite eta]
    (C : NNReal) {f : X × T → Y} {g : X × T → Z}
    (hf : MemLp f 2 (mu.prod eta)) (hg : MemLp g 2 (mu.prod eta))
    (hb : ∀ᵐ t ∂eta, ∀ x, ‖f (x,t)‖ ≤ (C : ℝ)*‖g (x,t)‖) :
    ∀ᵐ t ∂eta, productSliceL2Norm mu f t ≤ (C : ℝ)*productSliceL2Norm mu g t := by
  have hgSq := hg.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  filter_upwards [productSliceL2Norm_eq_lpNorm_ae mu eta hf,
    productSliceL2Norm_eq_lpNorm_ae mu eta hg,
    hf.aestronglyMeasurable.prodMk_right,hg.aestronglyMeasurable.prodMk_right,
    hgSq.prod_left_ae,hb] with t hfn hgn hfm hgm hgi hbound
  have hgt : MemLp (fun x => g (x,t)) 2 mu :=
    (memLp_two_iff_integrable_sq_norm hgm).mpr hgi
  have hineq : ∀ᵐ x ∂mu, ‖f (x,t)‖₊ ≤ C*‖g (x,t)‖₊ :=
    Filter.Eventually.of_forall (fun x => by exact_mod_cast hbound x)
  have he := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hfm hineq 2
  have he' : eLpNorm (fun x => f (x,t)) 2 mu ≤
      (C : ℝ≥0∞)*eLpNorm (fun x => g (x,t)) 2 mu := by
    simpa only [ENNReal.smul_def,smul_eq_mul] using he
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hgt.eLpNorm_ne_top) he'
  rw [hfn,hgn]
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal] using hr

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open ActualWeakEndFirstJetL2 ActualWeakEndProductEnergy ActualWeakEndTimeForcing ActualWeakEndBandTime

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

def actualEndBianchiCommutatorSliceNorm
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) : Completion.PositiveTime → ℝ :=
  productSliceL2Norm (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (actualEndBianchiCommutator S hS u z0 side i j k)

theorem actualEndBianchiCommutatorSliceNorm_le_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) :
    ∀ᵐ t ∂nativeEndTailTimeMeasure,
      actualEndBianchiCommutatorSliceNorm S hS u z0 side i j k t ≤
        384*actualWeakEndBianchiSliceNorm S hS u side t := by
  apply productSliceL2Norm_mono_mul _ _ (384 : NNReal)
    (actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side i j k)
    (actualWeakEnd_memLp S hS z0 side _ _ (actualWeakBianchiEnvelope_memLp_two S hS hAbelian u))
  filter_upwards [nativeEndTailTime_gt_one] with t ht x
  have h := actualEndBianchiCommutator_norm_le S hS u z0 side i j k (x,t) ht
  exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

include hphi in
/-- Actual original-data vector forcing estimate for every cyclic row,
including the purely spatial row. No native spectral assertion is used. -/
theorem actualEndBianchiCommutator_L1_time_L2_space
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) :
    Integrable (actualEndBianchiCommutatorSliceNorm S hS u z0 side i j k)
      nativeEndTailTimeMeasure := by
  have hg := (actualWeakEnd_bianchi_L1_time_L2_space S hS hphi hAbelian u z0 side).const_mul 384
  apply hg.mono'
    (productSliceL2Norm_aestronglyMeasurable _ _
      (actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side i j k).aestronglyMeasurable)
  filter_upwards [actualEndBianchiCommutatorSliceNorm_le_ae S hS hAbelian u z0 side i j k]
    with t ht
  simpa only [actualEndBianchiCommutatorSliceNorm,
    Real.norm_of_nonneg (productSliceL2Norm_nonneg _ _ _)] using ht

include hphi in
/-- The same estimate stated using the actual spatial eLpNorm of the
literal vector-valued cyclic commutator field. -/
theorem actualEndBianchiCommutator_actual_L2_norm_integrable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (z0 : Circle) (side : Bool) (i j k : Fin 4) :
    Integrable (fun t => (eLpNorm (fun x =>
      actualEndBianchiCommutator S hS u z0 side i j k (x,t)) 2
        (patchedConeMeasure (ASDGeometry.endKnot (K := K) side) (nu : ℝ))).toReal)
      nativeEndTailTimeMeasure :=
  (actualEndBianchiCommutator_L1_time_L2_space S hS hphi hAbelian u z0 side i j k).congr
    (productSliceL2Norm_eq_lpNorm_ae _ _
      (actualEndBianchiCommutator_memLp_two S hS hAbelian u z0 side i j k))

#print axioms actualEndBianchiCommutator_L1_time_L2_space
#print axioms actualEndBianchiCommutator_actual_L2_norm_integrable
end KnotHolonomy.ContractRevision20261029.ActualWeakEndBianchiTimeForcing
end
