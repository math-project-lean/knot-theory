import KnotHolonomy.ContractRevision20261029.ActualRegularBandSummability
import KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy

/-! Genuine nonlinear forcing of the SAME original unweighted solution.
The actual smooth moving band times its same aF envelope belongs to L2,
and these actual localized L2 norms are summable. This uses no spectral
conclusion, extra regularity, or replacement field. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualWeakEndBandForcing
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.ContractRevision20261029.ActualBandCoverEvaluation
open KnotHolonomy.ContractRevision20261029.ActualRegularBandSummability
open KnotHolonomy.ContractRevision20261029.ActualWeakEndProductEnergy

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

def actualBandBianchiEnvelope
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) (q : ASDGeometry.Complement S.completion) : ℝ :=
  actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q *
    actualWeakBianchiEnvelope S hS u q

theorem actualBandBianchiEnvelope_nonneg
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) (q : ASDGeometry.Complement S.completion) :
    0 ≤ actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u c q := by
  exact mul_nonneg (ContDiffBump.nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

include hphi in
/-- This is the literal scalar product of the SAME band zero-jet norm
and the same regular-curvature norm restricted to the actual band support. -/
theorem actualBandBianchiEnvelope_eq
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) :
    actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u c =
      fun q => ‖actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        (u.val.val (0 : Fin (S.order-1+1))) q‖ *
        (actualBandRegion S (delta := delta) (phi := phi) c).indicator
          (actualWeakCurvatureNorm S hS u) q := by
  funext q
  unfold actualBandBianchiEnvelope actualWeakBianchiEnvelope actualWeakPerturbationNorm
  rw [canonicalBackground_coefficients]
  by_cases hq : q ∈ actualBandRegion S (delta := delta) (phi := phi) c
  · rw [indicator_of_mem hq,norm_smul,
      Real.norm_of_nonneg (show 0 ≤ actualRegularBand S (phi := phi)
        (max (delta false) (delta true)) c q from ContDiffBump.nonneg _)]
    exact (mul_assoc _ _ _).symm
  · have hz : actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q = 0 := by
      change bandBump (max (delta false) (delta true)) (Real.log (phi q)+c) = 0
      exact image_eq_zero_of_notMem_tsupport hq
    rw [hz,zero_smul,norm_zero,zero_mul,zero_mul]

include hphi in
theorem actualBandBianchiEnvelope_eLpNorm_le
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) :
    eLpNorm (actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u c) 2 S.measure ≤
      eLpNorm (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        (u.val.val (0 : Fin (S.order-1+1))) q) ⊤ S.measure *
      eLpNorm (actualWeakCurvatureNorm S hS u) 2
        (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let b := fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
    (u.val.val (0 : Fin (S.order-1+1))) q
  have hb : AEStronglyMeasurable b S.measure :=
    (actualRegularBand_contMDiff S hphi _ c).continuous.measurable.aestronglyMeasurable.smul
      (Lp.memLp (u.val.val (0 : Fin (S.order-1+1)))).aestronglyMeasurable
  have h := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (φ := fun q => ‖b q‖)
    (f := (actualBandRegion S (delta := delta) (phi := phi) c).indicator
      (actualWeakCurvatureNorm S hS u)) 2 hb.norm
  change eLpNorm (fun q => ‖b q‖ *
    (actualBandRegion S (delta := delta) (phi := phi) c).indicator
      (actualWeakCurvatureNorm S hS u) q) 2 S.measure ≤
    eLpNorm (fun q => ‖b q‖) ⊤ S.measure *
    eLpNorm ((actualBandRegion S (delta := delta) (phi := phi) c).indicator
      (actualWeakCurvatureNorm S hS u)) 2 S.measure at h
  rw [eLpNorm_norm _ hb,eLpNorm_indicator_eq_eLpNorm_restrict
    (actualBandRegion_measurable S hphi c)] at h
  simpa only [actualBandBianchiEnvelope_eq S hS hphi u c,Pi.smul_apply,smul_eq_mul,
    Pi.mul_apply,b] using h

include hS hphi in
theorem actualBandBianchiEnvelope_memLp_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) (hc : actualBandStart S hS hphi ≤ c) :
    MemLp (actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u c) 2 S.measure := by
  apply (actualBandBianchiEnvelope_eLpNorm_le S hS hphi hAbelian u c).trans_lt
  exact ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (actualBandConfiguration_top_ne_top S hS hphi u.val c hc))
    ((actualWeakCurvatureNorm_memLp_two S hS hAbelian u).restrict _).eLpNorm_lt_top

include hS hphi in
theorem actualBandBianchiEnvelope_norm_le
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) (hc : actualBandStart S hS hphi ≤ c) :
    (eLpNorm (actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u c) 2 S.measure).toReal ≤
      actualBandConfigurationSize S (delta := delta) (phi := phi) u.val c *
      (eLpNorm (actualWeakCurvatureNorm S hS u) 2
        (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c))).toReal := by
  have hnt := (actualBandBianchiEnvelope_memLp_two S hS hphi hAbelian u c hc).eLpNorm_ne_top
  have hright := ENNReal.mul_ne_top
    (actualBandConfiguration_top_ne_top S hS hphi u.val c hc)
    ((actualWeakCurvatureNorm_memLp_two S hS hAbelian u).restrict
      (actualBandRegion S (delta := delta) (phi := phi) c)).eLpNorm_ne_top
  have h := (ENNReal.toReal_le_toReal hnt hright).mpr
    (actualBandBianchiEnvelope_eLpNorm_le S hS hphi hAbelian u c)
  simpa only [actualBandConfigurationSize,ENNReal.toReal_mul] using h

include hS hphi in
/-- The L2 norms of the actual localized SAME aF envelopes are summable.
The next time-slice step uses the genuine bounded time length of each
band, rather than inferring L1_t L2_x from scalar spacetime L1. -/
theorem actualBandBianchiEnvelope_L2_norm_summable
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    Summable (fun n : ℕ => (eLpNorm
      (actualBandBianchiEnvelope S hS (delta := delta) (phi := phi) u
        (actualBandStart S hS hphi+n)) 2 S.measure).toReal) := by
  apply Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg)
    (fun n => actualBandBianchiEnvelope_norm_le S hS hphi hAbelian u _
      (le_add_of_nonneg_right (Nat.cast_nonneg n)))
    (actualBand_configuration_L2_product_summable S hS hphi u.val
      (actualWeakCurvatureNorm S hS u) (actualWeakCurvatureNorm_memLp_two S hS hAbelian u))

#print axioms actualBandBianchiEnvelope_memLp_two
#print axioms actualBandBianchiEnvelope_L2_norm_summable
end KnotHolonomy.ContractRevision20261029.ActualWeakEndBandForcing
end
