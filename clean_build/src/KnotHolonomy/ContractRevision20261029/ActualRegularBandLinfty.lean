import KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
import KnotHolonomy.ContractRevision20261021.CoreGlobalJetLinfty
import KnotHolonomy.ContractRevision20261021.CoreGraphSequence
import KnotHolonomy.ContractRevision20261021.CoreApproximation

/-! Localized Linfinity control for the original unweighted completion.
One actual smooth core sequence carries the quantitative band estimate
to the SAME original Lp coefficients. No smoothness of the completion,
new multiplier admission, or decay assumption is used. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualRegularBandLinfty
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021
open CoreGlobalJetLinfty CoreGraphSequence CoreApproximation
open KnotHolonomy.ContractRevision20261020.NativeLpVaryingBoundLimit
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualBand_norm_le_one (c : ℝ) (q : ASDGeometry.Complement S.completion) :
    ‖actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q‖ ≤ 1 := by
  rw [actualRegularBand,Real.norm_eq_abs,abs_of_nonneg (ContDiffBump.nonneg _)]
  exact ContDiffBump.le_one _

theorem actualBandTensor_zero_coefficient (p : ℕ) (c : ℝ)
    (b : ASDAdjoint.CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualBandTensor S (delta := delta) (phi := phi) c b) 0 =
    fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b 0 q := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference
    S.nativeAdjoint]
  funext q
  rw [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric S.reference
    S.nativeAdjoint]
  change KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q • b) q = _
  exact congrFun (TensorReconstruction.weightedTensor_smul ASDAdjoint.AdjointModel
    S.metricData.metric KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q) b) q

include hS hphi in
/-- A single Linfinity constant works for the actual band at every
outward shift and every original smooth input. -/
theorem actualBand_core_Linfty_bound (p k : ℕ) (hk : 2 < k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ c : ℝ, actualBandStart S hS hphi ≤ c →
      ∀ b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
          b.val.val 0 q) ⊤ S.measure ≤ C *
        ∑ l : Fin (k+1), eLpNorm
          (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
            b.val.val l.val) 2
          (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨L,hL,hbound⟩ := originalCoreJet_global_Linfty_norm_bound S hS p k 0 hk
  refine ⟨L*15*‖actualBandFiniteBound S hS hphi k‖ₑ,by finiteness,?_⟩
  intro c hc b
  let bc := actualBandCore S hS hphi p k c hc b
  have hb := hbound bc
  have h0 := actualBand_coreJet_restricted_L2_bound S hS hphi p k 0 (by omega) c hc b
  have h1 := actualBand_coreJet_restricted_L2_bound S hS hphi p k 1 (by omega) c hc b
  have h2 := actualBand_coreJet_restricted_L2_bound S hS hphi p k 2 (by omega) c hc b
  have h3 := actualBand_coreJet_restricted_L2_bound S hS hphi p k 3 (by omega) c hc b
  rw [actualBandCore_value,actualBandTensor_zero_coefficient] at hb
  apply hb.trans
  have hs := add_le_add (add_le_add (add_le_add h0 h1) h2) h3
  calc
    _ ≤ L * ((2^0*‖actualBandFiniteBound S hS hphi k‖ₑ +
        2^1*‖actualBandFiniteBound S hS hphi k‖ₑ +
        2^2*‖actualBandFiniteBound S hS hphi k‖ₑ +
        2^3*‖actualBandFiniteBound S hS hphi k‖ₑ) *
        ∑ l : Fin (k+1), eLpNorm
          (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
            KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
            b.val.val l.val) 2
          (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c))) := by
      apply _root_.mul_le_mul_right
      simpa only [add_mul,actualBandTensor_zero_coefficient,Nat.zero_add] using hs
    _ = _ := by ring

include hS hphi in
/-- The actual original completed coefficients satisfy the SAME
quantitative localized bound, by one original full-jet core sequence. -/
theorem actualBand_sobolev_Linfty_bound (p k : ℕ) (hk : 2 < k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ c : ℝ, actualBandStart S hS hphi ≤ c →
      ∀ a : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k,
      eLpNorm (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1))) q) ⊤ S.measure ≤ C *
        ∑ l : Fin (k+1), eLpNorm (a.val l : ASDGeometry.Complement S.completion → _)
          2 (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  obtain ⟨C,hC,hbound⟩ := actualBand_core_Linfty_bound S hS hphi p k hk
  refine ⟨C,hC,?_⟩
  intro c hc a
  obtain ⟨b,hconv⟩ := sobolev_core_sequence S p k a
  let R := actualBandRegion S (delta := delta) (phi := phi) c
  let ψ := actualRegularBand S (phi := phi) (max (delta false) (delta true)) c
  let J (n l : ℕ) := KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
    ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
    (b n).val.val l
  have hψ : AEStronglyMeasurable ψ S.measure :=
    (actualRegularBand_contMDiff S hphi _ c).continuous.measurable.aestronglyMeasurable
  have hj (i : Fin (k+1)) := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint p k b a.val hconv i
  have hnorm (i : Fin (k+1)) : Tendsto (fun n => eLpNorm (J n i.val) 2 (S.measure.restrict R))
      atTop (𝓝 (eLpNorm (a.val i : ASDGeometry.Complement S.completion → _) 2
        (S.measure.restrict R))) := by
    have hrestrict : Tendsto (fun n => eLpNorm
        (J n i.val - (a.val i : ASDGeometry.Complement S.completion → _))
        2 (S.measure.restrict R)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hj i)
        (fun _ => bot_le)
      exact fun n => eLpNorm_mono_measure _ Measure.restrict_le_self
    have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => J n i.val)
      (fun n => ((b n).val.property.2 i).restrict R)
      (a.val i : ASDGeometry.Complement S.completion → _) ((Lp.memLp (a.val i)).restrict R)).mpr
      hrestrict
    have he := (ENNReal.continuous_ofReal.tendsto _).comp hLp.norm
    simpa only [Function.comp_def,ofReal_norm,Lp.enorm_toLp] using he
  have hz : Tendsto (fun n => eLpNorm
      ((fun q => ψ q • J n 0 q) - (fun q => ψ q • (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1))) q)) 2 S.measure)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hj ⟨0,Nat.zero_lt_succ k⟩)
      (fun _ => bot_le)
    intro n
    apply eLpNorm_mono_ae
      ((hψ.smul ((b n).val.property.2 ⟨0,Nat.zero_lt_succ k⟩).aestronglyMeasurable).sub
        (hψ.smul (Lp.memLp (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1)))).aestronglyMeasurable))
    apply Eventually.of_forall
    intro q
    change ‖ψ q • J n 0 q - ψ q • (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1))) q‖ ≤ ‖J n 0 q - (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1))) q‖
    rw [← smul_sub,norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (actualBand_norm_le_one S c q)
  apply nativeLp_bound_of_tendstoInMeasure S.measure ⊤
    (fun n q => ψ q • J n 0 q) (fun q => ψ q • (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1))) q)
    (fun n => hψ.smul ((b n).val.property.2 ⟨0,Nat.zero_lt_succ k⟩).aestronglyMeasurable)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hz)
    (fun n => C * ∑ i : Fin (k+1), eLpNorm (J n i.val) 2 (S.measure.restrict R))
    (C * ∑ i : Fin (k+1), eLpNorm (a.val i : ASDGeometry.Complement S.completion → _)
      2 (S.measure.restrict R))
  · exact ENNReal.Tendsto.const_mul (tendsto_finset_sum _ (fun i _ => hnorm i)) (Or.inr hC.ne)
  · exact fun n => hbound c hc (b n)

#print axioms actualBand_core_Linfty_bound
#print axioms actualBand_sobolev_Linfty_bound

end KnotHolonomy.ContractRevision20261029.ActualRegularBandLinfty
end
