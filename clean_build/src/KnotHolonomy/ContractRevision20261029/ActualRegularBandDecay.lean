import KnotHolonomy.ContractRevision20261029.ActualRegularBandLinfty
import KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The actual bands leave every bounded-time region, and their
Linfinity localization of the SAME unweighted completion tends to zero.
The proof uses finite original L2 jet energy, not exponential weighting
of the background or an additional end-decay hypothesis. -/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualRegularBandDecay
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021
open ScalarNativeJets ScalarJetAlgebra RegularWeightLogJetBounds AmbientScalarCompactBounds
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCore
open KnotHolonomy.ContractRevision20261029.ActualRegularBandLinfty
open KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

include hS hphi in
/-- The SAME original attached-time tail contains every sufficiently
outward band. Compactness is used in the ambient completion including
the divisor, and its bound is supplied by the genuine scalar lift. -/
theorem actualBandRegion_eventually_subset_tail (n : ℕ) :
    ∀ᶠ c : ℝ in atTop,
      actualBandRegion S (delta := delta) (phi := phi) c ⊆ actualConfigurationTail S n := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  obtain ⟨B,hB,hbound⟩ := actualOrbifoldScalar_ambientCompact_allOrders_bound S hS
    (fun q => Real.log (phi q)) (actualRegularWeight_log_orbifoldScalar S hphi)
    {p : Completion.Ambient d | actualAttachedTime d p ≤ n}
    (nativeAttachedTime_sublevel_isCompact d n)
    (actualRegularWeight_log_contMDiff S hphi) 0
  have hM : 0 ≤ max (delta false) (delta true) :=
    (hphi.1.2.2.1 false trivial).le.trans (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (B+1)] with c hc
  intro q hq
  have hhi := (bandBump_support_bounds (max (delta false) (delta true)) _ hq).2
  change (n : ℝ) < actualAttachedTime d q.val
  by_contra hnot
  have hbq : |Real.log (phi q)| ≤ B := by
    simpa only [scalarJetNorm_zero] using hbound q (le_of_not_gt hnot)
  have hlo := (abs_le.mp hbq).1
  linarith

private theorem actualTail_L2_tendsto_zero {Y : Type*} [NormedAddCommGroup Y]
    (f : ASDGeometry.Complement S.completion → Y) (hf : MemLp f 2 S.measure) :
    Tendsto (fun n : ℕ => eLpNorm f 2 (S.measure.restrict (actualConfigurationTail S n)))
      atTop (𝓝 0) := by
  have ht : Continuous (fun q : ASDGeometry.Complement S.completion =>
      actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  have hm : ∀ n, MeasurableSet (actualConfigurationTail S n) :=
    fun n => ht.borel_measurable measurableSet_Ioi
  have hanti : Antitone (actualConfigurationTail S) := by
    intro n m hnm q hq
    exact lt_of_le_of_lt (show (n : ℝ) ≤ m by exact_mod_cast hnm) hq
  have hempty : (⋂ n : ℕ, actualConfigurationTail S n) = ∅ := by
    ext q
    simp only [mem_iInter,actualConfigurationTail,mem_setOf_eq,mem_empty_iff_false,iff_false]
    intro hq
    obtain ⟨n,hn⟩ := exists_nat_gt (actualAttachedTime d q.val)
    exact (not_lt_of_ge hn.le) (hq n)
  have hi : Integrable (fun q => ‖f q‖^2) S.measure :=
    hf.integrable_norm_pow (by norm_num)
  have hh := tendsto_setIntegral_of_antitone hm hanti
    (show ∃ n : ℕ, IntegrableOn (fun q => ‖f q‖^2) (actualConfigurationTail S n) S.measure
      from ⟨0,hi.integrableOn⟩)
  have hz : Tendsto (fun n => ∫ q in actualConfigurationTail S n, ‖f q‖^2 ∂S.measure)
      atTop (𝓝 0) := by simpa only [hempty,setIntegral_empty] using hh
  have hp := hz.rpow_const_nhds_zero (by norm_num : 0 < (2 : ℝ)⁻¹)
  have he := (ENNReal.continuous_ofReal.tendsto 0).comp hp
  have heq (n : ℕ) : eLpNorm f 2 (S.measure.restrict (actualConfigurationTail S n)) =
      ENNReal.ofReal ((∫ q in actualConfigurationTail S n, ‖f q‖^2 ∂S.measure) ^ (2 : ℝ)⁻¹) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (hf.restrict (actualConfigurationTail S n)).eLpNorm_eq_integral_rpow_norm
        (by norm_num) (by norm_num)
  simpa only [Function.comp_def,ENNReal.ofReal_zero,← heq] using he

include hS hphi in
theorem actualBand_restrict_L2_tendsto_zero {Y : Type*} [NormedAddCommGroup Y]
    (f : ASDGeometry.Complement S.completion → Y) (hf : MemLp f 2 S.measure) :
    Tendsto (fun c : ℝ => eLpNorm f 2
      (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)))
      atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro eps heps
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp (actualTail_L2_tendsto_zero S f hf) eps heps)
  filter_upwards [actualBandRegion_eventually_subset_tail S hS hphi n] with c hc
  exact (eLpNorm_mono_measure f (S.measure.restrict_mono_set hc)).trans (hn n le_rfl)

include hS hphi in
/-- Every original unweighted completed tensor with the original three
derivatives has vanishing localized essential sup on these exact bands.
All source, measure, profile and coefficient choices remain literal. -/
theorem actualBand_sobolev_Linfty_tendsto_zero (p k : ℕ) (hk : 2 < k)
    (a : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) :
    Tendsto (fun c : ℝ => eLpNorm
      (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        (a.val (⟨0,Nat.zero_lt_succ k⟩ : Fin (k+1))) q) ⊤ S.measure) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := actualBand_sobolev_Linfty_bound S hS hphi p k hk
  have hs : Tendsto (fun c : ℝ => ∑ i : Fin (k+1),
      eLpNorm (a.val i : ASDGeometry.Complement S.completion → _) 2
        (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ
      (fun i _ => actualBand_restrict_L2_tendsto_zero S hS hphi
        (a.val i : ASDGeometry.Complement S.completion → _) (Lp.memLp (a.val i)))
  have hh : Tendsto (fun c : ℝ => C * ∑ i : Fin (k+1),
      eLpNorm (a.val i : ASDGeometry.Complement S.completion → _) 2
        (S.measure.restrict (actualBandRegion S (delta := delta) (phi := phi) c)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hs (Or.inr hC.ne)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [eventually_ge_atTop (actualBandStart S hS hphi)] with c hc
  exact hbound c hc a

include hS hphi in
/-- The original configuration has order m-1≥3. It is still weight=1. -/
theorem actualBand_configuration_Linfty_tendsto_zero
    (a : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Configuration S) :
    Tendsto (fun c : ℝ => eLpNorm
      (fun q => actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        (a.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q)
      ⊤ S.measure) atTop (𝓝 0) := by
  exact actualBand_sobolev_Linfty_tendsto_zero S hS hphi 1 (S.order-1)
    (by have := hS.order_admissible; omega) a

#print axioms actualBandRegion_eventually_subset_tail
#print axioms actualBand_sobolev_Linfty_tendsto_zero
#print axioms actualBand_configuration_Linfty_tendsto_zero

end KnotHolonomy.ContractRevision20261029.ActualRegularBandDecay
end
