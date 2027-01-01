import KnotHolonomy.ContractRevision20261029.ActualRegularBandDecay
import KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
import KnotHolonomy.ContractRevision20261021.ActualConjugatedFirstTensorMap

/-! First actual Solution-specific perturbation on the original end.

The tail location is chosen from the same original unweighted solution,
before every physical representative of that solution and every variation.
Only a countable family of actual band plateaux is used to obtain one a.e.
tail bound. No uncountable family of exceptional sets is intersected.
The admitted Regular profile is retained, including its full-axis lift and
literal positive exponential rates on both ends.

SOURCE_ONLY until a matching kernel-on receipt exists. This file supplies
the small actual background bracket needed for an end lower estimate; it
does not claim the missing arbitrary-variation time equation, global slab
estimate, actual adjoint identification, Fredholmness, or index formula.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualSolutionTailPerturbation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus PositiveWeightSupply NativeEndReferenceCalculus
open NativeEndParameterGeometry NativeEndTranslation NativeEndPhysicalInverse
open NativeEndTranslationGeometry NativeEndTranslationSlabs
open KnotHolonomy.ContractRevision20261021.ActualNativeGraphCoefficientBound
open KnotHolonomy.ContractRevision20261021.BracketGraphTerm
open KnotHolonomy.ContractRevision20261029.ActualRegularBandCutoff
open KnotHolonomy.ContractRevision20261029.ActualRegularBandDecay

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  {delta : Bool → ℝ} {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta phi)

local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- Every original representative is the same ORIGINAL zero jet a.e.;
no preferred representative or weighted background is substituted. -/
theorem actualSolution_representative_zeroJet_ae
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (a : ASDAdjoint.CovariantTensor S.bundle 1)
    (ha : KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference S.nativeAdjoint S.order u.val a) :
    KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
      S.bundle S.adjoint S.metricData.metric a =ᵐ[S.measure]
        (u.val.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  filter_upwards [ha] with q hq
  change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
      S.bundle S.adjoint S.metricData.metric a q =
    (1 : ℝ) • (u.val.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q at hq
  simpa only [one_smul] using hq

include hS hphi in
/-- The actual moving band is small uniformly over the representatives
of this exact solution; its position is selected before the representative. -/
theorem exists_actualSolutionBand_small
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ R : ℝ, ∀ c : ℝ, R ≤ c →
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u.val a →
        ∀ᵐ q ∂S.measure,
          ‖actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
            KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
              S.bundle S.adjoint S.metricData.metric a q‖ ≤ eta := by
  have ht := actualBand_configuration_Linfty_tendsto_zero S hS hphi u.val
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (ENNReal.tendsto_nhds_zero.mp ht (ENNReal.ofReal eta)
      (ENNReal.ofReal_pos.mpr heta))
  refine ⟨R,?_⟩
  intro c hc a ha
  let f := fun q =>
    actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
      KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric a q
  have heq : f =ᵐ[S.measure] (fun q =>
      actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q •
        (u.val.val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q) := by
    filter_upwards [actualSolution_representative_zeroJet_ae S u a ha] with q hq
    exact congrArg (fun v =>
      actualRegularBand S (phi := phi) (max (delta false) (delta true)) c q • v) hq
  have hb : eLpNorm f ⊤ S.measure ≤ ENNReal.ofReal eta := by
    rw [eLpNorm_congr_ae heq]
    exact hR c hc
  have hm : MemLp f ⊤ S.measure := hb.trans_lt ENNReal.ofReal_lt_top
  have he := ae_le_eLpNormEssSup (f := f) (μ := S.measure)
  rw [← eLpNorm_exponent_top hm.aestronglyMeasurable] at he
  filter_upwards [he] with q hq
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hq.trans hb)
  simpa only [toReal_enorm,ENNReal.toReal_ofReal heta.le] using hr

include hS hphi in
/-- Countably many integer-centred band plateaux cover the full profile
tail. This is one a.e. conclusion for each physical representative. -/
theorem exists_actualSolutionProfileTail_small
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ B : ℝ, ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
      KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint S.order u.val a →
      ∀ᵐ q ∂S.measure, B ≤ -Real.log (phi q) →
        ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
          S.bundle S.adjoint S.metricData.metric a q‖ ≤ eta := by
  obtain ⟨R,hR⟩ := exists_actualSolutionBand_small S hS hphi u eta heta
  let M : ℝ := max (delta false) (delta true)
  refine ⟨R + M + 3,?_⟩
  intro a ha
  have hall : ∀ᵐ q ∂S.measure, ∀ n : ℤ, R ≤ (n : ℝ) →
      ‖actualRegularBand S (phi := phi) M (n : ℝ) q •
        KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
          S.bundle S.adjoint S.metricData.metric a q‖ ≤ eta := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : R ≤ (n : ℝ)
    · exact (hR (n : ℝ) hn a ha).mono (fun q hq _ => hq)
    · exact Eventually.of_forall (fun _ h => (hn h).elim)
  filter_upwards [hall] with q hq
  intro htail
  let x : ℝ := -Real.log (phi q) - M - 2
  let n : ℤ := ⌊x + 1/2⌋
  have hnlo : x + 1/2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hnhi : (n : ℝ) ≤ x + 1/2 := Int.floor_le _
  have hnR : R ≤ (n : ℝ) := by dsimp only [x] at hnlo; linarith
  have hplateau : actualRegularBand S (phi := phi) M (n : ℝ) q = 1 := by
    apply (bandBump M).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq]
    change |Real.log (phi q) + (n : ℝ) - (-M-2)| ≤ 1/2
    apply abs_le.mpr
    constructor <;> dsimp only [x] at hnlo hnhi <;> linarith
  simpa only [hplateau,one_smul] using hq n hnR

include hS hphi in
/-- The same bound holds beyond one ORIGINAL attached-time slab. The
exact admitted tail profile converts the level bound on both ends. -/
theorem exists_actualSolutionTimeTail_small
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ R : ℝ, 2 < R ∧
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u.val a →
        ∀ᵐ q ∂S.measure, R ≤ actualAttachedTime d q.val →
          ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
            S.bundle S.adjoint S.metricData.metric a q‖ ≤ eta := by
  obtain ⟨B,hB⟩ := exists_actualSolutionProfileTail_small S hS hphi u eta heta
  let R : ℝ := max 3 (max (B / delta false) (B / delta true))
  have hR : 2 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hside (side : Bool) : B / delta side ≤ R := by
    cases side
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hR,?_⟩
  intro a ha
  filter_upwards [hB a ha] with q hq
  intro htail
  apply hq
  rcases nativeComplement_middle_or_exact_tail S.completion q with hm |
    ⟨side,p,ht,hp,heq⟩
  · linarith
  · have htime : actualAttachedTime d q.val = p.2.val := by
      rw [heq]
      exact actualAttachedTime_openEnd_all d side p
    have hlog : Real.log (phi q) = -(delta side) * actualAttachedTime d q.val := by
      rw [htime,heq,hphi.1.2.2.2 side p ht hp]
      simp only [ite_true,Real.log_exp]
    have hd : 0 < delta side := hphi.1.2.2.1 side trivial
    have hb := (div_le_iff₀ hd).mp ((hside side).trans htail)
    rw [hlog]
    nlinarith

include hS hphi in
/-- The actual first-tensor background term is uniformly small on that
same physical time tail, for every representative and every variation.
This is the literal mixed commutator already used by the original graph. -/
theorem exists_actualSolutionTimeTail_mixedCommutator_small
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ R : ℝ, 2 < R ∧
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u.val a →
        ∀ᵐ q ∂S.measure, R ≤ actualAttachedTime d q.val →
          ∀ b : ASDAdjoint.CovariantTensor S.bundle 1,
            ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
              S.bundle S.adjoint S.metricData.metric (nativeMixedCommutatorTensor S.bundle a b) q‖ ≤
            eta * ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
              S.bundle S.adjoint S.metricData.metric b q‖ := by
  obtain ⟨R,hR,hsmall⟩ := exists_actualSolutionTimeTail_small S hS hphi u (eta/2)
    (div_pos heta (by norm_num))
  refine ⟨R,hR,?_⟩
  intro a ha
  filter_upwards [hsmall a ha] with q hq
  intro htail b
  have hsq := nativeMixedCommutatorTensor_coefficient_sq_bound
    S.bundle S.adjoint S.metricData.metric a b q
  rw [← nativeTensorCoefficient_norm_eq_original S.bundle S.adjoint S.metricData.metric
      (nativeMixedCommutatorTensor S.bundle a b) q,
    ← nativeTensorCoefficient_norm_eq_original S.bundle S.adjoint S.metricData.metric a q,
    ← nativeTensorCoefficient_norm_eq_original S.bundle S.adjoint S.metricData.metric b q] at hsq
  have hb : ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric (nativeMixedCommutatorTensor S.bundle a b) q‖ ≤
      2 * ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric a q‖ *
      ‖KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric b q‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith
  have haSmall := hq htail
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

include hS hphi in
/-- Exact L2 perturbation for every ORIGINAL core variation on this tail.
Measurability of the literal bracket is obtained from its already proved
completed physical realization, not added as a premise. The cutoff only
specifies which actual tail variation is being estimated. -/
theorem exists_actualSolutionTimeTail_coreBracket_L2_small
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ R : ℝ, 2 < R ∧
      ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1),
        KnotHolonomy.ContractRevision20261021.ASDLinearization.RepresentsBackground
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order u.val a →
        ∀ (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.InputCore
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference S.nativeAdjoint S.order)
          (chi : ASDGeometry.Complement S.completion → ℝ),
          AEStronglyMeasurable chi S.measure →
          (∀ q, chi q ≠ 0 → R ≤ actualAttachedTime d q.val) →
          eLpNorm (fun q => chi q •
            KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
              S.bundle S.adjoint S.metricData.metric
                (nativeMixedCommutatorTensor S.bundle a b.val.val) q) 2 S.measure ≤
          ENNReal.ofReal eta * eLpNorm (fun q => chi q •
            KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
              S.bundle S.adjoint S.metricData.metric b.val.val q) 2 S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨R,hR,hsmall⟩ := exists_actualSolutionTimeTail_mixedCommutator_small
    S hS hphi u eta heta
  obtain ⟨CB,hCB,hB⟩ := originalBackgroundBracket_nativeTerm S hS
  refine ⟨R,hR,?_⟩
  intro a ha b chi hchi hsupport
  obtain ⟨LB,hLB,hLBn⟩ := hB u.val a ha
  let v := KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 S.order b
  have hp := (hLB b).1
  have heq : KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
      S.bundle S.adjoint S.metricData.metric (nativeMixedCommutatorTensor S.bundle a b.val.val)
        =ᵐ[S.measure]
      ((LB v).val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) := by
    filter_upwards [hp] with q hq
    change KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric (nativeMixedCommutatorTensor S.bundle a b.val.val) q =
      (1 : ℝ) • ((LB v).val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1))) q at hq
    simpa only [one_smul] using hq
  have hm : AEStronglyMeasurable
      (KnotHolonomy.ContractRevision20261021.CoreGraphSequence.nativeTensorCoefficient
        S.bundle S.adjoint S.metricData.metric (nativeMixedCommutatorTensor S.bundle a b.val.val))
      S.measure :=
    (Lp.memLp ((LB v).val (⟨0,Nat.zero_lt_succ (S.order-1)⟩ : Fin (S.order-1+1)))).aestronglyMeasurable.congr
      heq.symm
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hchi.smul hm) _ 2
  filter_upwards [hsmall a ha] with q hq
  by_cases hz : chi q = 0
  · simp only [Pi.smul_apply',hz,zero_smul,norm_zero,mul_zero,le_refl]
  · have hh := mul_le_mul_of_nonneg_left
      (hq (hsupport q hz) b.val.val) (norm_nonneg (chi q))
    simpa only [Pi.smul_apply',norm_smul,mul_left_comm,mul_assoc] using hh

#print axioms actualSolution_representative_zeroJet_ae
#print axioms exists_actualSolutionBand_small
#print axioms exists_actualSolutionProfileTail_small
#print axioms exists_actualSolutionTimeTail_small
#print axioms exists_actualSolutionTimeTail_mixedCommutator_small
#print axioms exists_actualSolutionTimeTail_coreBracket_L2_small
end KnotHolonomy.ContractRevision20261030.ActualSolutionTailPerturbation
end
