import KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketTail
import KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketContinuity
import KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction

/-!
SOURCE ONLY, not kernel checked in this session.

The fixed-background compact-interior part of the SAME bracket estimate.
The compact set lies in the ambient completion and may meet the surface.
Only the already proved actual lower-jet restriction is used; the
punctured ambient compact set is never declared compact. No cutoff of a
Sobolev jet is asserted to be a Sobolev jet.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261021.BracketLinearMap
open KnotHolonomy.ContractRevision20261021.ActualTensorCommutatorJets
open KnotHolonomy.ContractRevision20261029.ActualCanonicalCoverLinear
open KnotHolonomy.ContractRevision20261029.ActualLowerJetCompactRestriction
open KnotHolonomy.ContractRevision20261030.ActualBackgroundCoreJetBounds
open KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketTail

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

abbrev actualBracketCoreElement (p k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) : OriginalTensorSobolevModule S p k :=
  KnotHolonomy.ContractRevision20261021.ASDDomains.ofCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k b

/-- This is the actual whole compact middle. It is not a single moving slab. -/
def actualBracketInterior (N : ℕ) : Set (ASDGeometry.Complement S.completion) :=
  Subtype.val ⁻¹' {p : Completion.Ambient d | actualAttachedTime d p ≤ (N : ℝ)}

theorem actualBracketInterior_measurable (N : ℕ) :
    MeasurableSet (actualBracketInterior S N) := by
  have ht : Continuous (fun q : ASDGeometry.Complement S.completion =>
      actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  have hc : IsClosed (actualBracketInterior S N) := isClosed_le ht continuous_const
  exact hc.measurableSet

theorem actualBracketInterior_compl (N : ℕ) :
    (actualBracketInterior S N)ᶜ =
      KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails.actualConfigurationTail S N := by
  ext q
  simp only [actualBracketInterior,mem_compl_iff,mem_preimage,mem_setOf_eq,
    KnotHolonomy.ContractRevision20261029.ActualConfigurationJetTails.actualConfigurationTail,
    not_le]

include hS in
theorem actualBracketInterior_lowerJet_isCompact (k N : ℕ) :
    IsCompactOperator (actualLowerJetRestrict S 1 k (actualBracketInterior S N)) :=
  actualLowerJetRestrict_ambientCompact_isCompact S hS _
    (nativeAttachedTime_sublevel_isCompact d (N : ℝ)) 1 k

/-- The coefficient is the same original core jet in the same restricted
physical measure. Its L2 norm is bounded by the actual whole lower jet. -/
theorem actualLowerJetRestrict_core_coefficient_enorm_le (k : ℕ)
    (V : Set (ASDGeometry.Complement S.completion))
    (b : backgroundCore S (k+1)) (j : Fin (k+1)) :
    eLpNorm (backgroundCoreJet S b.val.val j.val) 2 (S.measure.restrict V) ≤
      ‖actualLowerJetRestrict S 1 k V
        (actualBracketCoreElement S 1 (k+1) b)‖ₑ := by
  let x := actualBracketCoreElement S 1 (k+1) b
  let r := actualLowerJetRestrict S 1 k V x
  have hc : (x.val j.castSucc : ASDGeometry.Complement S.completion → _) =ᵐ[S.measure]
      backgroundCoreJet S b.val.val j.val :=
    (b.val.property.2 j.castSucc).coeFn_toLp
  have heq : (r.ofLp j : ASDGeometry.Complement S.completion → _) =ᵐ[S.measure.restrict V]
      backgroundCoreJet S b.val.val j.val :=
    (actualLowerJetRestrict_ae S 1 k V x j).trans (hc.filter_mono ae_restrict_le)
  calc
    _ = ‖r.ofLp j‖ₑ := (eLpNorm_congr_ae heq).symm.trans (Lp.enorm_def _).symm
    _ ≤ ‖r‖ₑ := PiLp.enorm_apply_le _ j

include hS in
/-- Each actual bracket jet on a fixed ambient compact set is controlled
by the SAME compact lower-jet restriction. Only the background is fixed;
the estimate is uniform over every original higher-order source core. -/
theorem actualBackgroundCore_bracket_jet_interior_bound
    (k : ℕ) (a : backgroundCore S k)
    (C : Set (Completion.Ambient d)) (hC : IsCompact C) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin (k+1)) (b : backgroundCore S (k+1)),
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
        (fun _ => 1) (nativeTensorCommutator S.bundle a.val.val b.val.val) j.val) 2
        (S.measure.restrict (Subtype.val ⁻¹' C)) ≤
          ((2 : ℝ≥0∞)^(j.val+1)*ENNReal.ofReal B) *
            ‖actualLowerJetRestrict S 1 k (Subtype.val ⁻¹' C)
              (actualBracketCoreElement S 1 (k+1) b)‖ₑ := by
  classical
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hbound⟩ := actualBackgroundCore_allJet_ambientCompact_bound S hS k a C hC
  refine ⟨B,hB,?_⟩
  intro j b
  let V : Set (ASDGeometry.Complement S.completion) := Subtype.val ⁻¹' C
  have hVc : IsClosed V := hC.isClosed.preimage
    (continuous_subtype_val : Continuous
      (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d))
  have hV : MeasurableSet V := hVc.measurableSet
  let x := actualBracketCoreElement S 1 (k+1) b
  let M := ‖actualLowerJetRestrict S 1 k V x‖ₑ
  have hprod (i l : ℕ) (hil : i+l=j.val) :
      eLpNorm (fun q => ‖backgroundCoreJet S a.val.val i q‖ *
        ‖backgroundCoreJet S b.val.val l q‖) 2 (S.measure.restrict V) ≤ ENNReal.ofReal B*M := by
    let aa := backgroundCoreJet S a.val.val i
    let bb := backgroundCoreJet S b.val.val l
    have ha := ((a.val.property.2 ⟨i,by omega⟩).restrict V).aestronglyMeasurable
    have hb := ((b.val.property.2 ⟨l,by omega⟩).restrict V).aestronglyMeasurable
    have hm : AEStronglyMeasurable (fun q => ‖aa q‖*‖bb q‖) (S.measure.restrict V) :=
      ha.norm.mul hb.norm
    have hmono : eLpNorm (fun q => ‖aa q‖*‖bb q‖) 2 (S.measure.restrict V) ≤
        eLpNorm (B • (fun q => ‖bb q‖)) 2 (S.measure.restrict V) := by
      apply eLpNorm_mono_ae_real hm
      filter_upwards [ae_restrict_mem hV] with q hq
      simpa only [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
        mul_le_mul_of_nonneg_right (hbound ⟨i,by omega⟩ q hq) (norm_nonneg (bb q))
    calc
      _ ≤ eLpNorm (B • (fun q => ‖bb q‖)) 2 (S.measure.restrict V) := hmono
      _ = ENNReal.ofReal B * eLpNorm bb 2 (S.measure.restrict V) := by
        rw [eLpNorm_const_smul,eLpNorm_norm bb hb,Real.enorm_eq_ofReal hB]
      _ ≤ ENNReal.ofReal B * M := _root_.mul_le_mul_right
        (actualLowerJetRestrict_core_coefficient_enorm_le S k V b ⟨l,by omega⟩) _
  have h := actualTensorCommutator_allJet_eLpNorm_two_bound
    S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
    (S.measure.restrict V) j.val a.val.val b.val.val a.val.property.1 b.val.property.1
    (ENNReal.ofReal B*M) hprod
  simpa only [mul_assoc] using h

#print axioms actualBracketInterior_measurable
#print axioms actualBracketInterior_compl
#print axioms actualBracketInterior_lowerJet_isCompact
#print axioms actualLowerJetRestrict_core_coefficient_enorm_le
#print axioms actualBackgroundCore_bracket_jet_interior_bound
end KnotHolonomy.ContractRevision20261030.ActualBackgroundBracketInterior
end
