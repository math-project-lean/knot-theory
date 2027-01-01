import KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorRegularity
import KnotHolonomy.ContractRevision20261021.ScalarAdjointTensorAllJets
import KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
import KnotHolonomy.ContractRevision20261021.CoreJetNormBounds
import KnotHolonomy.ContractRevision20261021.CoreFiniteJetNorm
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeibnizLp

/-!
SOURCE ONLY. Actual lambda=d(log(phi)) times an actual adjoint one-form is
admitted to the SAME revised rank-two orbifold core, with a finite whole-jet
bound independent of that one-form. The bound is allowed to depend on the
GIVEN regular phi and finite order. No common bound over all profiles is
claimed. Output measurability is derived from its genuine smoothness.

Only the normalized actual lambda jets enter the global estimate. The
product and the adjoint factor carry one identical weight (here 1); the
scalar factor is unweighted. Neither log(phi) nor phi inverse is used as
a globally bounded multiplier. This is the rank-two core supply for the
lower-order conjugation term; completion, trace/self-dual contraction,
compactness, Fredholmness and index comparison remain separate proofs.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold ENNReal BigOperators

namespace KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorMultiplier
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeFiniteJetNorm
open ScalarNativeJets ScalarMetricCoordinates RegularWeightLogJetBounds
open ScalarAdjointTensorLeibniz ScalarAdjointTensorAllJets
open ActualWeightLogTensorRegularity ActualRawMetricAdmission CoreJetNormBounds

private theorem boundedScalar_normProduct_L2 {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] (mu : Measure X) (a : X → ℝ) (b : X → Y)
    (ha : AEStronglyMeasurable a mu) (hb : AEStronglyMeasurable b mu)
    (B : ℝ) (hB : 0 ≤ B) (ha0 : ∀ x, 0 ≤ a x) (haB : ∀ x, a x ≤ B) :
    eLpNorm (fun x => a x * ‖b x‖) 2 mu ≤ ‖B‖ₑ * eLpNorm b 2 mu := by
  have hmeas := ha.mul hb.norm
  calc
    _ ≤ eLpNorm (B • (fun x => ‖b x‖)) 2 mu := by
      apply eLpNorm_mono_ae_real hmeas
      apply Eventually.of_forall
      intro x
      change ‖a x * ‖b x‖‖ ≤ B * ‖b x‖
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ha0 x) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (haB x) (norm_nonneg _)
    _ = ‖B‖ₑ * eLpNorm b 2 mu := by
      rw [eLpNorm_const_smul,eLpNorm_norm b hb]

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)
  {reducible : Bool → Prop} {delta : Bool → ℝ}
  {phi : ASDGeometry.Complement S.completion → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta phi)

local instance actualWeightLogMultiplierMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- This is scalar norm continuity of SAME genuine native jets, not an
old/new vector eLp identity. -/
theorem actualWeightLogCovector_jetNorm_continuous (j : ℕ) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    Continuous (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ℝ S.metricData.metric scalarConnection scalarBasis (fun _ => 1)
        (actualWeightLogCovector S hphi) j q‖) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have heq : (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ℝ S.metricData.metric scalarConnection scalarBasis (fun _ => 1)
        (actualWeightLogCovector S hphi) j q‖) =
      scalarJetNorm S.metricData.metric (fun q => Real.log (phi q))
        (actualRegularWeight_log_contMDiff S hphi) (j+1) := by
    funext q
    exact actualWeightLogCovector_jet_norm S hphi j q
  rw [heq]
  exact scalarJetNorm_continuous S.metricData.metric _
    (actualRegularWeight_log_contMDiff S hphi) (j+1)

variable (hS : S.GeometryConditions)

include hS in
/-- One finite constant before every actual input core tensor. Every term
of the exact derivative allocation uses i+l=j, never extra derivatives. -/
theorem actualWeightLogTensorProduct_coreJet_L2_bound
    (k j : ℕ) (hj : j ≤ k) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k,
      eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (actualWeightLogTensorProduct S hphi b.val.val) j) 2 S.measure ≤
      C * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
  obtain ⟨B,hB,hbound⟩ :=
    actualRegularWeight_logCovector_finiteOrder_uniform_bound S hphi hS k
  refine ⟨(2 : ℝ≥0∞)^j * ‖B‖ₑ,by finiteness,?_⟩
  intro b
  let A : ℕ → ASDGeometry.Complement S.completion → ℝ := fun i q =>
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ℝ S.metricData.metric scalarConnection scalarBasis (fun _ => 1)
      (actualWeightLogCovector S hphi) i q‖
  let N : ℕ → ASDGeometry.Complement S.completion → ℝ := fun l q =>
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      b.val.val l q‖
  let Jb := KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 k b
  have hproducts : ∀ i l : ℕ, i+l=j →
      eLpNorm (fun q => A i q * N l q) 2 S.measure ≤ ‖B‖ₑ * ‖Jb‖ₑ := by
    intro i l hil
    have hl : l < k+1 := by omega
    have hbl := b.val.property.2 (⟨l,hl⟩ : Fin (k+1))
    have hA : AEStronglyMeasurable (A i) S.measure :=
      (actualWeightLogCovector_jetNorm_continuous S hphi i).measurable.aestronglyMeasurable
    have hp := boundedScalar_normProduct_L2 S.measure (A i)
      (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        b.val.val l) hA hbl.aestronglyMeasurable B hB
      (fun q => norm_nonneg _) (hbound i (by omega))
    exact hp.trans (_root_.mul_le_mul_right
      (originalCoreJet_L2_le_jet_norm S 1 k ⟨l,hl⟩ b) ‖B‖ₑ)
  have hmeas := (rawAdjoint_unweightedJet_measurable S 2
    (actualWeightLogTensorProduct S hphi b.val.val)
    (actualWeightLogTensorProduct_smooth S hphi b.val.val b.val.property.1) j).aestronglyMeasurable
      (μ := S.measure)
  calc
    _ ≤ eLpNorm (fun q => nativeLeibnizConvolution j
        (fun i => A i q) (fun l => N l q)) 2 S.measure := by
      apply eLpNorm_mono_ae_real hmeas
      exact Eventually.of_forall (fun q =>
        nativeScalarAdjointTensorProduct_allJet_norm_bound
          S.bundle S.adjoint S.metricData.metric S.reference S.nativeAdjoint
          j (actualWeightLogCovector S hphi) b.val.val
          (actualWeightLogCovector_smooth S hphi) b.val.property.1 (fun _ => 1) q)
    _ ≤ (2 : ℝ≥0∞)^j * (‖B‖ₑ * ‖Jb‖ₑ) :=
      nativeLeibnizConvolution_eLpNorm_two_bound S.measure j A N
        (‖B‖ₑ * ‖Jb‖ₑ) hproducts
    _ = _ := by rw [mul_assoc]

/-- Actual input and output use the SAME original geometry, measure,
reference connection, and revised coefficient convention. -/
def actualWeightLogTensorCore (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 k := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  refine ⟨⟨actualWeightLogTensorProduct S hphi b.val.val,
    actualWeightLogTensorProduct_smooth S hphi b.val.val b.val.property.1,?_⟩,
    actualWeightLogTensorProduct_orbifold S hphi hS b.val.val b.val.property.1 b.property⟩
  intro j
  obtain ⟨C,hC,hbound⟩ :=
    actualWeightLogTensorProduct_coreJet_L2_bound S hphi hS k j.val (by omega)
  exact (hbound b).trans_lt (ENNReal.mul_lt_top hC (by finiteness))

theorem actualWeightLogTensorCore_value (k : ℕ)
    (b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
      S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 k) :
    (actualWeightLogTensorCore S hphi hS k b).val.val =
      actualWeightLogTensorProduct S hphi b.val.val := rfl

/-- The literal whole Hilbert jet product has a bound uniform in b.
This is a core estimate; extension to the closure is not asserted here. -/
theorem actualWeightLogTensorCore_jetMap_bound (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ b : KnotHolonomy.ContractRevision20261021.ASDDomains.OrbifoldCore
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k,
      ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 k
        (actualWeightLogTensorCore S hphi hS k b)‖ₑ ≤
      C * ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
        S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 k b‖ₑ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  classical
  choose C hC hbound using (fun j : Fin (k+1) =>
    actualWeightLogTensorProduct_coreJet_L2_bound S hphi hS k j.val (by omega))
  refine ⟨∑ j, C j,ENNReal.sum_lt_top.mpr (fun j _ => hC j),?_⟩
  intro b
  calc
    _ ≤ ∑ j : Fin (k+1),
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 2 k
          (actualWeightLogTensorCore S hphi hS k b) j‖ₑ := nativeFiniteJet_enorm_le_sum _
    _ ≤ ∑ j : Fin (k+1), C j *
        ‖KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
          S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 k b‖ₑ := by
      apply Finset.sum_le_sum
      intro j _
      exact (Lp.enorm_toLp
        ((actualWeightLogTensorCore S hphi hS k b).val.property.2 j)).le.trans (hbound j b)
    _ = _ := by rw [Finset.sum_mul]

#print axioms actualWeightLogCovector_jetNorm_continuous
#print axioms actualWeightLogTensorProduct_coreJet_L2_bound
#print axioms actualWeightLogTensorCore
#print axioms actualWeightLogTensorCore_value
#print axioms actualWeightLogTensorCore_jetMap_bound
end KnotHolonomy.ContractRevision20261021.ActualWeightLogTensorMultiplier
