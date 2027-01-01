import I13OriginalGlobalPhysicalReadback
import I13OriginalFiniteGlobalReadback
import I13OriginalGlobalConjugation
import KnotHolonomy.P002I02.OriginalActualQuotients

/-! Substantive applications on the original physical setup. The connection,
metric and measure below are constructed from the same S and hS; they are not
independent symbolic parameters. Atlas laws and calibrated tensor/Hodge data
remain exactly the same-carrier external geometry inputs of I01/I03.

The global path completes the original global I02 null quotient with I03's
completion constructor. Finite-cutoff I03 and whole noncompact completions
are never identified; their exact common local pairing field is read in
I13OriginalFiniteGlobalReadback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.P007I13.OriginalPhysicalApplications
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P002I02
open NativeFiniteJets NativeSobolevCompletion NativeExteriorJets NativePositiveWeights
open OriginalActualQuotients
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace
variable (L : NativeAtlasLaws (originalNativeAtlas S))
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 1)
variable (R0 : NativeOrderedTensorData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 0)
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 2)
variable (R2 : NativeOrderedTensorData (originalNativeAtlas S)
  (OriginalNativeColour S) (originalNativeAdjoint S) 2)
variable (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))

local notation "C" => originalNativeConnection S hS
local notation "g" => originalNativeMetric S hS
local notation "hA" => originalNativeConnection_colour_smooth S hS
local notation "hG" => originalNativeConnection_tangent_smooth S hS
local notation "hCov" => originalNativeConnection_firstArrow S hS
local notation "mu" => originalFullMeasure S
local notation "srcU" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS;
  I13OriginalGlobalTransport.sourceTransport L C g hA hG hCov mu R1)
local notation "tgtU" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS;
  I13OriginalGlobalTransport.targetTransport L C g hA hG hCov mu R0 Ra R2 H)
local notation "srcReal" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS;
  I13OriginalGlobalTransport.sourceRealization L C g hA hG hCov mu R1)
local notation "tgtReal" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS;
  I13OriginalGlobalTransport.targetRealization L C g hA hG hCov mu R0 Ra R2 H)
local notation "J2" => orderedSelfDualInclusion S Ra R2 H

/-- I03 completes precisely the original I02 source null quotient. -/
theorem source_completion_original_quotient (m : ℕ) :
    completedCore (sourceForm S hS L m R1) =
      UniformSpace.Completion (sourceQuotient S hS L m R1) := rfl

theorem target_completion_original_quotient (m : ℕ) :
    completedCore (targetForm S hS L m R0 Ra R2 H) =
      UniformSpace.Completion (targetQuotient S hS L m R0 Ra R2 H) := rfl

theorem source_insertion_original_quotient (m : ℕ) (s : sourceCore S R1) :
    coreInsertion (sourceForm S hS L m R1) s =
      (sourceInsertion S hS L m R1 s : UniformSpace.Completion (sourceQuotient S hS L m R1)) := rfl

theorem target_insertion_original_quotient (m : ℕ) (s : targetCore S R0 Ra H) :
    coreInsertion (targetForm S hS L m R0 Ra R2 H) s =
      (targetInsertion S hS L m R0 Ra R2 H s :
        UniformSpace.Completion (targetQuotient S hS L m R0 Ra R2 H)) := rfl

/-- Actual source insertion, original physical norm, and reciprocal readback,
for every finite order and every supplied positive smooth base weight. -/
theorem source_application (w : BaseWeight (originalNativeAtlas S)) (m : ℕ)
    (s : sourceCore S R1) :
    let originalT2 := S.completion.ambientT2;
    (srcU w m (coreInsertion (sourceForm S hS L m R1) s)).val.1 =
      coreInsertion (sourceForm S hS L m R1) s ∧
    ‖srcU w m (coreInsertion (sourceForm S hS L m R1) s)‖^2 =
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m s s p.val ∂S.measure) ∧
    (sourceDistEquiv R1 w).symm
      (srcU w m (coreInsertion (sourceForm S hS L m R1) s)).val.2 =
        srcReal m (coreInsertion (sourceForm S hS L m R1) s) ∧
    (srcU w m (coreInsertion (sourceForm S hS L m R1) s)).val.2 =
      srcReal m (coreInsertion (sourceForm S hS L m R1)
        (coreEquiv R1.toNativeLinearTransport w s)) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact (I13OriginalGlobalPhysicalReadback.source_core_norm_sq L C g hA hG hCov mu R1 w m s).trans
      (originalFullMeasure_integral S _)
  · exact I13OriginalGlobalTransport.source_reciprocal L C g hA hG hCov mu R1 w m _
  · exact I13OriginalGlobalTransport.source_core_weight L C g hA hG hCov mu R1 w m s

/-- The target application retains the scalar core, genuine alternating SD
subspace, and the original one-half ordered-SD physical norm. -/
theorem target_application (w : BaseWeight (originalNativeAtlas S)) (m : ℕ)
    (s : targetCore S R0 Ra H) :
    let originalT2 := S.completion.ambientT2;
    (tgtU w m (coreInsertion (targetForm S hS L m R0 Ra R2 H) s)).val.1 =
      coreInsertion (targetForm S hS L m R0 Ra R2 H) s ∧
    ‖tgtU w m (coreInsertion (targetForm S hS L m R0 Ra R2 H) s)‖^2 =
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m s.1 s.1 p.val ∂S.measure) +
        (1/2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion,
          pairingField S hS L m (J2 s.2) (J2 s.2) p.val ∂S.measure) ∧
    (targetDistEquiv R0 Ra R2 H w).symm
      (tgtU w m (coreInsertion (targetForm S hS L m R0 Ra R2 H) s)).val.2 =
        tgtReal m (coreInsertion (targetForm S hS L m R0 Ra R2 H) s) ∧
    (tgtU w m (coreInsertion (targetForm S hS L m R0 Ra R2 H) s)).val.2 =
      tgtReal m (coreInsertion (targetForm S hS L m R0 Ra R2 H)
        (targetEquiv R0 Ra H w s)) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact (I13OriginalGlobalPhysicalReadback.target_core_norm_sq L C g hA hG hCov mu R0 Ra R2 H w m s).trans
      (congrArg₂ (fun x y : ℝ => x + (1/2 : ℝ) * y)
        (originalFullMeasure_integral S _) (originalFullMeasure_integral S _))
  · exact I13OriginalGlobalTransport.target_reciprocal L C g hA hG hCov mu R0 Ra R2 H w m _
  · exact I13OriginalGlobalTransport.target_core_weight L C g hA hG hCov mu R0 Ra R2 H w m s

theorem source_distribution_original_measure (w : BaseWeight (originalNativeAtlas S))
    (m : ℕ) (s t : sourceCore S R1) :
    let originalT2 := S.completion.ambientT2;
    (srcU w m (coreInsertion (sourceForm S hS L m R1) s)).val.2.val t =
      ∫ p : ASDGeometry.Complement S.completion,
        pairingField S hS L 0 (coreEquiv R1.toNativeLinearTransport w s) t p.val ∂S.measure := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact (I13OriginalGlobalPhysicalReadback.source_core_integral L C g hA hG hCov mu R1 w m s t).trans
    (originalFullMeasure_integral S _)

theorem target_distribution_original_measure (w : BaseWeight (originalNativeAtlas S))
    (m : ℕ) (s t : targetCore S R0 Ra H) :
    let originalT2 := S.completion.ambientT2;
    (tgtU w m (coreInsertion (targetForm S hS L m R0 Ra R2 H) s)).val.2.val t =
      (∫ p : ASDGeometry.Complement S.completion,
        pairingField S hS L 0 (targetEquiv R0 Ra H w s).1 t.1 p.val ∂S.measure) +
      (1/2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion,
        pairingField S hS L 0 (J2 (targetEquiv R0 Ra H w s).2) (J2 t.2) p.val ∂S.measure) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact (I13OriginalGlobalPhysicalReadback.target_core_integral L C g hA hG hCov mu R0 Ra R2 H w m s t).trans
    (congrArg₂ (fun x y : ℝ => x + (1/2 : ℝ) * y)
      (originalFullMeasure_integral S _) (originalFullMeasure_integral S _))

include hS in
/-- Explicit actual measure binding: the full-space distribution measure
restricts back to the original physical measure, including its original
normal-chart density. These are existing producer theorems, now called on S. -/
theorem original_normal_chart_density (p : Completion.Surface d) :
    originalNormalCoordinateMeasure S p =
      (((volume : Measure (ProofContracts20261013.ModuliFourGeometry.Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (originalConeDensityExtension nu (S.metricData.surfaceMetrics p) z))).restrict
            (S.metricData.normalCharts p).chart.source) :=
  originalNormalCoordinateMeasure_eq_metricDensity S hS p

variable (BL : NativeAdjointLaws (originalNativeAtlas S) L
  (OriginalNativeColour S) (originalNativeAdjoint S))
variable (HL : NativeHodgeTwoLaws (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) Ra H)

local notation "Pw" => (let originalT2 := S.completion.ambientT2;
  I13OriginalGlobalConjugation.conjugatedGaugeCore L BL C g hA hG hCov R0 R1 R2 Ra H HL)

/-- Call the actual constructed global conjugated operator on an original
full-native source core and read both genuine-target deck slots. -/
theorem operator_deck_application (w : BaseWeight (originalNativeAtlas S)) (s : sourceCore S R1)
    (i : (originalNativeAtlas S).Chart) (a : ZMod ((originalNativeAtlas S).order i))
    (x : (originalNativeAtlas S).Model) (hx : x ∈ (originalNativeAtlas S).domain i) :
    let originalT2 := S.completion.ambientT2;
    ((Pw w s).1.val i ((originalNativeAtlas S).deck i a x) =
      R0.toNativeLinearTransport.deck i a x ((Pw w s).1.val i x)) ∧
    ((Pw w s).2.val.val i ((originalNativeAtlas S).deck i a x) =
      Ra.toNativeLinearTransport.deck i a x ((Pw w s).2.val.val i x)) := by
  let := S.completion.ambientT2
  exact I13OriginalGlobalConjugation.conjugatedGaugeCore_deck L BL C g hA hG hCov R0 R1 R2 Ra H HL w s i a x hx

theorem operator_overlap_application (w : BaseWeight (originalNativeAtlas S)) (s : sourceCore S R1)
    (a : (originalNativeAtlas S).Arrow) (x : (originalNativeAtlas S).Model)
    (hx : x ∈ (originalNativeAtlas S).arrowDomain a) :
    let originalT2 := S.completion.ambientT2;
    ((Pw w s).1.val ((originalNativeAtlas S).targetChart a) ((originalNativeAtlas S).arrow a x) =
      R0.toNativeLinearTransport.overlap a x ((Pw w s).1.val ((originalNativeAtlas S).sourceChart a) x)) ∧
    ((Pw w s).2.val.val ((originalNativeAtlas S).targetChart a) ((originalNativeAtlas S).arrow a x) =
      Ra.toNativeLinearTransport.overlap a x ((Pw w s).2.val.val ((originalNativeAtlas S).sourceChart a) x)) := by
  let := S.completion.ambientT2
  exact I13OriginalGlobalConjugation.conjugatedGaugeCore_overlap L BL C g hA hG hCov R0 R1 R2 Ra H HL w s a x hx

theorem operator_chart_application (w : BaseWeight (originalNativeAtlas S)) (s : sourceCore S R1)
    (i : (originalNativeAtlas S).Chart) (x : (originalNativeAtlas S).Model)
    (hx : x ∈ (originalNativeAtlas S).domain i) :
    let originalT2 := S.completion.ambientT2;
    I13OriginalGlobalConjugation.targetRead R0 Ra H (Pw w s) i x =
      chartGaugeCore g H C R1 s i x + gaugeTraceSD g H i x (logCorrection C R1 w s i x) := by
  let := S.completion.ambientT2
  exact I13OriginalGlobalConjugation.conjugatedGaugeCore_logCorrection L BL C g hA hG hCov R0 R1 R2 Ra H HL w s i x hx

#print axioms source_application
#print axioms target_application
#print axioms source_distribution_original_measure
#print axioms target_distribution_original_measure
#print axioms original_normal_chart_density
#print axioms operator_deck_application
#print axioms operator_overlap_application
#print axioms operator_chart_application
end KnotHolonomy.P007I13.OriginalPhysicalApplications
