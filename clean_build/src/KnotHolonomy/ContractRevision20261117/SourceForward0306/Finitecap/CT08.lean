import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.CT01
import CT01OriginalCT08ExactRationalUnit
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 270000
set_option maxRecDepth 1024
open Set Function CategoryTheory DifferentialGeometry.Topology Manifold
open scoped ContDiff Manifold unitInterval BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open CT01LiteralIntegralRationalAbsolute CT01LiteralRationalOriginalPointMark CT01LiteralRationalLocalization
open CT01ActualSmoothChartSign CT01ActualSmoothChartOverlap CT01ActualSmoothOrientationSection
open CT01ActualPlaneCubeMark CT01IntegralPhysicalChartCompatibility
open CT01ActualOriginalSurfaceRay CT01ActualOutgoingPointExcision
open CT01OriginalCT08SelectedClockReceiver
open Geometry.GP03.OriginalEulerRanks
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing EndpointIndexContracts
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceAnnulusPrism NativeActualOriginalSourceEuler
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open SourceActualCapIntrinsicCollar
open GP031044Record GP031045V2 GP031049 GP031050
attribute [local instance] quotientTopology
local notation "E" => EuclideanSpace ℝ (Fin 2)

open CT01OriginalCT08ExactRationalUnit CT01OriginalCT08SelectedClockReceiver
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualOriginalSourceEuler
open Geometry.GP03.OriginalEulerRanks
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open SourceActualSeifertCap
open scoped unitInterval

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G
local notation "M" => PuncturedSource d.disk
local notation "Out" => outgoingParameterOpen x d

/-- Exact normalized historical rational original class and its same-clock
signed capping family. The outgoing chain lives on the native F trim; the
literal signed cycle subtracts that actual carrier's contribution. -/
def CT08PositiveCappingAt (P : GP01Data x d G) (t : T) : Prop :=
    letI := originalSigmaChartedSpace x d G
    letI := GP031052.originalSigmaIsManifold x d G P
    letI := GP031054.originalSigmaHausdorff x d G
    ∃ orient : SmoothOrientation (n:=2) Y,
      (∀ p w, 0 < orient.topForm p w ↔ actualSigmaRay x d G P p w) ∧
      ∃ (w : AbsoluteH Y 2) (e : AbsoluteH Y 2 ≃ₗ[ℚ] ℚ),
        e w = 1 ∧
        (∀ (p : Y) (C : E ≃L[ℝ] E),
          0 < C.toContinuousLinearMap.det * physicalSurfaceChartCoefficient orient p p →
          (absoluteRestriction 2 {p}).hom w = rationalOriginalPhysicalPointMark p C) ∧
        LiteralCT08SelectedClockCappingFamily x d G t w

/-- The four frozen fields, now with the actual checked CT01Data instance
as a typed prerequisite (and not a new arbitrary cut or output assumption). -/
structure CT08Data (P : GP01Data x d G) (K : CT01Data x d G) where
  sourceAnnulus : M ≃ₜ Circle × unitInterval
  sourceEuler : TopologyData.surfaceEuler (d:=d.disk) = 0
  positiveCappings : CT08PositiveCappingAt x d G P K.clock
  filledEuler : ∀ N ≥ 3, literalCT08SigmaEulerCutoff x d G N =
    TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler

/-- Direct four-field construction for the actual original shared t. -/
def actual_CT08Data (P : GP01Data x d G) (K : CT01Data x d G) : CT08Data x d G P K := by
  obtain ⟨ann,positive,euler⟩ :=
    original_CT08_literal_selected_clock_normalized_receiver x d G P K.clock K.clock_lt_intrinsic
  exact ⟨actualSourceAnnulusHomeomorph d.disk,ann.2,positive,euler⟩

theorem literal_CT08_euler_eq_two_sub_betti {w : AbsoluteH Y 2}
    (equivQ : AbsoluteH Y 2 ≃ₗ[ℚ] ℚ) (_hw : equivQ w = 1)
    (N : ℕ) (hN : 3 ≤ N) :
    literalCT08SigmaEulerCutoff x d G N = 2 - (Module.finrank ℚ (AbsoluteH Y 1) : ℤ) := by
  have b₂ : Module.finrank ℚ (AbsoluteH Y 2) = 1 := by simpa using equivQ.finrank_eq
  have low : (1:ℤ) - (Module.finrank ℚ (AbsoluteH Y 1) : ℤ) +
      (Module.finrank ℚ (AbsoluteH Y 2) : ℤ) = 0 :=
    original_sigma_euler_low_three x d G
  rw [b₂] at low
  have b₁ : (Module.finrank ℚ (AbsoluteH Y 1) : ℤ) = 2 := by omega
  rw [b₁, literalCT08SigmaEulerCutoff_readback, originalFilledEulerFormula x d G N hN,
    original_contract_surfaceEuler_zero d.disk, originalRetainedBandEuler_eq]
  norm_num

/-- Reads the physical CT01 source seam at the one selected ambient t, and
consumes the literal CT08 capping family and both forms of the old Euler
result on the identical Σ. No new orientation or witness is selected. -/
theorem actual_CT08_shared_CT01_clock_consumer (P : GP01Data x d G) (K : CT01Data x d G) :
    CT01SourceAt x d G K.clock ∧
    CT01OriginalWAt x d G K.clock ∧
    CT01OriginalAAt x d G K.clock ∧
    CT01OriginalProperTransformSquare x d G ∧
    CT08PositiveCappingAt x d G P K.clock ∧
    ∀ N ≥ 3, literalCT08SigmaEulerCutoff x d G N =
      TopologyData.surfaceEuler (d:=d.disk) + 1 + originalRetainedBandEuler ∧
      literalCT08SigmaEulerCutoff x d G N =
        2 - (Module.finrank ℚ (AbsoluteH Y 1) : ℤ) := by
  let := originalSigmaChartedSpace x d G
  let := GP031052.originalSigmaIsManifold x d G P
  let := GP031054.originalSigmaHausdorff x d G
  let Q := actual_CT08Data x d G P K
  refine ⟨K.source,K.originalW,K.originalA,K.originalTransform,Q.positiveCappings,?_⟩
  intro N hN
  obtain ⟨_,_,_,eq,one,_,_⟩ := Q.positiveCappings
  exact ⟨Q.filledEuler N hN,literal_CT08_euler_eq_two_sub_betti x d G eq one N hN⟩

/-- The outgoing term is the actual native trim chain with reversed orientation:
its signed boundary equals the negative of the literal physical cap seam. -/
theorem actual_CT08_outgoing_minusF_boundary (t : T)
    (c : (chains Circle).X 1) (o : (chains Out).X 2)
    (h : (chains Out).d 2 1 o = (push (outgoingSeam x d G t)).f 1 c) :
    (chains Out).d 2 1 (-o) = -(push (outgoingSeam x d G t)).f 1 c := by
  rw [map_neg,h]

universe u
/-- Specialization to the frozen original completion, using its genuine
geometry producer and the same already chosen CT01 clock. -/
def actual_CT08Data_fromRaw (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) :
    CT08Data x d S.completion (actual_same_completion x d n S) (actual_CT01Data x d S.completion) :=
  actual_CT08Data x d S.completion (actual_same_completion x d n S) (actual_CT01Data x d S.completion)

#print axioms actual_CT08Data
#print axioms actual_CT08_outgoing_minusF_boundary
#print axioms actual_CT08Data_fromRaw
#print axioms literal_CT08_euler_eq_two_sub_betti
#print axioms actual_CT08_shared_CT01_clock_consumer
end KnotHolonomy.ContractRevision20261117.SourceForward0306
