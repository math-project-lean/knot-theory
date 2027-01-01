import KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreEnergy
import KnotHolonomy.ContractRevision20261030.ActualReferencePairValueFaithful

set_option synthInstance.maxHeartbeats 1000000

/-!
SOURCE_ONLY until a complete exact native receipt and recursive axiom audit.

Consume the actual finite-jet energy of the SAME smooth orbifold tensor
that realizes the original low pair. Measurability comes from the already
proved original metric-coordinate supplier. Each original jet is L2 by
its term in that finite energy; the literal original core has no compact
support field. Pair equality then follows from same-zero-jet faithfulness,
not from an assumed equality of the output or an extra density theorem.
The energy bound remains an intermediate output of actual body/tail
estimates, and is not introduced into the final contract Input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairPhysicalEnergyLift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualSmoothFiniteJetCoreAdmission ActualSmoothFiniteJetCoreEnergy ActualReferencePairValueFaithful

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- The original high element and its SAME low pair, with precisely the
norm required by the already proved genuine-target completion consumer. -/
theorem actualReferencePair_highLift_of_physicalFiniteJetEnergy
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (x : actualReferencePairSpace S D0) (y : actualGraphTarget S)
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
    (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T)
    (hphysical : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T)
    (C : ℝ≥0∞) (hC : C < ⊤)
    (henergy : (∫⁻ q, ∑ j : Fin (S.order+1),
      ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
      C*ENNReal.ofReal ((‖x‖+‖y‖)^(2 : ℕ))) :
    ∃ v : actualGraphSource S, actualReferenceHighToPair S D0 v = x ∧
      ‖v‖ ≤ Real.sqrt C.toReal*(‖x‖+‖y‖) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  have hfinite := henergy.trans_lt (ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top)
  have hjets (j : Fin (S.order+1)) :
      MemLp (weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j.val) 2 S.measure := by
    have hm := rawAdjoint_unweightedJet_measurable S 1 T hT j.val
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hm.aestronglyMeasurable).mpr
    have hterm : (∫⁻ q,
        ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
          (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
        ∫⁻ q, ∑ i : Fin (S.order+1),
          ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
            (fun _ => 1) T i.val q‖ₑ^(2 : ℕ) ∂S.measure := by
      apply lintegral_mono
      intro q
      exact Finset.single_le_sum
        (fun (i : Fin (S.order+1)) _ =>
          (show 0 ≤ ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val
            coefficientBasis (fun _ => 1) T i.val q‖ₑ^(2 : ℕ) from bot_le))
        (Finset.mem_univ j)
    simpa using hterm.trans_lt hfinite
  let b := actualSmoothFiniteJetCore S 1 S.order T hT hOrb hjets
  let v : actualGraphSource S := ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 S.order b
  have hzero : v.val 0 = (actualReferencePairValue S D0 x).val 0 :=
    actualSmoothFiniteJetCore_zeroJet_eq S 1 S.order (actualReferencePairValue S D0 x)
      T hT hOrb hjets hphysical
  refine ⟨v,actualReferenceHighToPair_eq_of_same_zeroJet S hS hphi D0 hD0 v x hzero,?_⟩
  exact actualSmoothFiniteJetCore_norm_le_of_energy S 1 S.order T hT hOrb hjets
    C hC (‖x‖+‖y‖) (add_nonneg (norm_nonneg _) (norm_nonneg _)) henergy

#print axioms actualReferencePair_highLift_of_physicalFiniteJetEnergy
end KnotHolonomy.ContractRevision20261030.ActualReferencePairPhysicalEnergyLift
end
