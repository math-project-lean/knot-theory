import KnotHolonomy.ContractRevision20261030.ActualSlabFiniteBodyEnergy
import KnotHolonomy.ContractRevision20261030.ActualCompactBodyPhysicalJetEnergy
import KnotHolonomy.ContractRevision20261030.ActualReferencePairHighEnergy
import KnotHolonomy.ContractRevision20261030.ActualReferencePairCanonicalSmooth
import KnotHolonomy.ContractRevision20261030.ActualReferencePairPhysicalEnergyLift

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until a matching complete kernel-on native receipt exists.

This is the minimal assembly consumer for the actual two tail estimates.
The finite body and the global integral of the SAME restricted source
density are supplied by their actual theorems. Only the two actual tail
estimates are intermediate arguments; they are not new final-contract
Inputs and this file does not claim that their actual suppliers are closed.

The source density is summed once after the actual overlap-four bound.
The first two slabs use the original compact body. The final order is
exactly S.order, including S.order=0: a finite nonnegative sum is restricted
from order (S.order-1)+1, without an order-dependent replacement for N(x).
Constants precede every x,y,T; the same genuine smooth target suffices
for the already proved completion theorem. No global high-jet norm or
integrability of the low pair is an input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEnergyAssembly

private theorem finite_nonnegative_energy_mono (f : ℕ → ℝ≥0∞)
    (m n : ℕ) (hmn : m ≤ n) :
    (∑ i : Fin m, f i.val) ≤ ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun _ _ _ => bot_le)

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeTimeSlabCover
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.ActualRawMetricAdmission
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualGenuineTargetRangeApproximation ActualSlabFiniteBodyEnergy
open ActualCompactBodyPhysicalJetEnergy ActualReferencePairHighEnergy
open ActualReferencePairCanonicalSmooth ActualReferencePairPhysicalEnergyLift

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

private theorem firstSlab_subset_actualBody (n : ℕ) (hn : n ≤ 1) :
    actualTimeSlab S.completion n ⊆
      {q : ASDGeometry.Complement S.completion | actualAttachedTime d q.val ≤ (4 : ℝ)} := by
  intro q hq
  change (n : ℝ) ≤ actualAttachedTime d q.val ∧
    actualAttachedTime d q.val ≤ (n : ℝ)+1 at hq
  have hnR : (n : ℝ) ≤ 1 := by exact_mod_cast hn
  change actualAttachedTime d q.val ≤ (4 : ℝ)
  linarith [hq.2]

private theorem actualPhysicalFiniteJetEnergy_measurable
    (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T) (ell : ℕ) :
    Measurable (fun q => ∑ j : Fin (ell+2),
      ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j.val q‖ₑ^(2 : ℕ)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  apply Finset.measurable_sum Finset.univ
  intro j _
  simpa only [Function.comp_apply,ofReal_norm] using
    (ENNReal.measurable_ofReal.comp
      (rawAdjoint_unweightedJet_measurable S 1 T hT j.val).norm).pow_const (2 : ℕ)

section GenericTailEnergy

variable {reducible : Bool → Prop} {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas reducible delta S.weight)

include hS hphi in
/-- Actual finite body plus the two actual physical tail inequalities,
followed by the SAME global source-density bound. The displayed tail
inequalities are intermediate caller obligations, not final Input fields. -/
theorem actualReferencePair_global_physical_energy_of_actual_tails
    (ell : ℕ) (hell : ell ≤ S.order-1)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (Ce : Bool → ℝ≥0∞) (hCe : ∀ side, Ce side < ⊤)
    (hend : ∀ (side : Bool) (n : ℕ) (hn : 2 ≤ n)
      (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
      y ∈ actualGenuineHighTargetCore S →
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
      ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
        (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in {q : ASDGeometry.Complement S.completion |
          q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
          ∑ j : Fin (ell+2),
            ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          Ce side * ∫⁻ q in actualExpandedTimeSlab S.completion n,
            actualReferencePairHighEnergyDensity S ell hell D0 x y q ∂S.measure) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
        y ∈ actualGenuineHighTargetCore S →
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
        ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
          (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
          PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
          (∫⁻ q, ∑ j : Fin (ell+2),
            ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
            C*ENNReal.ofReal ((‖x‖+‖y‖)^(2 : ℕ)) := by
  obtain ⟨Cb,hCb,hbody⟩ := actualCompactBody_physicalFiniteJet_energy_bound
    S hS hphi ell hell D0 hD0
  obtain ⟨Cd,hCd,hdensity⟩ := actualReferencePairHighEnergy_integral_bound S ell hell
  let Ct : ℝ≥0∞ := (Ce false+Ce true)*4
  have hCt : Ct < ⊤ := ENNReal.mul_lt_top
    (ENNReal.add_lt_top.mpr ⟨hCe false,hCe true⟩) (by norm_num)
  refine ⟨Cb+Cb+Ct*Cd,
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hCb,hCb⟩,
      ENNReal.mul_lt_top hCt hCd⟩,?_⟩
  intro x y hy hout T hT hOrb hphysical
  let F : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q =>
    ∑ j : Fin (ell+2),
      ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
        (fun _ => 1) T j.val q‖ₑ^(2 : ℕ)
  let E := actualReferencePairHighEnergyDensity S ell hell D0 x y
  let M : ℝ≥0∞ := ENNReal.ofReal ((‖x‖+‖y‖)^(2 : ℕ))
  have hf : AEMeasurable F S.measure :=
    (actualPhysicalFiniteJetEnergy_measurable S T hT ell).aemeasurable
  have he : AEMeasurable E S.measure :=
    (actualReferencePairHighEnergy_measurable S ell hell D0 x y).aemeasurable
  have hb : (∫⁻ q in {q : ASDGeometry.Complement S.completion |
      actualAttachedTime d q.val ≤ (4 : ℝ)}, F q ∂S.measure) ≤ Cb*M :=
    hbody x y hout T hT hOrb hphysical
  have h0 : (∫⁻ q in actualTimeSlab S.completion 0, F q ∂S.measure) ≤ Cb*M :=
    (lintegral_mono_set (firstSlab_subset_actualBody S 0 (by decide))).trans hb
  have h1 : (∫⁻ q in actualTimeSlab S.completion 1, F q ∂S.measure) ≤ Cb*M :=
    (lintegral_mono_set (firstSlab_subset_actualBody S 1 le_rfl)).trans hb
  have ht := actualSlab_finite_body_energy_global S F E hf he (Cb*M) (Cb*M) Ce h0 h1
    (fun side n hn => hend side n hn x y hy hout T hT hOrb hphysical)
  have hE : (∫⁻ q, E q ∂S.measure) ≤ Cd*M := hdensity D0 x y
  calc
    _ ≤ Cb*M+Cb*M+Ct*(∫⁻ q, E q ∂S.measure) := ht
    _ ≤ Cb*M+Cb*M+Ct*(Cd*M) := add_le_add le_rfl (_root_.mul_le_mul_right hE Ct)
    _ = (Cb+Cb+Ct*Cd)*M := by simp only [add_mul,mul_assoc]

end GenericTailEnergy

-- The genuine smooth supplier and the original approved full-positive
-- Regular caller use this same scope. The preceding energy estimate
-- retains its generic reducibility parameter.
variable {delta : Bool → ℝ}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDDomains.RegularEndRescalingCondition
    S.bundle S.atlas (fun _ => True) delta S.weight)

include hS hphi in
/-- At the literal original order, the SAME smooth representative from
the genuine-output theorem gives the exact original high-core lift.
Only the two actual tail suppliers remain intermediate arguments. -/
theorem actualReferencePair_genuine_high_lifts_of_actual_tails
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (hD0 : actualGraphRealizes S (fun _ => 0) D0)
    (Ce : Bool → ℝ≥0∞) (hCe : ∀ side, Ce side < ⊤)
    (hend : ∀ (side : Bool) (n : ℕ) (hn : 2 ≤ n)
      (x : actualReferencePairSpace S D0) (y : actualGraphTarget S),
      y ∈ actualGenuineHighTargetCore S →
      actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
      ∀ (T : CovariantTensor S.bundle 1) (hT : SmoothTensor AdjointModel T)
        (hOrb : OrbifoldSmoothTensor S.bundle S.atlas 1 T),
        PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) (actualReferencePairValue S D0 x) T →
        (∫⁻ q in {q : ASDGeometry.Complement S.completion |
          q.val ∈ actualEndOpen S.completion side ∧ q ∈ actualTimeSlab S.completion n},
          ∑ j : Fin ((S.order-1)+2),
            ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
              (fun _ => 1) T j.val q‖ₑ^(2 : ℕ) ∂S.measure) ≤
          Ce side * ∫⁻ q in actualExpandedTimeSlab S.completion n,
            actualReferencePairHighEnergyDensity S (S.order-1) le_rfl D0 x y q ∂S.measure) :
    ∃ C : ℝ, ∀ (y : actualGraphTarget S), y ∈ actualGenuineHighTargetCore S →
      ∀ (x : actualReferencePairSpace S D0),
        actualReferencePairOutput S D0 x = actualHighToBaseTarget S y →
          ∃ v : actualGraphSource S, actualReferenceHighToPair S D0 v = x ∧
            ‖v‖ ≤ C*(‖x‖+‖y‖) := by
  obtain ⟨C,hC,henergy⟩ := actualReferencePair_global_physical_energy_of_actual_tails
    S hS hphi (S.order-1) le_rfl D0 hD0 Ce hCe hend
  refine ⟨Real.sqrt C.toReal,?_⟩
  intro y hy x hout
  obtain ⟨T,hT,hOrb,hphysical⟩ := actualReferencePair_genuine_output_exists_orbifold_smooth
    S hS hphi D0 hD0 x y hy hout
  apply actualReferencePair_highLift_of_physicalFiniteJetEnergy
    S hS hphi D0 hD0 x y T hT hOrb hphysical C hC
  apply le_trans ?_ (henergy x y hy hout T hT hOrb hphysical)
  apply lintegral_mono
  intro q
  exact finite_nonnegative_energy_mono
    (fun j => ‖weightedJet AdjointModel S.metricData.metric S.nativeAdjoint.val coefficientBasis
      (fun _ => 1) T j q‖ₑ^(2 : ℕ)) (S.order+1) ((S.order-1)+2) (by omega)

#print axioms actualReferencePair_global_physical_energy_of_actual_tails
#print axioms actualReferencePair_genuine_high_lifts_of_actual_tails
end KnotHolonomy.ContractRevision20261030.ActualReferencePairGlobalEnergyAssembly
end
