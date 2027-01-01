import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorJetMeasurable
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeibnizLp

/-!
Global integration of the literal same-reference all-order bracket formula.
Only factor jet products with orders summing to the output order occur.
The output's measurability is proved by the actual differentiated tensor
identity, independently of the scalar majorant used for its norm.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators NNReal ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G) (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)

local instance nativeCommutatorAllJetsLpMeasurableSpace : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)
variable (mu : ASDGeometry.VolumeMeasure G)

/-- Global L2 admission of the actual j-th bracket jet. In particular,
measurability of the bracket output is a conclusion, not a premise. -/
theorem nativeTensorCommutator_allJet_memLp_two (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ASDAdjoint.AdjointModel a)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b),
    (∀ i : ℕ, i ≤ j → AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a i) mu) →
    (∀ i : ℕ, i ≤ j → AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b i) mu) →
    (∀ i k : ℕ, i+k=j → MemLp (fun q =>
      ‖weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) a i q‖ *
      ‖weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) b k q‖) 2 mu) →
    MemLp (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) (nativeTensorCommutator E a b) j) 2 mu := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb hma hmb hproduct
  have hmeas := nativeTensorCommutator_weightedJet_aestronglyMeasurable
    E J g Aref Dref mu j a b ha hb hma hmb
  have hsum := nativeLeibnizConvolution_memLp mu j
    (fun i q => ‖weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
    (fun k q => ‖weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) b k q‖) 2 hproduct
  apply hsum.of_le_mul hmeas
  apply Eventually.of_forall
  intro q
  exact (nativeTensorCommutator_allJet_norm_bound E J g Aref Dref j a b ha hb q).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)
      (by norm_num : (0 : ℝ) ≤ 2))

/-- A finite global L2 norm estimate retaining the exact derivative budget.
The scalar constant can be supplied by actual L4/L4 or L2/Linfinity factor
estimates; no extra derivative of the same factors is required. -/
theorem nativeTensorCommutator_allJet_eLpNorm_two_bound (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ASDAdjoint.AdjointModel a)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b),
    (∀ i : ℕ, i ≤ j → AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a i) mu) →
    (∀ i : ℕ, i ≤ j → AEStronglyMeasurable (weightedJet ASDAdjoint.AdjointModel
      g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b i) mu) →
    ∀ c : ℝ≥0∞,
    (∀ i k : ℕ, i+k=j → eLpNorm (fun q =>
      ‖weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) a i q‖ *
      ‖weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) b k q‖) 2 mu ≤ c) →
    eLpNorm (weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) (nativeTensorCommutator E a b) j) 2 mu ≤ (2 : ℝ≥0∞)^(j+1)*c := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb hma hmb c hproduct
  have hmeas := nativeTensorCommutator_weightedJet_aestronglyMeasurable
    E J g Aref Dref mu j a b ha hb hma hmb
  let C : ASDGeometry.Complement G → ℝ := fun q => nativeLeibnizConvolution j
    (fun i => ‖weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
    (fun k => ‖weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) b k q‖)
  have hmono : eLpNorm (weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) (nativeTensorCommutator E a b) j) 2 mu ≤
      eLpNorm ((2 : ℝ) • C) 2 mu := by
    apply eLpNorm_mono_ae_real hmeas
    exact Eventually.of_forall (fun q =>
      nativeTensorCommutator_allJet_norm_bound E J g Aref Dref j a b ha hb q)
  have hsum := nativeLeibnizConvolution_eLpNorm_two_bound mu j
    (fun i q => ‖weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
    (fun k q => ‖weightedJet ASDAdjoint.AdjointModel g Dref.val
      ASDDomains.coefficientBasis (fun _ => 1) b k q‖) c hproduct
  calc
    _ ≤ eLpNorm ((2 : ℝ) • C) 2 mu := hmono
    _ = (2 : ℝ≥0∞) * eLpNorm C 2 mu := by
      rw [eLpNorm_const_smul]
      norm_num [enorm_eq_nnnorm]
    _ ≤ (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)^j*c) := mul_le_mul_right hsum 2
    _ = _ := by rw [pow_succ]; ac_rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
