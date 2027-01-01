import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeTensorCommutatorAllJets
import KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer
import KnotHolonomy.ContractRevision20261021.ASDDomains
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeLeibnizLp

/-! E21 SOURCE CANDIDATE: actual all-order commutator jet L2 admission.
Only pointwise physical scalar norm estimates are reused from E20. Every
vector coefficient field and its measurability is proved in the E21 joint
Borel tangent-and-bundle coordinates. No old vector MemLp is asserted.
The finite factor-product premises are explicit internal estimate duties;
they are not added to Raw or the full03.06 contract. Actual whole-jet L4 and
Linfinity estimates must discharge them before full-domain realization.
No Realizes, Fredholm or index result is assumed or claimed here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators NNReal ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualTensorCommutatorJets
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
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

/-- The E20 estimate is used only after pointwise scalar norm equality.
This does not transport vector measurability or any old vector Lp class. -/
theorem actualTensorCommutator_allJet_norm_bound (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ASDAdjoint.AdjointModel a)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b) (q : ASDGeometry.Complement G),
    ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (nativeTensorCommutator E a b) j q‖ ≤
    2 * nativeLeibnizConvolution j
      (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g Dref.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
      (fun k => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g Dref.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b k q‖) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb q
  simpa only [
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      Dref.property.1 (fun _ => 1) a ha,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      Dref.property.1 (fun _ => 1) b hb,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      Dref.property.1 (fun _ => 1) (nativeTensorCommutator E a b)
        (nativeTensorCommutator_smooth E J a b ha hb)] using
    KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus.nativeTensorCommutator_allJet_norm_bound
      E J g Aref Dref j a b ha hb q

/-- Actual smooth commutator jets are measurable in the NEW coordinates,
independently of any old preferred-frame coefficients or scalar majorant. -/
theorem actualTensorCommutator_allJet_measurable (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor ASDAdjoint.AdjointModel a →
    SmoothTensor ASDAdjoint.AdjointModel b →
    Measurable (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
      ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
      (nativeTensorCommutator E a b) j) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb
  exact KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.actualAdjoint_unweightedJet_measurable
    E J g KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    Dref.val Dref.property.1 (p+r) (nativeTensorCommutator E a b)
    (nativeTensorCommutator_smooth E J a b ha hb) j

/-- Global L2 admission of the actual j-th bracket jet. In particular,
measurability of the bracket output is a conclusion, not a premise. -/
theorem actualTensorCommutator_allJet_memLp_two (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ASDAdjoint.AdjointModel a)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b),
    (∀ i k : ℕ, i+k=j → MemLp (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) a i q‖ *
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) b k q‖) 2 mu) →
    MemLp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (nativeTensorCommutator E a b) j) 2 mu := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb hproduct
  have hmeas := (actualTensorCommutator_allJet_measurable
    E J g Aref Dref j a b ha hb).aestronglyMeasurable (μ := mu)
  have hsum := nativeLeibnizConvolution_memLp mu j
    (fun i q => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
    (fun k q => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b k q‖) 2 hproduct
  apply hsum.of_le_mul hmeas
  apply Eventually.of_forall
  intro q
  exact (actualTensorCommutator_allJet_norm_bound E J g Aref Dref j a b ha hb q).trans
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Real.norm_eq_abs _).symm.le)
      (by norm_num : (0 : ℝ) ≤ 2))

/-- An extended global L2 norm estimate retaining the exact derivative budget.
Finiteness follows when the supplied constant c is finite.
The scalar constant can be supplied by actual L4/L4 or L2/Linfinity factor
estimates; no extra derivative of the same factors is required. -/
theorem actualTensorCommutator_allJet_eLpNorm_two_bound (j : ℕ) {p r : ℕ}
    (a : ASDAdjoint.CovariantTensor E p) (b : ASDAdjoint.CovariantTensor E r) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (ha : SmoothTensor ASDAdjoint.AdjointModel a)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b),
    ∀ c : ℝ≥0∞,
    (∀ i k : ℕ, i+k=j → eLpNorm (fun q =>
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) a i q‖ *
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
          (fun _ => 1) b k q‖) 2 mu ≤ c) →
    eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      (fun _ => 1) (nativeTensorCommutator E a b) j) 2 mu ≤ (2 : ℝ≥0∞)^(j+1)*c := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro ha hb c hproduct
  have hmeas := (actualTensorCommutator_allJet_measurable
    E J g Aref Dref j a b ha hb).aestronglyMeasurable (μ := mu)
  let C : ASDGeometry.Complement G → ℝ := fun q => nativeLeibnizConvolution j
    (fun i => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
    (fun k => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b k q‖)
  have hmono : eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) (nativeTensorCommutator E a b) j) 2 mu ≤
      eLpNorm ((2 : ℝ) • C) 2 mu := by
    apply eLpNorm_mono_ae_real hmeas
    exact Eventually.of_forall (fun q =>
      actualTensorCommutator_allJet_norm_bound E J g Aref Dref j a b ha hb q)
  have hsum := nativeLeibnizConvolution_eLpNorm_two_bound mu j
    (fun i q => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) a i q‖)
    (fun k q => ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1) b k q‖) c hproduct
  calc
    _ ≤ eLpNorm ((2 : ℝ) • C) 2 mu := hmono
    _ = (2 : ℝ≥0∞) * eLpNorm C 2 mu := by
      rw [eLpNorm_const_smul]
      norm_num [enorm_eq_nnnorm]
    _ ≤ (2 : ℝ≥0∞) * ((2 : ℝ≥0∞)^j*c) := mul_le_mul_right hsum 2
    _ = _ := by rw [pow_succ]; ac_rfl

#print axioms actualTensorCommutator_allJet_norm_bound
#print axioms actualTensorCommutator_allJet_measurable
#print axioms actualTensorCommutator_allJet_memLp_two
#print axioms actualTensorCommutator_allJet_eLpNorm_two_bound

end KnotHolonomy.ContractRevision20261021.ActualTensorCommutatorJets
