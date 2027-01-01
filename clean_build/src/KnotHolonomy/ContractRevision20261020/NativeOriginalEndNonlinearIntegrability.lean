import KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy
import KnotHolonomy.ContractRevision20261020.NativeProductEndTangentBasis
import KnotHolonomy.ContractRevision20261020.NativeProductEndAdjointFrame

/-! Actual L1 envelopes for the two nonlinear terms in the end problem:
the Bianchi commutator of the SAME a and Freg, and the spatial curvature
quadratic term of the SAME a.  These are supplied by the original global
jet and curvature energy, independently of a pointwise frame selector.
They do not by themselves assert the end decay or kernel equation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalEndNonlinearIntegrability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open EndpointIndexContracts NativeOriginalActualTailEnergy NativeOriginalContinuousCurvature
open NativeOriginalCanonicalJetConvergence NativeOriginalSolutionCurvature NativeCanonicalSolutionCurvature
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeMetricCoordinates
open NativeSharpCommutatorBound NativeWeakCurvatureConstruction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

local instance nativeEndNonlinearMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The actual unweighted zero-jet energy. -/
def canonicalOriginalPerturbationQuadraticDensity (u : S.Solution)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u.val) q‖ ^ 2

/-- The scalar size of the actual aF commutator forcing.  The curvature
is exactly Freg, not a newly chosen energy representative. -/
def canonicalOriginalBianchiForcingDensity (u : S.Solution)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u.val) q‖ *
  ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun p => (canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint
      hS.volume S.order hS.order_admissible u p).toContinuousMultilinearMap) q‖

theorem canonicalOriginalPerturbation_coefficient_memLp_two (u : S.Solution) :
    MemLp (ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order u.val)) 2 S.measure := by
  rw [originalPhysicalRepresentative_coefficient_eq_zeroJet S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order u.val]
  exact Lp.memLp (u.val.val 0)

theorem canonicalOriginalPerturbationQuadraticDensity_integrable (u : S.Solution) :
    Integrable (canonicalOriginalPerturbationQuadraticDensity S u) S.measure :=
  (canonicalOriginalPerturbation_coefficient_memLp_two S u).integrable_norm_pow (by norm_num)

/-- Only the intrinsic norm is used here. Its measurability follows
from the already supplied measurable squared energy by the real square
root; no measurable preferred tangent frame is imposed. -/
theorem canonicalOriginalRegularCurvature_norm_memLp_two
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    MemLp (fun q =>
      ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (fun p => (canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
          S.metricData.metric S.measure S.reference S.nativeAdjoint
          hS.volume S.order hS.order_admissible u p).toContinuousMultilinearMap) q‖)
        2 S.measure := by
  let f := fun q =>
    ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint
        hS.volume S.order hS.order_admissible u p).toContinuousMultilinearMap) q‖
  have he := canonicalOriginalRegularCurvatureScalarEnergy_integrable S hS hAbelian u
  have hm : AEStronglyMeasurable f S.measure := by
    have hs := Real.continuous_sqrt.comp_aestronglyMeasurable he.aestronglyMeasurable
    apply hs.congr
    exact Filter.Eventually.of_forall (fun q => Real.sqrt_sq (norm_nonneg _))
  exact (memLp_two_iff_integrable_sq hm).mpr he

theorem canonicalOriginalBianchiForcingDensity_integrable
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    Integrable (canonicalOriginalBianchiForcingDensity S hS u) S.measure :=
  (canonicalOriginalPerturbation_coefficient_memLp_two S u).norm.integrable_mul
    (canonicalOriginalRegularCurvature_norm_memLp_two S hS hAbelian u)

/-- The two actual nonlinear envelopes tend to zero on the same literal
attached-time tails. This supplies kernel-quadratic and Bianchi-source
integrability before any spectral or decay estimate is invoked. -/
theorem canonicalOriginal_end_nonlinear_tails_small
    (hAbelian : AbelianBoundary S) (u : S.Solution) (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∫ q in actualAttachedTimeTail S.completion n,
        canonicalOriginalPerturbationQuadraticDensity S u q ∂S.measure) < eps ∧
      (∫ q in actualAttachedTimeTail S.completion n,
        canonicalOriginalBianchiForcingDensity S hS u q ∂S.measure) < eps := by
  have ha := integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure
    (canonicalOriginalPerturbationQuadraticDensity S u)
    (canonicalOriginalPerturbationQuadraticDensity_integrable S u)
  have hf := integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure
    (canonicalOriginalBianchiForcingDensity S hS u)
    (canonicalOriginalBianchiForcingDensity_integrable S hS hAbelian u)
  apply eventually_atTop.mp
  filter_upwards [(tendsto_order.mp ha).2 eps heps,(tendsto_order.mp hf).2 eps heps]
    with n hn hn'
  exact ⟨hn,hn'⟩

include hS in
/-- Evaluation in the actual product orthonormal frame is controlled by
the same intrinsic tensor norm. A finite-dimensional constant is enough;
no sharpness is required for the integrability argument. -/
theorem actualProductEndTensor_component_bound {r : ℕ}
    (T : CovariantTensor S.bundle r) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (index : Fin r → Fin 4) :
    ‖T (ASDGeometry.endPoint S.completion side p hp)
      (fun j => actualProductEndFrame S.completion nu z₀ side p hp (index j))‖ ≤
      ((4 ^ r : ℕ) : ℝ) *
        ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric T
          (ASDGeometry.endPoint S.completion side p hp)‖ := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let q := ASDGeometry.endPoint S.completion side p hp
  let v := fun j => actualProductEndFrame S.completion nu z₀ side p hp (index j)
  have h := actualTensor_evaluation_norm_le AdjointModel S.metricData.metric
    ASDDomains.coefficientBasis T q v
  have hmetric (j : Fin r) : S.metricData.metric.tensor q (v j) (v j) = 1 := by
    simpa only [ite_true] using actualProductEndFrame_metric S.completion nu z₀ side p hp
      S.metricData hS.metric ht (index j) (index j)
  simpa only [hmetric,Real.sqrt_one,Finset.prod_const_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,mul_one] using h

include hS in
/-- Every actual spatial quadratic commutator in the original product
frame is bounded by the SAME a squared, with the original fiber bracket. -/
theorem actualProductEnd_quadratic_component_bound
    (a : CovariantTensor S.bundle 1) (z₀ : Circle) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (i j : Fin 4) :
    let q := ASDGeometry.endPoint S.completion side p hp
    let e := actualProductEndFrame S.completion nu z₀ side p hp
    ‖nativeProductEndHilbertFrame S.bundle side p hp
      (actualCommutator (S.bundle.Fiber q) (a q (fun _ => e i)) (a q (fun _ => e j)))‖ ≤
      32 * ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q‖ ^ 2 := by
  dsimp only
  let q := ASDGeometry.endPoint S.completion side p hp
  let e := actualProductEndFrame S.completion nu z₀ side p hp
  let A := ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q‖
  have hi := actualProductEndTensor_component_bound S hS a z₀ side p hp ht (fun _ => i)
  have hj := actualProductEndTensor_component_bound S hS a z₀ side p hp ht (fun _ => j)
  norm_num only [pow_one,Nat.cast_ofNat] at hi hj
  rw [(nativeProductEndHilbertFrame S.bundle side p hp).norm_map]
  calc
    ‖actualCommutator (S.bundle.Fiber q) (a q (fun _ => e i)) (a q (fun _ => e j))‖ ≤
        2 * ‖a q (fun _ => e i)‖ * ‖a q (fun _ => e j)‖ :=
      norm_actualCommutator_fiber_le_two S.bundle S.adjoint q _ _
    _ ≤ 2 * (4*A) * (4*A) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · exact hj
      · exact norm_nonneg _
      · positivity
    _ = 32 * A ^ 2 := by ring

include hS in
/-- Every aF bracket in the actual end-frame Bianchi equation has an
L1 envelope furnished above. The SAME full curvature is retained. -/
theorem actualProductEnd_bianchi_component_bound
    (a : CovariantTensor S.bundle 1) (F : ASDClosedGraph.TwoForm S.bundle)
    (z₀ : Circle) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (ht : 1 < p.2.val) (i j k : Fin 4) :
    let q := ASDGeometry.endPoint S.completion side p hp
    let e := actualProductEndFrame S.completion nu z₀ side p hp
    ‖nativeProductEndHilbertFrame S.bundle side p hp
      (actualCommutator (S.bundle.Fiber q) (a q (fun _ => e i)) (F q ![e j,e k]))‖ ≤
      128 * ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q‖ *
        ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
          (fun x => (F x).toContinuousMultilinearMap) q‖ := by
  dsimp only
  let q := ASDGeometry.endPoint S.completion side p hp
  let e := actualProductEndFrame S.completion nu z₀ side p hp
  let A := ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric a q‖
  let C := ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun x => (F x).toContinuousMultilinearMap) q‖
  have hi := actualProductEndTensor_component_bound S hS a z₀ side p hp ht (fun _ => i)
  have hjk := actualProductEndTensor_component_bound S hS
    (fun x => (F x).toContinuousMultilinearMap) z₀ side p hp ht ![j,k]
  have hv : (fun l : Fin 2 => e (![j,k] l)) = ![e j,e k] := by
    funext l
    fin_cases l <;> rfl
  change ‖F q (fun l : Fin 2 => e (![j,k] l))‖ ≤ ((4^2 : ℕ) : ℝ) * C at hjk
  rw [hv] at hjk
  norm_num only [pow_one,Nat.cast_ofNat] at hi
  norm_num at hjk
  rw [(nativeProductEndHilbertFrame S.bundle side p hp).norm_map]
  calc
    ‖actualCommutator (S.bundle.Fiber q) (a q (fun _ => e i)) (F q ![e j,e k])‖ ≤
        2 * ‖a q (fun _ => e i)‖ * ‖F q ![e j,e k]‖ :=
      norm_actualCommutator_fiber_le_two S.bundle S.adjoint q _ _
    _ ≤ 2 * (4*A) * (16*C) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hi (by norm_num)
      · exact hjk
      · exact norm_nonneg _
      · positivity
    _ = 128 * A * C := by ring

#print axioms canonicalOriginalBianchiForcingDensity_integrable
#print axioms canonicalOriginal_end_nonlinear_tails_small
#print axioms actualProductEnd_quadratic_component_bound
#print axioms actualProductEnd_bianchi_component_bound

end KnotHolonomy.ContractRevision20261020.NativeOriginalEndNonlinearIntegrability
