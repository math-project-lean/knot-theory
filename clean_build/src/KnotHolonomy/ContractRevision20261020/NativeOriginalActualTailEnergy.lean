import KnotHolonomy.ContractRevision20261020.NativeOriginalRegularPhysicalPayload
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Actual small curvature energy on the original attached-time tails.
The SAME original regular curvature is used throughout.  Integrability
and the tail-smallness premise are supplied from the original geometric
and abelian-boundary assumptions; no decay rate is assumed or asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open PositiveWeightSupply NativeOriginalContinuousCurvature
open NativeOriginalRegularPhysicalPayload NativeKappaEnergyIdentity
open NativeCanonicalSolutionCurvature NativeOriginalSolutionCurvature NativeOriginalUniformSobolev

universe u
variable {K : Representative} {d : ImmersedDisk K}

section ActualTails
variable (G : Completion.Geometry d)
local instance nativeActualTailMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- The tail is read from the literal time on the original quotient. -/
def actualAttachedTimeTail (n : ℕ) : Set (ASDGeometry.Complement G) :=
  {q | (n : ℝ) < actualAttachedTime d q.val}

theorem actualAttachedTimeTail_measurable (n : ℕ) :
    MeasurableSet (actualAttachedTimeTail G n) := by
  have ht : Continuous (fun q : ASDGeometry.Complement G => actualAttachedTime d q.val) :=
    (actualAttachedTime_continuous d).comp continuous_subtype_val
  exact ht.borel_measurable measurableSet_Ioi

theorem actualAttachedTimeTail_antitone : Antitone (actualAttachedTimeTail G) := by
  intro n m hnm q hq
  change (n : ℝ) < actualAttachedTime d q.val
  change (m : ℝ) < actualAttachedTime d q.val at hq
  exact lt_of_le_of_lt (show (n : ℝ) ≤ (m : ℝ) by exact_mod_cast hnm) hq

theorem actualAttachedTimeTail_iInter :
    (⋂ n : ℕ, actualAttachedTimeTail G n) = ∅ := by
  ext q
  simp only [mem_iInter, actualAttachedTimeTail, mem_setOf_eq, mem_empty_iff_false, iff_false]
  intro hq
  obtain ⟨n, hn⟩ := exists_nat_gt (actualAttachedTime d q.val)
  exact (not_lt_of_ge hn.le) (hq n)

/-- Every globally integrable actual density has vanishing integral over
these precise tails.  This is used below with the supplied curvature energy. -/
theorem integrable_actualAttachedTime_tail_tendsto_zero
    (μ : ASDGeometry.VolumeMeasure G) (f : ASDGeometry.Complement G → ℝ)
    (hf : Integrable f μ) :
    Tendsto (fun n : ℕ => ∫ q in actualAttachedTimeTail G n, f q ∂μ) atTop (𝓝 0) := by
  have h := tendsto_setIntegral_of_antitone
    (actualAttachedTimeTail_measurable G) (actualAttachedTimeTail_antitone G)
    (show ∃ n : ℕ, IntegrableOn f (actualAttachedTimeTail G n) μ from
      ⟨0, hf.integrableOn⟩)
  simpa only [actualAttachedTimeTail_iInter, setIntegral_empty] using h
end ActualTails

variable {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance nativeActualTailEnergyMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

/-- The intrinsic scalar squared norm of the SAME canonical regular F.
No global measurability of the selected vector frame is required. -/
def canonicalOriginalRegularCurvatureScalarEnergy (u : S.Solution)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (fun p => (canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint
      hS.volume S.order hS.order_admissible u p).toContinuousMultilinearMap) q‖ ^ 2

/-- Finite energy is supplied for this actual F from its already proved
ASD and kappa payload, with the original normalization 8 pi². -/
theorem canonicalOriginalRegularCurvatureScalarEnergy_integrable
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    Integrable (canonicalOriginalRegularCurvatureScalarEnergy S hS u) S.measure := by
  let F := canonicalOriginalRegularCurvature S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint
    hS.volume S.order hS.order_admissible u
  have hp := canonicalOriginalRegularCurvature_abelian_physical_payload S hS hAbelian u
  have hc : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  apply (hp.2.2.1.const_mul (8 * Real.pi ^ 2)).congr
  filter_upwards [hp.2.1] with q hq
  change (8 * Real.pi ^ 2) * ASDClosedGraph.curvatureKappaDensity S.bundle
    S.metricData.metric F q = _
  rw [curvatureKappaDensity_eq_energy_of_ASD S.bundle S.adjoint S.metricData.metric F q hq]
  change (8 * Real.pi ^ 2) *
    (canonicalOriginalRegularCurvatureScalarEnergy S hS u q / (8 * Real.pi ^ 2)) = _
  exact mul_div_cancel₀ _ hc

/-- Actual curvature energy becomes arbitrarily small on the original
infinite ends.  There is no extra smallness or convergence hypothesis. -/
theorem canonicalOriginalRegularCurvature_actual_tail_energy_tendsto_zero
    (hAbelian : AbelianBoundary S) (u : S.Solution) :
    Tendsto (fun n : ℕ => ∫ q in actualAttachedTimeTail S.completion n,
      canonicalOriginalRegularCurvatureScalarEnergy S hS u q ∂S.measure)
        atTop (𝓝 0) :=
  integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure
    (canonicalOriginalRegularCurvatureScalarEnergy S hS u)
    (canonicalOriginalRegularCurvatureScalarEnergy_integrable S hS hAbelian u)

theorem canonicalOriginalRegularCurvature_actual_tail_energy_small
    (hAbelian : AbelianBoundary S) (u : S.Solution) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∫ q in actualAttachedTimeTail S.completion n,
        canonicalOriginalRegularCurvatureScalarEnergy S hS u q ∂S.measure) < ε := by
  have h := canonicalOriginalRegularCurvature_actual_tail_energy_tendsto_zero S hS hAbelian u
  exact eventually_atTop.mp ((tendsto_order.mp h).2 ε hε)

/-- The actual perturbation entering the curvature bracket term, with
the unweighted nonlinear configuration and its unchanged reference. -/
def canonicalOriginalPerturbationQuarticDensity (u : S.Solution)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
    (originalPhysicalRepresentative S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order u.val) q‖ ^ 4

include hS in
theorem canonicalOriginalPerturbationQuarticDensity_integrable
    (u : S.Solution) :
    Integrable (canonicalOriginalPerturbationQuarticDensity S u) S.measure := by
  exact (originalPhysicalRepresentative_global_L4 S hS u.val).integrable_norm_pow
    (by norm_num)

/-- Both actual nonlinear quantities are small on one and the same tail.
These are supplied premises for a subsequent quantitative ASD end estimate. -/
theorem canonicalOriginal_actual_tail_energy_and_quartic_small
    (hAbelian : AbelianBoundary S) (u : S.Solution) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∫ q in actualAttachedTimeTail S.completion n,
        canonicalOriginalRegularCurvatureScalarEnergy S hS u q ∂S.measure) < ε ∧
      (∫ q in actualAttachedTimeTail S.completion n,
        canonicalOriginalPerturbationQuarticDensity S u q ∂S.measure) < ε := by
  have hF := canonicalOriginalRegularCurvature_actual_tail_energy_tendsto_zero S hS hAbelian u
  have ha := integrable_actualAttachedTime_tail_tendsto_zero S.completion S.measure
    (canonicalOriginalPerturbationQuarticDensity S u)
    (canonicalOriginalPerturbationQuarticDensity_integrable S hS u)
  apply eventually_atTop.mp
  filter_upwards [(tendsto_order.mp hF).2 ε hε, (tendsto_order.mp ha).2 ε hε]
    with n hFn han
  exact ⟨hFn, han⟩

#print axioms canonicalOriginalRegularCurvatureScalarEnergy_integrable
#print axioms canonicalOriginalRegularCurvature_actual_tail_energy_tendsto_zero
#print axioms canonicalOriginalRegularCurvature_actual_tail_energy_small
#print axioms canonicalOriginal_actual_tail_energy_and_quartic_small

end KnotHolonomy.ContractRevision20261020.NativeOriginalActualTailEnergy
