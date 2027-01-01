import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureFirstJet

/-! The previously proved Bianchi tests and the proved SAME-F weak
covariant derivative give an actual almost-everywhere cyclic equation.
All finite components share one full-measure set in each original chart.
Every integral is integrable before taking sums or differences. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureBianchiChart
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualCurvatureChartBianchi
open KnotHolonomy.ContractRevision20261021.ActualCurvatureChartRegularity
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi
open ActualWeakCurvatureFirstJet

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)

theorem actualWeakCurvature_chart_cyclic_partial_ae_component
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) (i j k : Fin 4)
    (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    let F := fun q => (actualCurvature S hS u q).toContinuousMultilinearMap
    let D := actualWeakCurvatureDerivative S hS hAbelian u
    ∀ᵐ z ∂volume, z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q →
      weakPartialCoefficient ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b
          F D q i ![j,k] out z -
        weakPartialCoefficient ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b
          F D q j ![i,k] out z +
        weakPartialCoefficient ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b
          F D q k ![i,j] out z =
        nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint b
          (canonicalBackground S hS u.val) (actualCurvature S hS u) q i j k out z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
  let F := fun q => (actualCurvature S hS u q).toContinuousMultilinearMap
  let D := actualWeakCurvatureDerivative S hS hAbelian u
  let U : Set (Model 4) := chartDomain (n := 4) ASDAdjoint.AdjointModel
    (V := ASDAdjoint.Fiber S.bundle) q
  let f := fun i j k => weakPartialCoefficient ASDAdjoint.AdjointModel
    S.metricData.metric S.nativeAdjoint.val b F D q i ![j,k] out
  let g := nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint b
    (canonicalBackground S hS u.val) (actualCurvature S hS u) q i j k out
  have hD := actualWeakCurvatureDerivative_weak S hS hAbelian u
  have hf (i j k : Fin 4) : LocallyL2 U (f i j k) :=
    nativeWeakPartial_locallyL2 ASDAdjoint.AdjointModel b S.metricData.metric S.nativeAdjoint.val
      S.nativeAdjoint.property.1 F D hD q i ![j,k] out (Fin.cases i ![j,k]) rfl
  have hg : LocallyL2 U g := by
    intro C hC hCU
    exact ((actualCurvature_lowerCyclic_localFourier_two S hS u q i j k out).1 C hC hCU).neg
  have hzero : ∀ᵐ z ∂volume, z ∈ U →
      f i j k z - f j i k z + f k i j z - g z = 0 := by
    apply nativeLocallyL2_ae_zero_of_test_identity U
      (nativeWeakChartDomain_isOpen ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q)
      (fun z => f i j k z - f j i k z + f k i j z - g z)
    · intro C hC hCU
      exact (((hf i j k C hC hCU).sub (hf j i k C hC hCU)).add
        (hf k i j C hC hCU)).sub (hg C hC hCU)
    · intro test ht hc hs
      have hI (i j k : Fin 4) : Integrable (fun z => f i j k z * test z) :=
        nativeLocalL2_testPairing_integrable U (f i j k) (hf i j k)
          (tsupport test) hc hs test ht.continuous.continuousOn
          (fun z hz => image_eq_zero_of_notMem_tsupport hz)
      have hG : Integrable (fun z => g z * test z) :=
        nativeLocalL2_testPairing_integrable U g hg
          (tsupport test) hc hs test ht.continuous.continuousOn
          (fun z hz => image_eq_zero_of_notMem_tsupport hz)
      have hexpand :
          (∫ z, test z * (f i j k z - f j i k z + f k i j z - g z)) =
          (∫ z, f i j k z * test z) - (∫ z, f j i k z * test z) +
            (∫ z, f k i j z * test z) - (∫ z, g z * test z) := by
        calc
          _ = ∫ z, ((f i j k z * test z - f j i k z * test z) +
              f k i j z * test z) - g z * test z := by
            apply integral_congr_ae
            exact Eventually.of_forall (fun z => by ring)
          _ = _ := by
            have h1 := integral_sub (((hI i j k).sub (hI j i k)).add (hI k i j)) hG
            have h2 := integral_add ((hI i j k).sub (hI j i k)) (hI k i j)
            have h3 := integral_sub (hI i j k) (hI j i k)
            simp only [Pi.sub_apply,Pi.add_apply] at h1 h2 h3
            rw [h1,h2,h3]
      rw [hexpand]
      have hw (i j k : Fin 4) : (∫ z, f i j k z * test z) =
          -(∫ z, tensorCoefficient ASDAdjoint.AdjointModel b F q ![j,k] out z *
            fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :=
        hD.2.2 q i ![j,k] out test ht hc hs
      have hb := actualCurvature_chart_bianchi_test_identity S hS u q i j k out test ht hc hs
      rw [hw i j k,hw j i k,hw k i j]
      change -_ - -_ + -_ - _ = 0
      dsimp only [g] at *
      linarith
  filter_upwards [hzero] with z hz hzU
  exact sub_eq_zero.mp (hz hzU)

/-- All original directions and all adjoint coordinates use one common
full-measure subset of the SAME fixed chart. -/
theorem actualWeakCurvature_chart_cyclic_partial_ae
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    let b := KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    let F := fun q => (actualCurvature S hS u q).toContinuousMultilinearMap
    let D := actualWeakCurvatureDerivative S hS hAbelian u
    ∀ᵐ z ∂volume, ∀ (i j k : Fin 4)
      (out : Fin KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientDimension),
      z ∈ chartDomain ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber S.bundle) q →
      weakPartialCoefficient ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b
          F D q i ![j,k] out z -
        weakPartialCoefficient ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b
          F D q j ![i,k] out z +
        weakPartialCoefficient ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val b
          F D q k ![i,j] out z =
        nativeCurvatureBianchiSource S.bundle S.adjoint S.reference S.nativeAdjoint b
          (canonicalBackground S hS u.val) (actualCurvature S hS u) q i j k out z := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun k =>
    ae_all_iff.mpr (fun out =>
      actualWeakCurvature_chart_cyclic_partial_ae_component S hS hAbelian u q i j k out))))

#print axioms actualWeakCurvature_chart_cyclic_partial_ae_component
#print axioms actualWeakCurvature_chart_cyclic_partial_ae
end KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureBianchiChart
end
