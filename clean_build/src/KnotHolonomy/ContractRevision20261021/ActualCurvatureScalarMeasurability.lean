import KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
import KnotHolonomy.ContractRevision20261020.NativePerturbedCurvatureTensor
import KnotHolonomy.ContractRevision20261020.NativeTensorScalarEnergy

/-! SOURCE CANDIDATE. Scalar energy measurability of the SAME E21 curvature
is derived from its actual smooth graph sequence. A common subsequence of
the two measurable E21 L2 jet arrays is used BEFORE comparing pointwise
intrinsic norms. No old vector coefficient measurability is inferred, and
no measurability premise is added to Raw, Solution or the full contract. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualCurvatureScalarMeasurability
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualSolutionASD
open KnotHolonomy.ContractRevision20261021.CoreGraphSequence
open KnotHolonomy.ContractRevision20261021.PointwiseFrameTransfer
open KnotHolonomy.ContractRevision20261021.ActualCurvaturePointwiseBound
open KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261020.NativeFirstJetCurvature
open KnotHolonomy.ContractRevision20261020.NativeCurvatureCoefficientPolynomial
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
universe u

section Limit
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  (g : ASDGeometry.Metric G)
local instance curvatureScalarLimitMeasurable : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

/-- A scalar limit lemma; the smooth original sequence supplies its scalar
measurability in the following theorem, with no new contract premise. -/
theorem actualEnergy_aestronglyMeasurable_of_new_first_jet_limits
    (mu : ASDGeometry.VolumeMeasure G)
    (a : ℕ → ASDAdjoint.CovariantTensor E 1) (aLim : ASDAdjoint.CovariantTensor E 1)
    (da : ℕ → ASDAdjoint.CovariantTensor E 2) (daLim : ASDAdjoint.CovariantTensor E 2)
    (Fref : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E)
    (ha : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient E J g (a n) - nativeTensorCoefficient E J g aLim)
      2 mu) atTop (𝓝 0))
    (hda : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient E J g (da n) - nativeTensorCoefficient E J g daLim)
      2 mu) atTop (𝓝 0))
    (henergy : ∀ n, AEStronglyMeasurable (fun q =>
      ‖nativeTensorCoefficient E J g
        (fun p => (actualWeakCurvature E (a n) (da n) Fref p).toContinuousMultilinearMap) q‖ ^ 2) mu) :
    AEStronglyMeasurable (fun q => ‖nativeTensorCoefficient E J g
      (fun p => (actualWeakCurvature E aLim daLim Fref p).toContinuousMultilinearMap) q‖ ^ 2) mu := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  simp_rw [nativeTensorCoefficient_norm_eq_original] at henergy ⊢
  have haM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ha
  have hdM := tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hda
  obtain ⟨na,hna,hap⟩ := haM.exists_seq_tendsto_ae
  obtain ⟨nd,hnd,hdp⟩ := (hdM.comp hna.tendsto_atTop).exists_seq_tendsto_ae
  apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => henergy (na (nd n)))
  filter_upwards [hap,hdp] with q hqa hqd
  let seq : ℕ → ℕ := fun n => na (nd n)
  have has := weightedTensor_tendsto_original ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (fun n => a (seq n)) aLim q (hqa.comp hnd.tendsto_atTop)
  have hds := weightedTensor_tendsto_original ASDAdjoint.AdjointModel g
    KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
    (fun _ => 1) (fun n => da (seq n)) daLim q hqd
  have hpair : Tendsto (fun n =>
      (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g (a (seq n)) q,
       KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g (da (seq n)) q)) atTop
      (𝓝 (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g aLim q,
          KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g daLim q)) := by
    rw [nhds_prod_eq]
    exact has.prodMk hds
  have hpoly := ((coefficientPolynomial_continuous KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis).tendsto
    (KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g aLim q,
     KnotHolonomy.ContractRevision20261020.ASDDomains.nativeTensorCoefficient E J g daLim q)).comp hpair
  have hcurv : Tendsto (fun n =>
      KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence.curvatureCoefficients
        E J g (actualWeakCurvature E (a (seq n)) (da (seq n)) Fref) q) atTop
      (𝓝 (KnotHolonomy.ContractRevision20261020.NativeCurvatureLpConvergence.curvatureCoefficients
        E J g (actualWeakCurvature E aLim daLim Fref) q)) := by
    simp_rw [actualWeakCurvature_coefficient_formula]
    exact tendsto_const_nhds.add hpoly
  exact hcurv.norm.pow 2
end Limit

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d nu omega)
  (hS : S.GeometryConditions)
local instance actualCurvatureScalarMeasurable :
    MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance actualCurvatureScalarBorel :
    BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

/-- Scalar energy measurability follows from the actual geometry and solution.
The original smooth curvature of every approximant and one fixed Fref are used. -/
theorem actualCurvature_scalarEnergy_aestronglyMeasurable
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S) :
    AEStronglyMeasurable (fun q => ‖nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (actualCurvature S hS u p).toContinuousMultilinearMap) q‖ ^ 2) S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨a,b,hcurv,htarget,hca,hcb⟩ := originalCoreGraph_sequence_same_reference
    S.bundle S.adjoint S.atlas S.metricData.metric S.measure S.reference
    S.nativeAdjoint S.order u (referenceCurvature S u) (referenceCurvature_represents S u)
  have hzero := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1 (S.order-1)
    a u.val.val hca 0
  have ha : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (a n).val.val -
       nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalBackground S hS u.val))
      2 S.measure) atTop (𝓝 0) := by
    rw [canonicalBackground_coefficients]
    simpa [nativeWeightedJet_order_zero S.bundle S.adjoint S.metricData.metric
      S.reference S.nativeAdjoint] using hzero
  have hfirst := originalCoreJet_coefficient_tendsto S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint 1 (S.order-1)
    a u.val.val hca ⟨1, by have hm := hS.order_admissible; omega⟩
  have hfirstCoeff (n : ℕ) : nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val) =
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
        KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (fun _ => 1)
        (a n).val.val 1 :=
    actualFirstJetTensor_new_weighted ASDAdjoint.AdjointModel S.metricData.metric
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis
      S.nativeAdjoint.val S.nativeAdjoint.property.1 (a n).val.val (a n).val.property.1
  have hda : Tendsto (fun n => eLpNorm
      (nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
        (actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val) -
       nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric (canonicalDerivative S hS u.val))
      2 S.measure) atTop (𝓝 0) := by
    simp_rw [hfirstCoeff, canonicalDerivative_coefficients]
    exact hfirst
  apply actualEnergy_aestronglyMeasurable_of_new_first_jet_limits
    S.bundle S.adjoint S.metricData.metric S.measure
    (fun n => (a n).val.val) (canonicalBackground S hS u.val)
    (fun n => actualFirstJetTensor ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      KnotHolonomy.ContractRevision20261021.ASDDomains.coefficientBasis (a n).val.val)
    (canonicalDerivative S hS u.val) (referenceCurvature S u) ha hda
  intro n
  simp_rw [nativeTensorCoefficient_norm_eq_original]
  have hSmooth := KnotHolonomy.ContractRevision20261020.NativeSmoothBianchi.originalPerturbedCurvature_smoothTensor
    S.bundle S.adjoint S.reference S.nativeAdjoint (a n).val.val (a n).val.property.1
    (referenceCurvature S u) _ (referenceCurvature_represents S u) (hcurv n)
  exact (nativeAdjointTensorEnergy_contMDiff S.bundle S.adjoint S.metricData.metric
    KnotHolonomy.FullContracts20261013.ASDDomains.coefficientBasis _ hSmooth).continuous.aestronglyMeasurable

#print axioms actualEnergy_aestronglyMeasurable_of_new_first_jet_limits
#print axioms actualCurvature_scalarEnergy_aestronglyMeasurable
end KnotHolonomy.ContractRevision20261021.ActualCurvatureScalarMeasurability
