import KnotHolonomy.ContractRevision20261029.ActualPhysicalEndTranspose

/-! Weak time derivative of the SAME signed original boundary suspension.
The original spatial value u is only an element of its original H. It is
never spatially differentiated or assigned a new domain. Actual compact
physical tests supply their own literal time derivatives. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle MeasureTheory
open scoped Topology ContDiff Manifold InnerProductSpace LinearPMap Matrix.Norms.Elementwise

namespace KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionWeakTime
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections SingularAnalysis
open SU2HilbertTrace SU2OneForm FixedCone
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeEndParameterGeometry
open KnotHolonomy.ContractRevision20261021.ActualConeProductCompactTests
open KnotHolonomy.ContractRevision20261021.ActualConeProductSourceL2
open KnotHolonomy.ContractRevision20261021.ActualProductEndMeasure
open KnotHolonomy.ContractRevision20261021.ActualProductEndCoordinateChart
open ActualConeWeakProductIntegral ActualMaximalEndTailWeak ActualEndSuspensionL2
open ActualEndSmoothTestReadout ActualEndCompactTestExtension ActualEndNativeTestCore

/-- The true product-time derivative of a cutoff times arbitrary original
H data. Both pairings are L1 before Fubini; no derivative of u is used. -/
theorem actualBoundarySuspension_productTime_pairings
    (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (u : H K nu) (chi chiTime : ℝ → ℝ)
    (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (g : Complement K × ℝ → RealForm)
    (hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,RealForm) ∞ g)
    (hc : HasCompactSupport g) :
    Integrable (fun p => inner ℝ (actualConeProductField K u chiTime p) (g p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) ∧
    Integrable (fun p => inner ℝ (actualConeProductField K u chi p)
      (actualProductTestTimeDerivative K g p))
      ((patchedConeMeasure K nu).prod (volume : Measure ℝ)) ∧
      (∫ p, inner ℝ (actualConeProductField K u chiTime p) (g p)
          ∂(patchedConeMeasure K nu).prod (volume : Measure ℝ)) =
        -(∫ p, inner ℝ (actualConeProductField K u chi p)
          (actualProductTestTimeDerivative K g p)
          ∂(patchedConeMeasure K nu).prod (volume : Measure ℝ)) := by
  letI := patchedConeMeasure_isFinite K hnu
  have hcont : Continuous chi := continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)
  have hcTime : HasCompactSupport chiTime := by
    have he : deriv chi = chiTime := funext (fun t => (hchi t).deriv)
    exact he ▸ hcchi.deriv
  have hU := actualConeProductField_compact_memLp K hnu u chi hcont hcchi
  have hD := actualConeProductField_compact_memLp K hnu u chiTime hchiTime hcTime
  have hG := actualProductCompactTest_memLp K hnu g hg hc
  have hGT := actualProductCompactTest_time_memLp K hnu g hg hc
  have hDG := actualMemLp_two_inner_integrable _ hD hG
  have hUGT := actualMemLp_two_inner_integrable _ hU hGT
  have hUG := actualMemLp_two_inner_integrable _ hU hG
  refine ⟨hDG,hUGT,?_⟩
  rw [integral_prod _ hDG,integral_prod _ hUGT,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hDG.prod_right_ae,hUGT.prod_right_ae,hUG.prod_right_ae]
    with x hxDG hxUGT hxUG
  have hparts := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := innerSL ℝ)
    (fun t _ => (hchi t).smul_const (u x))
    (fun t _ => actualProductTest_time_hasDerivAt K g hg t x) hxUGT hxDG hxUG
  change (∫ t, inner ℝ (actualConeProductField K u chi (x,t))
      (actualProductTestTimeDerivative K g (x,t))) =
    -(∫ t, inner ℝ (actualConeProductField K u chiTime (x,t)) (g (x,t))) at hparts
  simpa only [neg_neg] using (congrArg (fun r : ℝ => -r) hparts).symm

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The exact original product-tail weak time formula against a genuine
physical compact smooth one-form test. Its signed real-time readout and
its actual derivative are retained verbatim; u has no extra regularity. -/
theorem actualBoundarySuspension_physicalTest_weakTime
    (z0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (a : CovariantTensor S.bundle 1)
    (ha : letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
      letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
      SmoothTensor AdjointModel a)
    (C : Set (ASDGeometry.Complement S.completion)) (hC : IsCompact C)
    (hCend : C ⊆ physicalEndOpen S.completion side) (hsupp : ∀ q, q ∉ C → a q = 0)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi chiTime : ℝ → ℝ) (hchi : ∀ t, HasDerivAt chi (chiTime t) t)
    (hchiTime : Continuous chiTime) (hcchi : HasCompactSupport chi)
    (hs : tsupport chi ⊆ Ioi (1 : ℝ)) :
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductField _ u chiTime (p.1,p.2.val))
        (actualEndSignedTestReadout S.bundle nu z0 (if side then 1 else -1) side a p))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
    Integrable (fun p : NativeEndProduct K side =>
      inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
        (actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
          (actualEndRealTimeTest S.bundle nu z0 (if side then 1 else -1) side a) (p.1,p.2.val)))
      (nativeProductEndTailMeasure K (nu : ℝ) side) ∧
      (∫ p : NativeEndProduct K side,
        inner ℝ (actualConeProductField _ u chiTime (p.1,p.2.val))
          (actualEndSignedTestReadout S.bundle nu z0 (if side then 1 else -1) side a p)
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) =
      -(∫ p : NativeEndProduct K side,
        inner ℝ (actualConeProductField _ u chi (p.1,p.2.val))
          (actualProductTestTimeDerivative (ASDGeometry.endKnot (K := K) side)
            (actualEndRealTimeTest S.bundle nu z0 (if side then 1 else -1) side a) (p.1,p.2.val))
        ∂nativeProductEndTailMeasure K (nu : ℝ) side) := by
  let Kn := ASDGeometry.endKnot (K := K) side
  let mu := patchedConeMeasure Kn (nu : ℝ)
  let g := actualEndRealTimeTest S.bundle nu z0 (if side then 1 else -1) side a
  have hg := actualEndRealTimeTest_contMDiff S.bundle nu z0 S.adjoint S.metricData hS.metric
    (if side then 1 else -1) side anchor a ha C hC hCend hsupp
  have hgc := actualEndRealTimeTest_hasCompactSupport S.bundle nu z0 (if side then 1 else -1)
    side anchor a C hC hCend hsupp
  have hreal := actualBoundarySuspension_productTime_pairings Kn (Nat.cast_pos.mpr hS.metric.1)
    u chi chiTime hchi hchiTime hcchi g hg hgc
  let fL : Complement Kn × ℝ → ℝ := fun p => inner ℝ (actualConeProductField Kn u chiTime p) (g p)
  let fR : Complement Kn × ℝ → ℝ := fun p => inner ℝ (actualConeProductField Kn u chi p)
    (actualProductTestTimeDerivative Kn g p)
  have hposL := actualEndProduct_integrable_restrict_realTime side fL hreal.1
  have hposR := actualEndProduct_integrable_restrict_realTime side fR hreal.2.1
  have hzeroL (p : Complement Kn × ℝ) (hp : p ∉ univ ×ˢ Ioi (1 : ℝ)) : fL p = 0 := by
    have ht : ¬ 1 < p.2 := fun ht => hp ⟨mem_univ _,ht⟩
    have hz := (actualTimeCutoff_zero_off_tail chi chiTime hchi hs p.2 ht).2
    simp only [fL,actualConeProductField,hz,zero_smul,inner_zero_left]
  have hzeroR (p : Complement Kn × ℝ) (hp : p ∉ univ ×ˢ Ioi (1 : ℝ)) : fR p = 0 := by
    have ht : ¬ 1 < p.2 := fun ht => hp ⟨mem_univ _,ht⟩
    have hz := (actualTimeCutoff_zero_off_tail chi chiTime hchi hs p.2 ht).1
    simp only [fR,actualConeProductField,hz,zero_smul,inner_zero_left]
  have hmu : mu.prod ((volume : Measure ℝ).restrict (Ioi 1)) =
      (mu.prod (volume : Measure ℝ)).restrict (univ ×ˢ Ioi 1) := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := mu) (ν := (volume : Measure ℝ))
        (univ : Set (Complement Kn)) (Ioi 1))
  have htail : (∫ p, fL p ∂mu.prod ((volume : Measure ℝ).restrict (Ioi 1))) =
      -(∫ p, fR p ∂mu.prod ((volume : Measure ℝ).restrict (Ioi 1))) := by
    rw [hmu,setIntegral_eq_integral_of_forall_compl_eq_zero hzeroL,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzeroR]
    exact hreal.2.2
  have hm := actualEndTailProduct_timeInclusion_measurePreserving (K := K) (nu := nu) side
  have hem : MeasurableEmbedding (fun p : NativeEndProduct K side => (p.1,p.2.val)) :=
    (Topology.IsOpenEmbedding.id.prodMap
      Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal).measurableEmbedding
  have heL := hm.integral_comp hem fL
  have heR := hm.integral_comp hem fR
  have hp := heL.trans (htail.trans (congrArg (fun r : ℝ => -r) heR).symm)
  refine ⟨?_,hposR,?_⟩
  · apply hposL.congr
    filter_upwards with p
    dsimp only [fL,g]
    rw [actualEndRealTimeTest_atPositive]
  · calc
      _ = ∫ p : NativeEndProduct K side, fL (p.1,p.2.val)
          ∂nativeProductEndTailMeasure K (nu : ℝ) side := by
        apply integral_congr_ae
        filter_upwards with p
        dsimp only [fL,g]
        rw [actualEndRealTimeTest_atPositive]
      _ = _ := hp

#print axioms actualBoundarySuspension_productTime_pairings
#print axioms actualBoundarySuspension_physicalTest_weakTime
end KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionWeakTime
end
