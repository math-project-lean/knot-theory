import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
import KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

/-!
Literal normal-cover transport for an original smooth tensor only OFF AXIS.
The actual chart's smooth frame laws and fixed finite coefficient expansion
supply local smoothness; smoothness across the axis is not assumed. The
covariant transformation law is re-proved with only differentiability at the
chosen off-axis point, using the SAME actual tensor and reference connection.

This is an ingredient for transforming locally approximated rough weak pairs.
It is not a rough weak transformation, full-axis theorem, or density result.
Proof-only pinned-runtime API repair: explicitly type membership in the same original open subtype before the dependent-if rewrite. Native verification is tracked separately; all original statements are unchanged.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldLiftRegularity
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldFiberChartContinuity
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261020.NativeContinuousTensorNormalLift
open KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
open KnotHolonomy.ContractRevision20261020.NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverPullbackFields
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverTensorContraction
open KnotHolonomy.ContractRevision20261020.NativeGlobalTangentValues
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantTensor
open KnotHolonomy.ContractRevision20261020.NativeModelCovariantAlgebra
open KnotHolonomy.ContractRevision20261020.NativeCoverCoefficientCurvature
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

private theorem normalTensorComposition_contDiffAt {p : ℕ}
    (R : Model 4 → AdjointModel →L[ℝ] AdjointModel)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (L : Model 4 → Model 4 →L[ℝ] Model 4) (z : Model 4)
    (hR : ContDiffAt ℝ ∞ R z) (hT : ContDiffAt ℝ ∞ T z) (hL : ContDiffAt ℝ ∞ L z) :
    ContDiffAt ℝ ∞ (fun y => actualNormalTensorModelComposition (R y) (T y) (L y)) z := by
  letI : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousMultilinearMap.normedSpace
  letI : NormedAddCommGroup
      ((ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
    ContinuousLinearMap.toNormedAddCommGroup
  have hslots : ContDiffAt ℝ ∞ (fun y => (fun _ : Fin p => L y)) z :=
    contDiffAt_pi.mpr (fun _ => hL)
  have hi : ContDiffAt ℝ ∞
      (fun y => (T y).compContinuousLinearMap (fun _ : Fin p => L y)) z := by
    exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin p => Model 4) (fun _ : Fin p => Model 4) AdjointModel).contDiff.contDiffAt.comp
        z hslots).clm_apply hT
  exact ((ContinuousLinearMap.compContinuousMultilinearMapL
    ℝ (fun _ : Fin p => Model 4) AdjointModel AdjointModel).contDiff.contDiffAt.comp
      z hR).clm_apply hi

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : Geometry E) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

/-- One genuinely smooth field on the actual off-axis covering agrees with the
literal fiber map from the SAME fixed bundle chart on a genuine physical
neighborhood. Only the original smooth-bundle and orbifold-frame laws are
used. In particular the tensor to which this map will be applied may be
rough. -/
private theorem fiberChart_smooth_near (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let O : TopologicalSpace.Opens (Model 4) :=
      ⟨OffAxisSource (G := G) nu C.chart, C.offAxis_open⟩
    ∃ U : Set (ASDGeometry.Complement G), IsOpen U ∧ a ∈ U ∧
      U ⊆ (trivializationAt AdjointModel (Fiber E) a).baseSet ∧
      ∃ Q : O → AdjointModel →L[ℝ] AdjointModel,
      ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞ Q ∧
        ∀ z : O, coverPoint nu C.chart z ∈ U →
          actualOrbifoldFiberChartMap E J C a z = Q z := by
  letI := G.ambientCharts; letI := G.ambientManifold; letI := G.ambientT2
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let O : TopologicalSpace.Opens (Model 4) :=
    ⟨OffAxisSource (G := G) nu C.chart, C.offAxis_open⟩
  let e := trivializationAt AdjointModel (Fiber E) a
  let b := ASDDomains.coefficientBasis
  obtain ⟨σ, hσ, hσnear⟩ := exists_globalBundleConstants (n := 4)
    (M := ASDGeometry.Complement G) AdjointModel (V := Fiber E) a
    (b : Fin ASDDomains.coefficientDimension → AdjointModel)
  have hσsmooth (i : Fin ASDDomains.coefficientDimension) : SmoothSection E J (σ i) := hσ i
  let L (i : Fin ASDDomains.coefficientDimension) : AdjointModel →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap
  let Q (z : O) : AdjointModel →L[ℝ] AdjointModel :=
    ∑ i : Fin ASDDomains.coefficientDimension,
      (L i).smulRight (C.fiberIsometry z (σ i (coverPoint nu C.chart z)))
  have hQ : ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞ Q := by
    apply ContMDiff.sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ AdjointModel AdjointModel (L i)).contDiff.comp_contMDiff
      (actualOrbifoldLift_contMDiff E J C (σ i) (hσsmooth i))
  obtain ⟨U, hUsub, hU, haU⟩ := mem_nhds_iff.mp hσnear
  refine ⟨U, hU, haU, fun x hx => (hUsub hx).1, Q, hQ, ?_⟩
  intro z hz
  have hcol (i : Fin ASDDomains.coefficientDimension) :
      e.symmL ℝ (coverPoint nu C.chart z) (b i) = σ i (coverPoint nu C.chart z) := by
    rw [← (hUsub hz).2 i,
      ← e.continuousLinearMapAt_apply_of_mem ℝ (hUsub hz).1,
      e.symmL_continuousLinearMapAt (hUsub hz).1]
  apply ContinuousLinearMap.ext
  intro A
  have hsum : C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) A) =
      ∑ i : Fin ASDDomains.coefficientDimension,
        b.repr A i • C.fiberIsometry z (σ i (coverPoint nu C.chart z)) := by
    calc
      C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) A) =
          C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z)
            (∑ i : Fin ASDDomains.coefficientDimension, b.repr A i • b i)) :=
        congrArg (fun v => C.fiberIsometry z (e.symmL ℝ (coverPoint nu C.chart z) v))
          (b.sum_repr A).symm
      _ = _ := by simp only [map_sum, map_smul, hcol]
  simpa only [Q, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    actualOrbifoldFiberChartMap_apply] using hsum


/-- Public reuse of the same proved local fiber-chart smoothness statement.
The original private supplier and all of its hypotheses are unchanged. -/
theorem actualFiberChart_smooth_near (a : ASDGeometry.Complement G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let O : TopologicalSpace.Opens (Model 4) :=
      ⟨OffAxisSource (G := G) nu C.chart, C.offAxis_open⟩
    ∃ U : Set (ASDGeometry.Complement G), IsOpen U ∧ a ∈ U ∧
      U ⊆ (trivializationAt AdjointModel (Fiber E) a).baseSet ∧
      ∃ Q : O → AdjointModel →L[ℝ] AdjointModel,
      ContMDiff 𝓘(ℝ, Model 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞ Q ∧
        ∀ z : O, coverPoint nu C.chart z ∈ U →
          actualOrbifoldFiberChartMap E J C a z = Q z :=
  fiberChart_smooth_near E J C a

#print axioms actualFiberChart_smooth_near

/-- The literal lift of an ordinary smooth actual tensor is smooth on
its genuine off-axis source. No smoothness at the normal axis is claimed. -/
theorem actualTensorLift_contDiffOn_offAxis {p : ℕ} (T : CovariantTensor E p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := G) nu C.chart) (v : Fin p → Model 4),
      f z.val v = C.fiberIsometry z (T (coverPoint nu C.chart z)
        (fun j => coverTangent nu C.chart z (v j)))) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    SmoothTensor AdjointModel T →
      ContDiffOn ℝ ∞ f (OffAxisSource (G := G) nu C.chart) := by
  classical
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro hT z hz
  let O : TopologicalSpace.Opens (Model 4) := ⟨OffAxisSource (G := G) nu C.chart, C.offAxis_open⟩
  let z₀ : O := ⟨z, hz⟩
  let a := coverPoint nu C.chart z₀
  let b := ASDDomains.coefficientBasis
  let c (index : Fin p → Fin 4) (out : Fin ASDDomains.coefficientDimension) :=
    tensorCoefficient AdjointModel b T a index out
  obtain ⟨U, hU, haU, hUbase, Q, hQ, hQeq⟩ := fiberChart_smooth_near E J C a
  let R (w : Model 4) : AdjointModel →L[ℝ] AdjointModel :=
    if hw : w ∈ (O : Set (Model 4)) then Q ⟨w, hw⟩ else 0
  have hRsub : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, AdjointModel →L[ℝ] AdjointModel) ∞
      (fun w : O => R w.val) z₀ := by
    apply (hQ z₀).congr_of_eventuallyEq
    exact Eventually.of_forall (fun w => by
      dsimp only [R]
      rw [dif_pos (show w.val ∈ (O : Set (Model 4)) from w.property)])
  have hR : ContDiffAt ℝ ∞ R z := (contMDiffAt_subtype_iff.mp hRsub).contDiffAt
  have hc : ContDiffOn ℝ ∞ (nativeScalarChartModel AdjointModel b c)
      (chartDomain AdjointModel (V := Fiber E) a) := by
    apply actualModelTensorFromCoefficients_contDiffOn
    intro index
    apply ContDiffOn.sum
    intro out _
    exact (nativeSmoothTensorCoefficient_contDiffOn AdjointModel b T hT a index out).smul
      contDiffOn_const
  have hcoord : coverCoordinates E C a z = extChartAt (𝓡 4) a a := by
    change extChartAt (𝓡 4) a (coverBaseExtension E C a z₀.val) = _
    rw [coverBaseExtension_apply]
  have hzcoord : coverCoordinates E C a z ∈ chartDomain AdjointModel (V := Fiber E) a := by
    rw [hcoord]
    exact nativeTensorChartBase_chart_mem AdjointModel a a
      (nativeTensorChartBase_self AdjointModel a)
  have hcoordSmooth := coverCoordinates_contDiffAt E C a z₀ (mem_extChartAt_source a)
  have hmodel : ContDiffAt ℝ ∞
      (fun w => nativeScalarChartModel AdjointModel b c (coverCoordinates E C a w)) z :=
    (hc.contDiffAt ((nativeWeakChartDomain_isOpen AdjointModel a).mem_nhds hzcoord)).comp
      z hcoordSmooth
  have hD : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (coverCoordinates E C a) w) z :=
    hcoordSmooth.fderiv_right (by simp)
  have hsmooth := normalTensorComposition_contDiffAt R
    (fun w => nativeScalarChartModel AdjointModel b c (coverCoordinates E C a w))
    (fun w => fderiv ℝ (coverCoordinates E C a) w) z hR hmodel hD
  apply ContDiffAt.contDiffWithinAt
  apply hsmooth.congr_of_eventuallyEq
  have hbase : ContinuousAt (coverBaseExtension E C a) z :=
    (coverBaseExtension_contMDiffAt E C a z₀).continuousAt
  have hbaseA : coverBaseExtension E C a z = a := coverBaseExtension_apply E C a z₀
  have hnear : ∀ᶠ w in 𝓝 z,
      coverBaseExtension E C a w ∈ U ∩ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) a := by
    apply hbase.eventually
    rw [hbaseA]
    exact (hU.inter (nativeTensorChartBase_isOpen AdjointModel a)).mem_nhds
      ⟨haU, nativeTensorChartBase_self AdjointModel a⟩
  filter_upwards [C.offAxis_open.mem_nhds hz, hnear] with w hw hwu
  let zz : O := ⟨w, hw⟩
  have hbasew : coverBaseExtension E C a w = coverPoint nu C.chart zz :=
    coverBaseExtension_apply E C a zz
  rw [hbasew] at hwu
  have hRw : R w = actualOrbifoldFiberChartMap E J C a zz := by
    rw [show R w = Q zz by
      dsimp only [R]
      rw [dif_pos (show w ∈ (O : Set (Model 4)) from hw)]]
    exact (hQeq zz hwu.1).symm
  have hcoordw : coverCoordinates E C a w =
      extChartAt (𝓡 4) a (coverPoint nu C.chart zz) := by
    change extChartAt (𝓡 4) a (coverBaseExtension E C a w) = _
    rw [hbasew]
  have hmodelw := nativeFixedChartModelTensor_eq_scalarModel AdjointModel b a T c
    (extChartAt (𝓡 4) a (coverPoint nu C.chart zz))
    (nativeTensorChartBase_chart_mem AdjointModel a _ hwu.2) (fun _ _ => rfl)
  rw [(extChartAt (𝓡 4) a).left_inv hwu.2.1] at hmodelw
  symm
  rw [hRw, hcoordw, ← hmodelw]
  exact actualTensorLift_fixedChart E J C T f heq a zz hwu.2

variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

include hS in
/-- The original exact coordinate proof needs differentiability only at
the chosen off-axis point. It does not need smoothness through the axis. -/
theorem actualReferenceCoverCovariantTensor_eq_of_differentiableAt {p : ℕ} (s : Completion.Surface d)
    (q₀ : ASDGeometry.Complement S.completion) (T : CovariantTensor S.bundle p)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (heq : ∀ (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (v : Fin p → Model 4), f z.val v = (S.atlas.charts s).fiberIsometry z
        (T (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j)))) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
      (hfz : DifferentiableAt ℝ f z.val) (v : Fin (p+1) → Model 4),
      actualReferenceCoverCovariantTensor S hS s f z.val v = (S.atlas.charts s).fiberIsometry z
        (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT
          (coverPoint nu (S.atlas.charts s).chart z)
          (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT z hfz v
  let q := coverPoint nu (S.atlas.charts s).chart z
  let I := (S.atlas.charts s).fiberIsometry z
  let P : ContinuousMultilinearMap ℝ (fun _ : Fin (p+1) => Model 4) AdjointModel :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
      ((nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q).compContinuousLinearMap
        (fun _ => coverTangent nu (S.atlas.charts s).chart z))
  have hmaps : actualReferenceCoverCovariantTensor S hS s f z.val = P := by
    apply actualModelTensor_ext_basis
    intro index
    let e : Fin (p+1) → Model 4 := fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)
    obtain ⟨X,hXs,hXvalue⟩ := exists_globalSmoothTangentValues q
      (fun j : Fin (p+1) => coverTangent nu (S.atlas.charts s).chart z (e j))
    let base := coverBaseExtension S.bundle (S.atlas.charts s) q₀
    let Y : Fin (p+1) → VectorField (n := 4) (M := Model 4) :=
      fun j => _root_.VectorField.mpullback (𝓡 4) (𝓡 4) base (X j)
    have hy (j : Fin (p+1)) : Y j z.val = e j :=
      actualAtlasCover_mpullback_eq_of_value S hS s q₀ z (e j) (X j) (hXvalue j)
    have hY (j : Fin (p+1)) : DifferentiableAt ℝ (Y j) z.val :=
      (actualAtlasCover_mpullback_contDiffAt S hS s q₀ z (X j) (hXs j q)).differentiableAt (by simp)
    have hmodel := actualModelCovariantTensor_basis_moving_fields
      (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) f z.val
      index Y hy hfz hY
    have hdirection := actualAtlasCover_covariant_contraction S hS s q₀ T f heq z (e 0) hT
      (fun j : Fin p => X j.succ) (fun j => hXs j.succ)
    change I (S.nativeAdjoint.val
        (fun q => T q (fun j : Fin p => X j.succ q)) q
        (coverTangent nu (S.atlas.charts s).chart z (e 0))) =
      fderiv ℝ (fun y => f y (fun j : Fin p => Y j.succ y)) z.val (e 0) +
        referenceCoverCoefficients S hS s z.val (e 0)
          (f z.val (fun j : Fin p => Y j.succ z.val)) at hdirection
    have hcorr (slot : Fin p) :
        f z.val (Function.update (fun j : Fin p => Y j.succ z.val) slot
          (leviCivitaFormula (actualAtlasCoverSmoothMetric S hS s) (Y slot.succ) (Y 0) z.val)) =
        I (T q (Function.update (fun j : Fin p => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q))) := by
      rw [heq z]
      congr 1
      apply congrArg (T q)
      funext j
      by_cases hj : j = slot
      · subst j
        simp only [Function.update_self]
        exact actualAtlasCover_mpullback_leviCivita S hS s q₀ z (X 0) (X slot.succ)
          (hXs 0 q) (hXs slot.succ q)
      · simp only [Function.update_of_ne hj]
        exact actualAtlasCover_mpullback_apply S hS s q₀ z (X j.succ)
    have hn := nativeCovariantTensor_on_differentiable_fields AdjointModel S.metricData.metric
      S.nativeAdjoint.val T hT X q (fun j => (hXs j q).mdifferentiableAt (by simp))
    rw [nativeCovariantStep_eq_action] at hn
    change nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
      (fun j => X j q) = S.nativeAdjoint.val (fun q => T q (fun j => X j.succ q)) q (X 0 q) -
        ∑ slot : Fin p, T q (Function.update (fun j => X j.succ q) slot
          (leviCivitaFormula S.metricData.metric (X slot.succ) (X 0) q)) at hn
    have hargs : (fun j => X j q) =
        (fun j => coverTangent nu (S.atlas.charts s).chart z (e j)) := funext hXvalue
    rw [hargs,hXvalue 0] at hn
    change actualModelCovariantTensor (actualAtlasCoverSmoothMetric S hS s)
      (referenceCoverCoefficients S hS s) f z.val (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (index j)) =
        I (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT q
          (fun j => coverTangent nu (S.atlas.charts s).chart z (e j)))
    rw [hmodel,hn,map_sub,map_sum]
    simp only [hy] at hdirection ⊢
    rw [hdirection]
    congr 1
    apply Finset.sum_congr rfl
    intro slot hs
    simpa only [hy] using hcorr slot
  exact congrArg (fun A => A v) hmaps


/-- The literal zero extension is only asserted smooth on the open
actual off-axis source; its axis values are not used in this theorem. -/
theorem nativeNormalTensorPullback_contDiffOn_offAxis {p : ℕ}
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    SmoothTensor AdjointModel T →
      ContDiffOn ℝ ∞ (nativeNormalTensorPullback S s T)
        (OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT
  exact actualTensorLift_contDiffOn_offAxis S.bundle S.adjoint (S.atlas.charts s) T
    (nativeNormalTensorPullback S s T) (nativeNormalTensorPullback_offAxis S s T) hT

/-- The literal lift of the SAME original native covariant derivative
is the actual model covariant derivative of that same literal tensor lift.
The statement is off-axis and does not add a full-cover smoothness premise. -/
theorem nativeNormalTensorPullback_covariant {p : ℕ}
    (s : Completion.Surface d) (T : CovariantTensor S.bundle p) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∀ (hT : SmoothTensor AdjointModel T)
      (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      actualReferenceCoverCovariantTensor S hS s (nativeNormalTensorPullback S s T) z.val =
        nativeNormalTensorPullback S s
          (nativeCovariantTensor AdjointModel S.metricData.metric S.nativeAdjoint.val T hT) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  intro hT z
  have hf := nativeNormalTensorPullback_contDiffOn_offAxis S s T hT
  have hdf : DifferentiableAt ℝ (nativeNormalTensorPullback S s T) z.val :=
    (hf.contDiffAt ((S.atlas.charts s).offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  apply ContinuousMultilinearMap.ext
  intro v
  rw [nativeNormalTensorPullback_offAxis]
  exact actualReferenceCoverCovariantTensor_eq_of_differentiableAt S hS s
    (coverPoint nu (S.atlas.charts s).chart z) T
    (nativeNormalTensorPullback S s T) (nativeNormalTensorPullback_offAxis S s T) hT z hdf v

#print axioms actualTensorLift_contDiffOn_offAxis
#print axioms actualReferenceCoverCovariantTensor_eq_of_differentiableAt
#print axioms nativeNormalTensorPullback_contDiffOn_offAxis
#print axioms nativeNormalTensorPullback_covariant

end KnotHolonomy.ContractRevision20261021.SmoothNormalCoverTransport
