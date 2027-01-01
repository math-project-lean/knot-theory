import KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalTraceRows
import KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
import KnotHolonomy.ContractRevision20261029.ActualNormalFourSourceL2

/-!
SOURCE_ONLY: no elaboration, native execution or axiom inspection.

The actual physical translation differentiates to the translated original
endVector. The original product frame therefore maps to the same product
frame at the shifted point. Its already proved orientation sign is reused.
A finite basis-change identity then transports the literal Hodge volume
factor to the fixed original normal cover. No invariance of an arbitrary
atlas, ambient orientation form, or preferred metric frame is assumed.

The final equality is for every physical two-tensor. It includes the
genuine minus scalar row and all three factor-two self-dual rows, with
the original pair order and the same fixed inverse exterior-square map.
It supplies no regularity of a rough pair, and does not yet pass the pair
weak equation to translated compact tests. Its coefficient matrices are
the existing full-axis matrices; the physical identity is off-axis.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSelfDualRows
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndParameterGeometry NativeEndReferenceCalculus
open NativeEndTranslation NativeEndTranslationGeometry NativeEndPhysicalInverse
open NativeEndTranslationSlabs NativeEndParameterMetricTranslation NativeProductEndTangentBasis
open NativeCovariantCalculus NativeMetricCoordinates NativeMetricPullbackTensorNorm NativeMetricTraceBasis
open NativeRiemannianParameterGram NativeTranslatedCoverGradient NativeTensorTraceLast
open NativeNormalCoverTangentBasis NativeNormalCoverSignedDensity NativeNormalCoverHodge
open NativeNormalCoverMetricGram NativeNormalCoverMetricRegularity NativeWeakCurvatureConstruction
open KnotHolonomy.ContractRevision20261021.ActualNormalTraceHodgeCutoffs
open KnotHolonomy.ContractRevision20261021.ActualNormalPrincipalReadout
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualTranslatedNormalJetNorm
open ActualSeamOrientationMatching ActualNormalPhysicalFourRowDictionary
open ActualNormalPhysicalSelfDualRows ActualNormalFourSourceL2 ActualNormalCoulombCoefficients
open ActualFrozenTwoTensorTrace
open KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalTraceRows

section PhysicalEnd
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The source-subtype differential is retained and lifted through its
actual immersion. No identification of that differential with `id` is used. -/
theorem actualPhysicalEndTranslation_endVector
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (p : endSource (G := G) side) (v : TangentSpace Completion.ambientEndModel p.val) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc)
        (endSourcePoint (G := G) side p) (ASDGeometry.endVector G side p.val p.property v) =
      ASDGeometry.endVector G side (nativeEndShift c hc p.val)
        ((nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property) v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let par : endSource (G := G) side → UnitS3 × Completion.PositiveTime := Subtype.val
  have hpar : Injective (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p) :=
    (IsImmersion.of_opens (I := Completion.ambientEndModel) (n := ∞)
      (endSource (G := G) side)).mfderiv_injective (by simp) p
  have hdim : Module.finrank ℝ (TangentSpace Completion.ambientEndModel p) =
      Module.finrank ℝ (TangentSpace Completion.ambientEndModel p.val) := rfl
  have hsurj : Surjective (mfderiv Completion.ambientEndModel Completion.ambientEndModel par p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hpar
  obtain ⟨w,hw⟩ := hsurj v
  have hT := (nativePhysicalEndTranslation_contMDiffAt G side anchor c hc
    (endSourcePoint (G := G) side p) ⟨p.val,rfl⟩).mdifferentiableAt (by simp)
  have hE := ((endSourcePoint_contMDiff (G := G) side) p).mdifferentiableAt (by simp)
  have hcomp : nativePhysicalEndTranslation G side anchor c hc ∘
      endSourcePoint (G := G) side = nativeEndPhysicalMap G side c hc :=
    funext (nativePhysicalEndTranslation_endSourcePoint G side anchor c hc)
  have hd := congrArg (fun L => L w) (mfderiv_comp p hT hE)
  rw [hcomp] at hd
  change mfderiv Completion.ambientEndModel (𝓡 4) (nativeEndPhysicalMap G side c hc) p w =
    mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc)
      (endSourcePoint (G := G) side p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (endSourcePoint (G := G) side) p w) at hd
  rw [nativeEndPhysicalMap_mfderiv,nativeEndSourcePoint_mfderiv,hw,
    nativeEndShift_mfderiv] at hd
  simpa only [Prod.eta] using hd.symm

/-- The fixed patched-cone spatial frame and literal outward time are
transported by the actual derivative. This uses no metric-frame selector. -/
theorem actualPhysicalEndTranslation_productFrame
    (nu : ℕ) (circle0 : Circle) (side : Bool) (anchor : endSource (G := G) side)
    (c : ℝ) (hc : 0 ≤ c) (p : endSource (G := G) side) (i : Fin 4) :
    letI := G.ambientCharts; letI := G.ambientManifold
    mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc)
        (endSourcePoint (G := G) side p)
        (actualProductEndFrame G nu circle0 side p.val p.property i) =
      actualProductEndFrame G nu circle0 side (nativeEndShift c hc p.val)
        ((nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property) i := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hs : actualProductEndSourceFrame G nu circle0 side (nativeEndShift c hc p.val)
      ((nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property) i =
      actualProductEndSourceFrame G nu circle0 side p.val p.property i := by
    rfl
  unfold actualProductEndFrame
  rw [actualPhysicalEndTranslation_endVector G side anchor c hc p,hs]

private theorem hodgeBasisVolume_change (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    (b e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q)) :
    nativeHodgeBasisVolume G g q e =
      nativeHodgeBasisVolume G g q b * (b.toMatrix e).det := by
  have hb := nativeMetricBasisChange_det_ne_zero G g q b
  have he := nativeMetricBasisChange_det_ne_zero G g q e
  have hc : (b.toMatrix e).det * (e.toMatrix (actualMetricBasis g q)).det =
      (b.toMatrix (actualMetricBasis g q)).det := by
    rw [← Matrix.det_mul,Module.Basis.toMatrix_mul_toMatrix]
  unfold nativeHodgeBasisVolume
  apply (div_eq_iff he).mpr
  rw [mul_assoc,hc,div_mul_cancel₀ _ hb]

private theorem translatedEndSource_hodgeBasisVolume
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (p : endSource (G := G) side) (ht : 1 < p.val.2.val)
    (B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (endSourcePoint (G := G) side p)))
    (B' : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (nativeEndPhysicalMap G side c hc p)))
    (hB : letI := G.ambientCharts; letI := G.ambientManifold
      ∀ i, B' i = mfderiv (𝓡 4) (𝓡 4)
        (nativePhysicalEndTranslation G side anchor c hc) (endSourcePoint (G := G) side p) (B i)) :
    nativeHodgeBasisVolume G D.metric (nativeEndPhysicalMap G side c hc p) B' =
      nativeHodgeBasisVolume G D.metric (endSourcePoint (G := G) side p) B := by
  letI := G.ambientCharts; letI := G.ambientManifold
  let p' := nativeEndShift c hc p.val
  have hp' := (nativeEndShift_offAxis_iff G side c hc p.val).mpr p.property
  have ht' := nativeEndShift_tail c hc p.val ht
  let b := actualProductEndTangentBasis G nu (1 : Circle) side p.val p.property D hD ht
  let b' := actualProductEndTangentBasis G nu (1 : Circle) side p' hp' D hD ht'
  let L := mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc)
    (endSourcePoint (G := G) side p)
  have hLb (i : Fin 4) : L (b i) = b' i := by
    dsimp only [L,b,b']
    rw [actualProductEndTangentBasis_apply,actualProductEndTangentBasis_apply]
    exact actualPhysicalEndTranslation_productFrame G nu 1 side anchor c hc p i
  have hmatrix : b'.toMatrix B' = b.toMatrix B := by
    ext i j
    simp only [Module.Basis.toMatrix_apply]
    have hsum : B' j = ∑ a : Fin 4, b.repr (B j) a • b' a := by
      calc
        B' j = L (B j) := hB j
        _ = L (∑ a : Fin 4, b.repr (B j) a • b a) :=
          congrArg L (b.sum_repr (B j)).symm
        _ = _ := by simp only [map_sum,map_smul,hLb]
    rw [hsum]
    exact congrFun (b'.repr_sum_self (fun a => b.repr (B j) a)) i
  have hv : nativeHodgeBasisVolume G D.metric (endSourcePoint (G := G) side p) b =
      if side then 1 else -1 := by
    exact (actualProductEndTangentBasis_volume G nu 1 side p.val p.property D hD ht).trans
      (actualProductEndOrientationSign_value d G nu hD.1 1 side p.val p.property)
  have hv' : nativeHodgeBasisVolume G D.metric (nativeEndPhysicalMap G side c hc p) b' =
      if side then 1 else -1 := by
    exact (actualProductEndTangentBasis_volume G nu 1 side p' hp' D hD ht').trans
      (actualProductEndOrientationSign_value d G nu hD.1 1 side p' hp')
  rw [hodgeBasisVolume_change G D.metric (nativeEndPhysicalMap G side c hc p) b' B',
    hodgeBasisVolume_change G D.metric (endSourcePoint (G := G) side p) b B,hv',hv,hmatrix]

/-- Any actual basis and its derivative-transported basis have the same
original Hodge volume factor. The derivative and fixed original product
orientation supply this conclusion; volume preservation is not an input. -/
theorem actualPhysicalEndTranslation_hodgeBasisVolume
    (nu : ℕ) (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)
    (side : Bool) (anchor : endSource (G := G) side) (c : ℝ) (hc : 0 ≤ c)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ actualEndOpen G side)
    (ht : 1 < actualAttachedTime d q.val)
    (B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q))
    (B' : Module.Basis (Fin 4) ℝ
      (TangentSpace (𝓡 4) (nativePhysicalEndTranslation G side anchor c hc q)))
    (hB : letI := G.ambientCharts; letI := G.ambientManifold
      ∀ i, B' i = mfderiv (𝓡 4) (𝓡 4)
        (nativePhysicalEndTranslation G side anchor c hc) q (B i)) :
    nativeHodgeBasisVolume G D.metric (nativePhysicalEndTranslation G side anchor c hc q) B' =
      nativeHodgeBasisVolume G D.metric q B := by
  letI := G.ambientCharts; letI := G.ambientManifold
  obtain ⟨p,rfl⟩ : ∃ p : endSource (G := G) side,
      endSourcePoint (G := G) side p = q :=
    ⟨nativeEndParameterLift G side anchor q,
      nativeEndParameterLift_base G side anchor q hq⟩
  have hpt : 1 < p.val.2.val := by
    change 1 < actualAttachedTime d (ASDGeometry.openEndMap (d := d) side p.val) at ht
    simpa only [actualAttachedTime_openEnd_all] using ht
  rw [nativePhysicalEndTranslation_endSourcePoint]
  exact translatedEndSource_hodgeBasisVolume G nu D hD side anchor c hc p hpt B B' hB
end PhysicalEnd

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (side : Bool) (anchor : endSource (G := S.completion) side) (c : ℝ) (hc : 0 ≤ c)
  (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
  (hend : (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

/-- The basis is constructed from the actual translated normal parameter
differential, rather than independently selected at its target. -/
def actualTranslatedNormalTangentBasis : Module.Basis (Fin 4) ℝ
    (TangentSpace (𝓡 4) (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  let F := nativeTranslatedCoverBase S side anchor c hc q0 s
  let L := actualParameterTangent S.completion F z.val
  have hL : Bijective L.toLinearMap := actualMetricPullback_bijective_of_positive
    S.metricData.metric (F z.val) L.toLinearMap (by
      intro v hv
      change 0 < S.metricData.metric.tensor (F z.val) (L v) (L v)
      rw [actualTranslatedNormal_parameter_metric S hS side anchor c hc q0 s z hend ht v v]
      exact actualCoverMetricTensor_positive nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val v hv)
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (LinearEquiv.ofBijective L.toLinearMap hL)

private theorem translatedBasis_apply (i : Fin 4) :
    actualTranslatedNormalTangentBasis S hS side anchor c hc q0 s z hend ht i =
      actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s)
        z.val (EuclideanSpace.basisFun (Fin 4) ℝ i) := rfl

theorem actualTranslatedNormalTangentBasis_gram :
    (actualMetricBilinear S.metricData.metric
      (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)).toMatrix
      (actualTranslatedNormalTangentBasis S hS side anchor c hc q0 s z hend ht) =
        actualCoverMetricGram nu (S.metricData.surfaceMetrics s)
          (S.metricData.normalConnections s) z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,translatedBasis_apply,translatedBasis_apply]
  exact actualTranslatedNormal_parameter_metric S hS side anchor c hc q0 s z hend ht _ _

/-- This is exactly the existing smooth full-cover signed density.
Its axis extension is already supplied by the original normal geometry. -/
theorem actualTranslatedNormalTangentBasis_volume :
    nativeHodgeBasisVolume S.completion S.metricData.metric
      (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
      (actualTranslatedNormalTangentBasis S hS side anchor c hc q0 s z hend ht) =
        actualNormalCoverSignedDensity S s z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hb (i : Fin 4) : actualTranslatedNormalTangentBasis S hS side anchor c hc q0 s z hend ht i =
      mfderiv (𝓡 4) (𝓡 4) (nativePhysicalEndTranslation S.completion side anchor c hc)
        (coverPoint nu (S.atlas.charts s).chart z) (actualAtlasCoverTangentBasis S hS s z i) := by
    rw [translatedBasis_apply,actualAtlasCoverTangentBasis_apply]
    exact actualTranslatedNormal_parameterTangent S side anchor c hc q0 s z hend _
  have hv := actualPhysicalEndTranslation_hodgeBasisVolume S.completion nu S.metricData hS.metric
    side anchor c hc (coverPoint nu (S.atlas.charts s).chart z) hend ht
    (actualAtlasCoverTangentBasis S hS s z)
    (actualTranslatedNormalTangentBasis S hS side anchor c hc q0 s z hend ht) hb
  rw [nativeTranslatedCoverBase_apply]
  exact hv.trans (actualNormalCoverSignedDensity_eq_original S hS s z)

include hS hend ht in
/-- Every physical two-form has the same original full-cover Hodge
matrix after the actual translation. No regularity of that form is used. -/
theorem actualTranslatedHodgeAt_coverCoefficients
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : TangentSpace (𝓡 4) (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
      [⋀^Fin 2]→L[ℝ] W) (k : Fin 6) :
    actualTwoFormFrameCoefficient
      (ASDGeometry.hodgeAt S.completion S.metricData.metric
        (nativeTranslatedCoverBase S side anchor c hc q0 s z.val) A)
      (fun i => actualParameterTangent S.completion
        (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)) k =
      ∑ l : Fin 6, actualNormalCoverHodgeCoefficient S s z.val k l •
        actualTwoFormFrameCoefficient A
          (fun i => actualParameterTangent S.completion
            (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val
              (EuclideanSpace.basisFun (Fin 4) ℝ i)) l := by
  have h := congrFun (nativeHodgeAt_basisCoefficients S.completion S.metricData.metric
    (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
    (actualTranslatedNormalTangentBasis S hS side anchor c hc q0 s z hend ht) A) k
  rw [actualTranslatedNormalTangentBasis_volume,actualTranslatedNormalTangentBasis_gram] at h
  simpa only [actualTwoFormFrameCoefficient,translatedBasis_apply,
    actualTwoFormCoefficientHodge,actualTwoFormCoefficientPullback,
    Finset.smul_sum,smul_smul,actualNormalCoverHodgeCoefficient] using h

def actualTranslatedNormalFormCoefficients (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    AdjointModel :=
  actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
    (actualTwoFormFrameCoefficient (F (nativeTranslatedCoverBase S side anchor c hc q0 s z.val))
      (fun i => actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s)
        z.val (EuclideanSpace.basisFun (Fin 4) ℝ i)) k)

private theorem translatedForm_frozen (z0 : Model 4)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
      (F (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
        ![actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s)
            z.val (normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst k)),
          actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s)
            z.val (normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond k))]) =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z0))
        (actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z F) k := by
  let L := actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val
  have hf (i : Fin 4) : L (normalFrozenCoverFrame S s z0 i) =
      fixedMatrixFrame (fun j => L (EuclideanSpace.basisFun (Fin 4) ℝ j))
        (nativeNormalFrozenFrameMatrix S s z0) i := by
    simp only [normalFrozenCoverFrame,fixedMatrixFrame,map_sum,map_smul]
  change actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
    (F (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
      ![L (normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst k)),
        L (normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond k))]) = _
  rw [hf,hf]
  unfold fixedMatrixFrame
  rw [actualTwoForm_matrix_frame_apply]
  exact congrFun (nativeCoefficientMatrixAction_linear_map
    (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z0))
    (actualTwoFormFrameCoefficient (F (nativeTranslatedCoverBase S side anchor c hc q0 s z.val))
      (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i)))
    (actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val).toLinearMap) k

include hS hend ht in
private theorem translatedHodge_normal_cover (F : ASDClosedGraph.TwoForm S.bundle) :
    actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z
      (fun q => ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) =
      nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z.val)
        (actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z F) := by
  funext k
  unfold actualTranslatedNormalFormCoefficients
  rw [actualTranslatedHodgeAt_coverCoefficients S hS side anchor c hc q0 s z hend ht]
  simp only [nativeCoefficientMatrixAction,map_sum,map_smul]

include hS hend ht in
/-- The original factor two, literal self-dual tensor and fixed exterior
matrix are all retained. The same full-cover matrix works for every c. -/
theorem actualTranslatedPhysicalSelfDual_normal_frozen (z0 : Model 4)
    (F : ASDClosedGraph.TwoForm S.bundle) (k : Fin 6) :
    actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
      ((2 : ℝ) • (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F
        (nativeTranslatedCoverBase S side anchor c hc q0 s z.val))
        ![actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s)
            z.val (normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst k)),
          actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s)
            z.val (normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond k))]) =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z0))
        (actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z F +
          nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z.val)
            (actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z F)) k := by
  let q := nativeTranslatedCoverBase S side anchor c hc q0 s z.val
  let L := actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val
  let v := ![L (normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst k)),
    L (normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond k))]
  change actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
    ((2 : ℝ) • ((1/2 : ℝ) • (F q v + (ASDGeometry.hodgeAt S.completion S.metricData.metric q (F q)) v))) = _
  rw [smul_smul,show (2 : ℝ) * (1/2) = 1 by norm_num,one_smul,map_add]
  rw [translatedForm_frozen S side anchor c hc q0 s z z0 F k,
    translatedForm_frozen S side anchor c hc q0 s z z0
      (fun p => ASDGeometry.hodgeAt S.completion S.metricData.metric p (F p)) k,
    translatedHodge_normal_cover S hS side anchor c hc q0 s z hend ht F,
    nativeCoefficientMatrixAction_map_add]
  rfl

private theorem translatedAlternating_inverse (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2) :
    nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z0))
      (alternatingJetCoefficients (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T
        z.val ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j])) =
      actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z (nativeTensorExteriorOutput S.bundle T) := by
  let L := actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val
  let I := actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
  have hslot (i j : Fin 4) : actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
      ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] =
      I (T (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
        ![L (normalFrozenCoverFrame S s z0 i),L (normalFrozenCoverFrame S s z0 j)]) := by
    change I (T (nativeTranslatedCoverBase S side anchor c hc q0 s z.val)
      (fun a : Fin 2 => L (![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j] a))) = _
    rw [nativeTrace_twoTuple_map]
  have he : alternatingJetCoefficients (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T
      z.val ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z0))
        (actualTranslatedNormalFormCoefficients S side anchor c hc q0 s z (nativeTensorExteriorOutput S.bundle T)) := by
    funext k
    have h := translatedForm_frozen S side anchor c hc q0 s z z0 (nativeTensorExteriorOutput S.bundle T) k
    simpa only [alternatingJetCoefficients,hslot,nativeTensorExteriorOutput,
      antisymmetricDerivative_apply,map_sub] using h
  rw [he,← nativeCoefficientMatrixAction_mul,
    nativeExteriorTwoMatrix_inverse _ _ (nativeNormalFrozenFrame_matrix_inverse S s z0 hz0).1,
    nativeCoefficientMatrixAction_one]

include hS hend ht in
/-- All four literal translated physical output rows have the existing
fixed normal principal readout. This is pointwise off-axis; no completed
pair equation, high jet, or global regularity is assumed or concluded. -/
theorem actualTranslatedNormalTensorOutput_fourRows (z0 : Model 4)
    (hz0 : z0 ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (T : CovariantTensor S.bundle 2) (r : Fin 4) :
    actualNormalTensorSourceRows S s z0
      (actualTranslatedNormalTensor S side anchor c hc q0 s (nativeTensorTraceLast S.metricData.metric T))
      (actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T)) r z.val =
      actualCoulombTargetSign r • normalFourJetReadout S s z0 z.val
        (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
          ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j]) r := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  refine Fin.cases ?_ (fun k => ?_) r
  · change -(actualTranslatedNormalTensor S side anchor c hc q0 s
      (nativeTensorTraceLast S.metricData.metric T) z.val ![]) = _
    exact actualTranslatedNormalTrace_signed_row S hS side anchor c hc q0 s z0 hz0 T z hend ht
  · simp only [actualNormalTensorSourceRows,Fin.cases_succ,actualCoulombTargetSign,
      Fin.succ_ne_zero,ite_false,one_smul]
    change (2 : ℝ) • actualTranslatedNormalTensor S side anchor c hc q0 s
        (nativeTensorSelfDualOutput S.bundle S.metricData.metric T) z.val
        ![normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k)),
          normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))] =
      nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameMatrix S s z0))
        (nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z0))
            (alternatingJetCoefficients (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
              ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j])) +
          nativeCoefficientMatrixAction (actualNormalCoverHodgeCoefficient S s z.val)
            (nativeCoefficientMatrixAction (nativeExteriorTwoMatrix (nativeNormalFrozenFrameInverse S s z0))
              (alternatingJetCoefficients (fun i j => actualTranslatedNormalTensor S side anchor c hc q0 s T z.val
                ![normalFrozenCoverFrame S s z0 i,normalFrozenCoverFrame S s z0 j])))) (fourRowLowIndex k)
    rw [translatedAlternating_inverse S side anchor c hc q0 s z z0 hz0 T]
    let F := ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (nativeTensorExteriorOutput S.bundle T)
    let q := nativeTranslatedCoverBase S side anchor c hc q0 s z.val
    let L := actualParameterTangent S.completion (nativeTranslatedCoverBase S side anchor c hc q0 s) z.val
    change (2 : ℝ) • actualTranslatedNormalFiberMap S side anchor c hc q0 s z.val
      (F q (fun a : Fin 2 => L (![normalFrozenCoverFrame S s z0 (ASDGeometry.pairFirst (fourRowLowIndex k)),
        normalFrozenCoverFrame S s z0 (ASDGeometry.pairSecond (fourRowLowIndex k))] a))) = _
    rw [nativeTrace_twoTuple_map]
    simpa only [map_smul] using actualTranslatedPhysicalSelfDual_normal_frozen S hS side anchor c hc q0 s z hend ht
      z0 (nativeTensorExteriorOutput S.bundle T) (fourRowLowIndex k)

#print axioms actualPhysicalEndTranslation_endVector
#print axioms actualPhysicalEndTranslation_productFrame
#print axioms actualPhysicalEndTranslation_hodgeBasisVolume
#print axioms actualTranslatedNormalTangentBasis_gram
#print axioms actualTranslatedNormalTangentBasis_volume
#print axioms actualTranslatedHodgeAt_coverCoefficients
#print axioms actualTranslatedPhysicalSelfDual_normal_frozen
#print axioms actualTranslatedNormalTensorOutput_fourRows

end KnotHolonomy.ContractRevision20261030.ActualTranslatedNormalSelfDualRows
end
