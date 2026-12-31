import KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnExtendsToItsActualRim

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open OriginalSameBaselinePullsBackOnItsActualSeamTubes
open OriginalCompletedDiskHasItsNativePositiveEndFlatness
open OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
open OriginalProperSourceCurrentReferenceStokes
open OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
open CompletionNormalMetricSeam CompletionOrientedNormalFrame CompletionNativeEndNormalMetric
open CompletionNormalQuotientTrivialization CompletionNormalQuotientLocalFactory

open CompletionNormalQuotientTransport
open OriginalSeamNativeColumnExtendsToItsActualRim

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamDiskAtZeroRecoversTheCoreNormalDirection

private theorem castDerivativeValue {M : Type} [TopologicalSpace M] [ChartedSpace KnotHolonomy.Dots.SharedGeometry.E4 M]
    {s t : M} (h : s = t) (f : E2 →L[ℝ] TangentSpace (𝓡 4) s) (v : E2) :
    Eq.mp (congrArg (fun x => E2 →L[ℝ] TangentSpace (𝓡 4) x) h) f v = f v := by
  cases h
  rfl

private theorem atCoreDerivative {M X : Type} [TopologicalSpace M] [ChartedSpace KnotHolonomy.Dots.SharedGeometry.E4 M]
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (P : E2 → X) (A : X → M) (S : E2 → M) (p : X) (q : M)
    (hS : S = A ∘ P) (hp : P 0 = p) (hq : S 0 = q)
    (hP : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ P) (hA : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ A)
    (v : E2) :
    Eq.mp (congrArg (fun x => E2 →L[ℝ] TangentSpace (𝓡 4) x) hq)
      (mfderiv 𝓘(ℝ,E2) (𝓡 4) S 0) v =
      mfderiv (𝓡∂ 4) (𝓡 4) A p (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) P 0 v) := by
  rw [castDerivativeValue hq, hS]
  exact mfderiv_comp_apply_of_eq (0 : E2) ((hA p).mdifferentiableAt (by simp))
    ((hP 0).mdifferentiableAt (by simp)) hp v

private theorem sameProjection {S : Type} {M : Type} [TopologicalSpace M] [ChartedSpace KnotHolonomy.Dots.SharedGeometry.E4 M]
    (f : S → M) (Q : ∀ x, TangentSpace (𝓡 4) (f x) →L[ℝ] E2)
    {s t : S} (e : s = t) {x y : KnotHolonomy.Dots.SharedGeometry.E4} (h : x = y) : Q s x = Q t y := by
  cases e
  cases h
  rfl

theorem the_zero_seam_disk_recovers_the_core_normal_direction :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool) (θ : ℝ),
    let s := Circle.exp θ
    let p := properSourceBoundaryCurve d side θ
    let y := Completion.surfaceCore d p
    let w : Circle × Completion.SeamTime d :=
      (s,⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩)
    let L := fun q : CompletedNormalFiber d y =>
      normalComplexCLM (chartSeamInverse d side a w (localQuotientCoordinate d a y q))
    let k := ASDGeometry.endKnot (K := K) side
    let P := fun z : E2 =>
      (if side then globalOuterCollar d else globalInnerCollar d)
        (tubeMap k (s,z),globalCollarTimeZero d)
    let D := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) P 0
    seamSurface d side w = y ∧ P 0 = globalProperTransform d p ∧
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ P ∧
    seamDiskMap d side w = Completion.ambientCore d ∘ P ∧
    (∀ v : E2, seamNormalAmbient d side w v = coreAmbientDerivative d p (D v)) ∧
    (p ∈ goodCorePatch d a → ∀ v : E2,
      L (coreNormalTransport d p ((compactTangentImage d p).mkQ (D v))) =
        Complex.orthonormalBasisOneI.repr.symm v) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side θ s p y w L k P D
  have hzero : -globalCollarWidth d < 0 := neg_lt_zero.mpr (globalCollarWidth_properties d).1
  have hs : seamSurface d side w = y := by
    have h := (the_native_column_extends_to_the_actual_seam_rim d a side).1 θ
    simpa only [dite_eq_left hzero] using h
  have hp : P 0 = globalProperTransform d p := by
    cases side
    · change globalInnerCollar d
        (tubeMap unknotRepresentative (s,0),globalCollarTimeZero d) =
        globalProperTransform d (innerSourceCircle d s)
      rw [tubeMap_zero, ← restrictedInnerSourceCollar_zero, globalProperTransform_inner_collar]
    · change globalOuterCollar d (tubeMap K (s,0),globalCollarTimeZero d) =
        globalProperTransform d (outerSourceCircle d s)
      rw [tubeMap_zero, ← restrictedOuterSourceCollar_zero, globalProperTransform_outer_collar]
  have hP : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ P := by
    have hc : ContMDiff sphereCollarModel (𝓡∂ 4) ∞
        (if side then globalOuterCollar d else globalInnerCollar d) := by
      cases side
      · exact globalInnerCollar_smooth d
      · exact globalOuterCollar_smooth d
    have ht : ContMDiff 𝓘(ℝ,E2) (𝓡 3) ∞ (fun z : E2 => tubeMap k (s,z)) :=
      (tubeMap_contMDiff k).comp ((contMDiff_const (c := s)).prodMk contMDiff_id)
    exact hc.comp (ht.prodMk (contMDiff_const (c := globalCollarTimeZero d)))
  have hdisk : seamDiskMap d side w = Completion.ambientCore d ∘ P := by
    have hz : (w.2 : ℝ) ≤ 0 := le_rfl
    have hc : Completion.compactSeamTime d w.2 hz = globalCollarTimeZero d :=
      Subtype.ext (by change -(0 : ℝ) = 0; exact neg_zero)
    funext z
    cases side
    · change Completion.innerSeam d (tubeMap unknotRepresentative (s,z),w.2) =
        Completion.ambientCore d (globalInnerCollar d (tubeMap unknotRepresentative (s,z),globalCollarTimeZero d))
      rw [Completion.innerSeam,dite_eq_left hz,hc]
    · change Completion.outerSeam d (tubeMap K (s,z),w.2) =
        Completion.ambientCore d (globalOuterCollar d (tubeMap K (s,z),globalCollarTimeZero d))
      rw [Completion.outerSeam,dite_eq_left hz,hc]
  have hd (v : E2) : seamNormalAmbient d side w v = coreAmbientDerivative d p (D v) :=
    atCoreDerivative P (Completion.ambientCore d) (seamDiskMap d side w)
      (globalProperTransform d p) (Completion.surfaceMap d (seamSurface d side w))
      hdisk hp (seamDiskMap_zero d side w) hP G.ambientCore_smooth v
  refine ⟨hs,hp,hP,hdisk,hd,?_⟩
  intro hgood v
  have hy : y ∈ localBaseSet d a := hgood
  have hsw : seamSurface d side w ∈ localBaseSet d a := by rw [hs]; exact hy
  have hq : localQuotientCoordinate d a y
      (coreNormalTransport d p ((compactTangentImage d p).mkQ (D v))) =
      chartSeamLift d side a w v := by
    have hl (q : CompletedNormalFiber d y) :
        localQuotientCoordinate d a y q = localFiberEquiv d a y hy q := by
      simp only [localQuotientCoordinate]
      split
      · rfl
      · rename_i hn
        exact (hn hy).elim
    rw [coreNormalTransport_mkQ, hl]
    change localFiberEquiv d a y hy
        ((completedTangentImage d y).mkQ (coreAmbientDerivative d p (D v))) = _
    rw [localFiberEquiv_mkQ]
    exact sameProjection (Completion.surfaceMap d) (localProjection d a) hs.symm (hd v).symm
  change normalComplexCLM (chartSeamInverse d side a w
      (localQuotientCoordinate d a y (coreNormalTransport d p
        ((compactTangentImage d p).mkQ (D v))))) = _
  rw [hq]
  change normalComplexCLM ((chartSeamLift d side a w).inverse (chartSeamLift d side a w v)) = _
  rw [chartSeamLift_actual d side a w hsw, ContinuousLinearMap.inverse_equiv]
  exact congrArg normalComplexCLM ((chartSeamFrame d side w a hsw).symm_apply_apply v)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool) (θ : ℝ),
    let s := Circle.exp θ
    let p := properSourceBoundaryCurve d side θ
    let y := Completion.surfaceCore d p
    let w : Circle × Completion.SeamTime d :=
      (s,⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩)
    let L := fun q : CompletedNormalFiber d y =>
      normalComplexCLM (chartSeamInverse d side a w (localQuotientCoordinate d a y q))
    let k := ASDGeometry.endKnot (K := K) side
    let P := fun z : E2 =>
      (if side then globalOuterCollar d else globalInnerCollar d)
        (tubeMap k (s,z),globalCollarTimeZero d)
    let D := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) P 0
    seamSurface d side w = y ∧ P 0 = globalProperTransform d p ∧
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ P ∧
    seamDiskMap d side w = Completion.ambientCore d ∘ P ∧
    (∀ v : E2, seamNormalAmbient d side w v = coreAmbientDerivative d p (D v)) ∧
    (p ∈ goodCorePatch d a → ∀ v : E2,
      L (coreNormalTransport d p ((compactTangentImage d p).mkQ (D v))) =
        Complex.orthonormalBasisOneI.repr.symm v) := the_zero_seam_disk_recovers_the_core_normal_direction

end KnotHolonomy.ProofExecution20261113.OriginalSeamDiskAtZeroRecoversTheCoreNormalDirection
