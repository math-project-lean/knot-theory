import KnotHolonomy.ProofExecution20261113.OriginalSeamDiskAtZeroRecoversTheCoreNormalDirection
import KnotHolonomy.ProofExecution20261113.OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform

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
open OriginalSeamDiskAtZeroRecoversTheCoreNormalDirection OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamRimReadsTheActualDiskNormalCoordinates

private theorem blowdownDirection {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (P : E2 → X) (B : X → KnotHolonomy.Dots.SharedGeometry.E4) (p : X) (hp : P 0 = p)
    (hP : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ P)
    (hB : ContMDiff (𝓡∂ 4) 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) ∞ B) (v : E2) :
    mvfderiv (𝓡∂ 4) B p (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) P 0 v) =
      fderiv ℝ (B ∘ P) 0 v := by
  have h := mvfderiv_comp_apply_of_eq (0 : E2) ((hB p).mdifferentiableAt (by simp))
    ((hP 0).mdifferentiableAt (by simp)) hp v
  rw [mvfderiv_eq_fderiv] at h
  exact h.symm

private theorem chartScaledDirection (H : KnotHolonomy.Dots.SharedGeometry.E4 → KnotHolonomy.Dots.SharedGeometry.E4) (r : ℝ) (hH : ContDiff ℝ ∞ H)
    (f : E2 → KnotHolonomy.Dots.SharedGeometry.E4) (L : E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4) (hf : HasFDerivAt f L 0)
    (x : KnotHolonomy.Dots.SharedGeometry.E4) (hx : f 0 = x) (v : E2) :
    fderiv ℝ (fun z => H (r • f z)) 0 v =
      fderiv ℝ (fun y => H (r • y)) x (L v) := by
  have hg : DifferentiableAt ℝ (fun y : KnotHolonomy.Dots.SharedGeometry.E4 => H (r • y)) (f 0) :=
    (hH.differentiable (by simp) _).comp _ (differentiableAt_id.const_smul r)
  have h := hg.hasFDerivAt.comp 0 hf
  rw [← hx]
  exact congrArg (fun D : E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 => D v) h.fderiv

theorem the_seam_rim_reads_the_actual_disk_normal_coordinates :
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
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let W := fun v : E2 => if side then normalDirectionsCLM K s v else
      fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
        (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)
    let A := LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    d.map (p : E2) ∉ doubleImages d.map ∧
    (p ∈ goodCorePatch d a → ∀ (hp : d.map (p : E2) ∉ doubleImages d.map) (v : E2),
      A.mkQ (W v) = A.mkQ (Fr (p : E2) (basis2 0)) →
        L (coreNormalTransport d p (actualPositiveNormal d p hp)) =
          Complex.orthonormalBasisOneI.repr.symm v) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side θ s p y w L Fr g W A
  have hbd : p ∈ (𝓡∂ 2).boundary (PuncturedSource d) := by
    rw [← source_boundary_parametrizations]
    cases side
    · exact Or.inr ⟨s,rfl⟩
    · exact Or.inl ⟨s,rfl⟩
  have hreg : d.map (p : E2) ∉ doubleImages d.map := by
    intro h
    have hi : (𝓡∂ 4).IsInteriorPoint (puncturedMap d p) :=
      (puncturedSpace_isInteriorPoint_iff d _).mpr (double_image_mem_punctured_interior d h)
    rw [← puncturedMap_boundary_preimage] at hbd
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).mp hi hbd
  refine ⟨hreg,?_⟩
  intro hgood hp v hQ
  let k := ASDGeometry.endKnot (K := K) side
  let P := fun z : E2 =>
    (if side then globalOuterCollar d else globalInnerCollar d)
      (tubeMap k (s,z),globalCollarTimeZero d)
  let D := mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) P 0
  obtain ⟨_,hP0,hPs,_,_,hread⟩ := the_zero_seam_disk_recovers_the_core_normal_direction d a side θ
  have hd : blowdownDifferential d p (D v) = fderiv ℝ (globalBlowdown d ∘ P) 0 v :=
    blowdownDirection P (globalBlowdown d) (globalProperTransform d p)
      hP0 hPs (globalBlowdown_smooth d) v
  have hscale : fderiv ℝ (globalBlowdown d ∘ P) 0 v = W v := by
    cases side
    · have hval : globalBlowdown d ∘ P =
          (fun z : E2 => g.chart (g.radius • ambientTube unknotRepresentative (s,z))) := by
        funext z
        let x := tubeMap unknotRepresentative (s,z)
        have he : globalBlowdownToShell d (globalInnerCollar d (x,globalCollarTimeZero d)) =
            innerSphereMap d x := by
          rw [globalInnerCollar_blowdown]
          exact innerShellCollar_zero d x
        exact congrArg (fun q : PuncturedSpace d => (q : KnotHolonomy.Dots.SharedGeometry.E4)) he
      rw [hval]
      exact chartScaledDirection g.chart g.radius g.smooth
        (fun z => ambientTube unknotRepresentative (s,z)) _
        (ambientTube_hasFDerivAt_fiber_zero unknotRepresentative s)
        (ambientKnot unknotRepresentative s) (ambientTube_zero unknotRepresentative s) v
    · have hval : globalBlowdown d ∘ P = (fun z : E2 => ambientTube K (s,z)) := by
        funext z
        let x := tubeMap K (s,z)
        have he : globalBlowdownToShell d (globalOuterCollar d (x,globalCollarTimeZero d)) =
            outerSphereMap d x := by
          rw [globalOuterCollar_blowdown]
          exact outerShellCollar_zero d x
        exact congrArg (fun q : PuncturedSpace d => (q : KnotHolonomy.Dots.SharedGeometry.E4)) he
      rw [hval]
      exact congrArg (fun F : E2 →L[ℝ] KnotHolonomy.Dots.SharedGeometry.E4 => F v)
        (ambientTube_hasFDerivAt_fiber_zero K s).fderiv
  obtain ⟨hbl,hfr,_⟩ :=
    the_regular_normal_blowdown_reads_the_original_differential_and_positive_vector d p hp
  have hv : (compactTangentImage d p).mkQ (D v) = actualPositiveNormal d p hp := by
    apply (normalBlowdown d p hp).injective
    exact (hbl (D v)).trans
      ((congrArg A.mkQ (hd.trans hscale)).trans (hQ.trans hfr.symm))
  rw [← hv]
  exact hread hgood v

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
    let Fr := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let g := punctureGeometry d
    let W := fun v : E2 => if side then normalDirectionsCLM K s v else
      fderiv ℝ (fun x : KnotHolonomy.Dots.SharedGeometry.E4 => g.chart (g.radius • x))
        (ambientKnot unknotRepresentative s) (normalDirectionsCLM unknotRepresentative s v)
    let A := LinearMap.range (fderiv ℝ d.map (p : E2)).toLinearMap
    d.map (p : E2) ∉ doubleImages d.map ∧
    (p ∈ goodCorePatch d a → ∀ (hp : d.map (p : E2) ∉ doubleImages d.map) (v : E2),
      A.mkQ (W v) = A.mkQ (Fr (p : E2) (basis2 0)) →
        L (coreNormalTransport d p (actualPositiveNormal d p hp)) =
          Complex.orthonormalBasisOneI.repr.symm v) := the_seam_rim_reads_the_actual_disk_normal_coordinates

end KnotHolonomy.ProofExecution20261113.OriginalSeamRimReadsTheActualDiskNormalCoordinates
