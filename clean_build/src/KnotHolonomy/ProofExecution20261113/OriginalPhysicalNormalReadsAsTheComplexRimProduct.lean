import KnotHolonomy.ProofExecution20261113.OriginalSecondNativeColumnIsThePositiveRimRotation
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
open OriginalPositiveDiskNormalPullsBackOnItsActualRegularProperTransform
open OriginalSecondNativeColumnIsThePositiveRimRotation

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalNormalReadsAsTheComplexRimProduct


private theorem complexExpansion (g f : ℂ) :
    f.re • g + f.im • (Complex.I * g) = g * f := by
  rw [Complex.real_smul, Complex.real_smul]
  calc
    _ = g * ((f.re : ℂ) + (f.im : ℂ) * Complex.I) := by ring
    _ = g * f := by rw [Complex.re_add_im]

theorem the_physical_normal_reads_as_the_complex_rim_product :
∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool),
    let t := fun h : ℝ => if hh : -globalCollarWidth d < h then
        (⟨h,hh⟩ : Completion.SeamTime d)
      else ⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩
    let p := fun z : ℝ × ℝ => (Circle.exp z.1,t z.2)
    let s := fun z => CompletionNormalMetricSeam.seamSurface d side (p z)
    let v := fun z => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (s z)
      (CompletionOrientedNormalFrame.orientedNormalFrame d a 0 (s z))
    let g := fun z => normalComplexCLM
      (CompletionNormalMetricSeam.chartSeamInverse d side a (p z) (v z))
    let γ := fun θ : ℝ => g (θ,0)
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      let r := properSourceBoundaryCurve d side θ
      let y := Completion.surfaceCore d r
      let w : Circle × Completion.SeamTime d :=
        (Circle.exp θ,⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩)
      let L := fun q : CompletedNormalFiber d y =>
        normalComplexCLM (chartSeamInverse d side a w (localQuotientCoordinate d a y q))
      ‖γ θ‖ = 1 ∧
      (∀ f : ℂ, L (normalVector d a y (Complex.orthonormalBasisOneI.repr f)) = γ θ * f) ∧
      (∀ (q : CompletedNormalFiber d y) (f : ℂ),
        normalVector d a y (Complex.orthonormalBasisOneI.repr f) = q → L q = γ θ * f) ∧
      ∀ (hp : d.map (r : E2) ∉ doubleImages d.map) (f : ℂ),
        normalVector d a y (Complex.orthonormalBasisOneI.repr f) =
          coreNormalTransport d r (actualPositiveNormal d r hp) →
        L (coreNormalTransport d r (actualPositiveNormal d r hp)) = γ θ * f := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side t p s v g γ θ hθ r y w L
  obtain ⟨hs,hn,_,hrot⟩ := the_second_native_column_is_the_positive_rim_rotation d a side θ hθ
  have hy : s (θ,0) = y := hs
  have hw : p (θ,0) = w := by
    have ht0 : -globalCollarWidth d < 0 := neg_lt_zero.mpr (globalCollarWidth_properties d).1
    simp [p,w,t,ht0]
  let D := normalComplexCLM.comp
    ((chartSeamInverse d side a w).comp (localQuotientCoordinate d a y))
  have hcol (i : Fin 2) :
      normalComplexCLM (chartSeamInverse d side a (p (θ,0))
        (localQuotientCoordinate d a (s (θ,0)) (orientedNormalFrame d a i (s (θ,0))))) =
      D (orientedNormalFrame d a i y) := by
    change _ = normalComplexCLM (chartSeamInverse d side a w
      (localQuotientCoordinate d a y (orientedNormalFrame d a i y)))
    rw [hy, hw]
  have h0 : D (orientedNormalFrame d a 0 y) = γ θ := (hcol 0).symm
  have h1 : D (orientedNormalFrame d a 1 y) = Complex.I * γ θ :=
    (hcol 1).symm.trans hrot
  have hall (f : ℂ) :
      L (normalVector d a y (Complex.orthonormalBasisOneI.repr f)) = γ θ * f := by
    change D (normalVector d a y (Complex.orthonormalBasisOneI.repr f)) = _
    have he (u : Model 2) : normalVector d a y u =
        u 0 • orientedNormalFrame d a 0 y + u 1 • orientedNormalFrame d a 1 y := by
      simp [normalVector, innerSL_apply_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
    rw [he, map_add, map_smul, map_smul, h0, h1]
    exact complexExpansion (γ θ) f
  have hq (q : CompletedNormalFiber d y) (f : ℂ)
      (he : normalVector d a y (Complex.orthonormalBasisOneI.repr f) = q) :
      L q = γ θ * f := (congrArg L he).symm.trans (hall f)
  exact ⟨hn,hall,hq,fun hp => hq (coreNormalTransport d r (actualPositiveNormal d r hp))⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool),
    let t := fun h : ℝ => if hh : -globalCollarWidth d < h then
        (⟨h,hh⟩ : Completion.SeamTime d)
      else ⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩
    let p := fun z : ℝ × ℝ => (Circle.exp z.1,t z.2)
    let s := fun z => CompletionNormalMetricSeam.seamSurface d side (p z)
    let v := fun z => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (s z)
      (CompletionOrientedNormalFrame.orientedNormalFrame d a 0 (s z))
    let g := fun z => normalComplexCLM
      (CompletionNormalMetricSeam.chartSeamInverse d side a (p z) (v z))
    let γ := fun θ : ℝ => g (θ,0)
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      let r := properSourceBoundaryCurve d side θ
      let y := Completion.surfaceCore d r
      let w : Circle × Completion.SeamTime d :=
        (Circle.exp θ,⟨0,neg_lt_zero.mpr (globalCollarWidth_properties d).1⟩)
      let L := fun q : CompletedNormalFiber d y =>
        normalComplexCLM (chartSeamInverse d side a w (localQuotientCoordinate d a y q))
      ‖γ θ‖ = 1 ∧
      (∀ f : ℂ, L (normalVector d a y (Complex.orthonormalBasisOneI.repr f)) = γ θ * f) ∧
      (∀ (q : CompletedNormalFiber d y) (f : ℂ),
        normalVector d a y (Complex.orthonormalBasisOneI.repr f) = q → L q = γ θ * f) ∧
      ∀ (hp : d.map (r : E2) ∉ doubleImages d.map) (f : ℂ),
        normalVector d a y (Complex.orthonormalBasisOneI.repr f) =
          coreNormalTransport d r (actualPositiveNormal d r hp) →
        L (coreNormalTransport d r (actualPositiveNormal d r hp)) = γ θ * f := the_physical_normal_reads_as_the_complex_rim_product

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalNormalReadsAsTheComplexRimProduct
