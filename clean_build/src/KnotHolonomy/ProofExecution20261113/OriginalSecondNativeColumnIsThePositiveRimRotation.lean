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

open OriginalSeamNativeColumnExtendsToItsActualRim

namespace KnotHolonomy.ProofExecution20261113.OriginalSecondNativeColumnIsThePositiveRimRotation

open private inverseTransport from KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnExtendsToItsActualRim
open private actual_columns_order from KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection

private theorem columnLimit (g h : ℝ × ℝ → ℂ) (θ : ℝ)
    (hg : ContDiffAt ℝ ∞ g (θ,0)) (hh : ContDiffAt ℝ ∞ h (θ,0))
    (he : ∀ᶠ z in 𝓝 (θ,(0 : ℝ)), 0 < z.2 → h z = Complex.I * g z) :
    h (θ,0) = Complex.I * g (θ,0) := by
  have ht : Tendsto (fun r : ℝ => (θ,r)) (𝓝[>] 0) (𝓝 (θ,(0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hh.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp ht))
  filter_upwards [ht.eventually he, self_mem_nhdsWithin] with r hr hp using hr hp

private theorem columnRotation (a b : ℝ) :
    ((-b : ℝ) : ℂ) + (a : ℂ) * Complex.I = Complex.I * ((a : ℂ) + (b : ℂ) * Complex.I) := by
  rw [Complex.ofReal_neg, mul_add, ← mul_assoc, mul_comm Complex.I (b : ℂ),
    mul_assoc, Complex.I_mul_I]
  ring

private theorem secondLocalColumn :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ a : Completion.Surface d,
      ContMDiffOn (𝓡 2) 𝓘(ℝ,Model 2) ∞
        (fun y => localQuotientCoordinate d a y (orientedNormalFrame d a 1 y))
        (localBaseSet d a) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let := CompletionNormalFiberBundle.normalFiberBundle d
  let := CompletionNormalVectorBundle.normalVectorBundle d
  let : ContMDiffVectorBundle ∞ (Model 2) (CompletionNormalQuotientTransport.CompletedNormalFiber d) (𝓡 2) := by
    constructor
    intro e e' he he'
    obtain ⟨a, rfl⟩ := (show e ∈ Set.range
      (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
        MemTrivializationAtlas.out (e := e))
    obtain ⟨b, rfl⟩ := (show e' ∈ Set.range
      (CompletionNormalQuotientTrivialization.quotientTrivialization d) from
        MemTrivializationAtlas.out (e := e'))
    exact CompletionNormalVectorBundle.actualCoordChange_smoothOn d a b
  let e := quotientTrivialization d a
  let := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  have he : MapsTo (fun y => Bundle.TotalSpace.mk' (Model 2) y
      (orientedNormalFrame d a 1 y)) (localBaseSet d a) e.source := by
    intro y hy
    exact hy
  exact ((e.contMDiffOn_iff he).mp ((orientedNormalFrame_spec d a).1 1)).2

private theorem positiveSecondColumn :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ (a : Completion.Surface d) (side : Bool) (q : Circle × Completion.PositiveTime),
    let w := (q.1, positiveToSeam d q.2)
    let y := seamSurface d side w
    let A := nativeTransition d a side q
    y ∈ localBaseSet d a →
    let z := normalComplexCLM (chartSeamInverse d side a w
      (localQuotientCoordinate d a y (orientedNormalFrame d a 1 y)))
    z = Complex.I * ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  intro a side q
  let w := (q.1,positiveToSeam d q.2)
  let y := seamSurface d side w
  let A := nativeTransition d a side q
  intro hy
  have e : y = endSurface d side q := seamSurface_positive d side q
  have hy' : endSurface d side q ∈ localBaseSet d a := e ▸ hy
  let F := orientedNormalFrame d a 1
  have htransport : (seamNormalFrame d side w).symm (F y) =
      (endNormalFrame d side q).symm (F (endSurface d side q)) :=
    inverseTransport (Q := CompletionNormalQuotientTransport.CompletedNormalFiber d)
      e (seamNormalFrame d side w) (endNormalFrame d side q)
      (seamNormalLift_positive d side q) F
  have hcoord : chartSeamInverse d side a w (localQuotientCoordinate d a y (F y)) =
      (endNormalFrame d side q).symm (F (endSurface d side q)) := by
    change (chartSeamLift d side a w).inverse (localQuotientCoordinate d a y (F y)) = _
    rw [← htransport, chartSeamLift_actual d side a w hy, ContinuousLinearMap.inverse_equiv]
    have hlocal : localQuotientCoordinate d a y (F y) = localFiberEquiv d a y hy (F y) := by
      unfold localQuotientCoordinate
      rw [dite_eq_left (show y ∈ localBaseSet d a from hy)]
      rfl
    rw [hlocal]
    change (seamNormalFrame d side w).symm
      ((localFiberEquiv d a y hy).symm (localFiberEquiv d a y hy (F y))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let C := fun j => (endNormalFrame d side q).symm
    (orientedNormalFrame d a j (endSurface d side q))
  have hC (j k : Fin 2) : C j k = A k j := by
    simp [C, A, nativeTransition, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_end, endFiberInner,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  obtain ⟨_,h01,h11⟩ := actual_columns_order d a side q hy' C hC
  change normalComplexCLM (chartSeamInverse d side a w (localQuotientCoordinate d a y (F y))) =
    Complex.I * ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I)
  rw [hcoord]
  change normalComplexCLM (C 1) = _
  rw [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.normalComplexCLM_coordinates,
    h01, h11, hC 0 0, hC 0 1]
  exact columnRotation _ _

theorem the_second_native_column_is_the_positive_rim_rotation :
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
    let h := fun z => normalComplexCLM (chartSeamInverse d side a (p z)
      (localQuotientCoordinate d a (s z) (orientedNormalFrame d a 1 (s z))))
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      s (θ,0) = Completion.surfaceCore d (properSourceBoundaryCurve d side θ) ∧
      ‖g (θ,0)‖ = 1 ∧ ContDiffAt ℝ ∞ h (θ,0) ∧ h (θ,0) = Complex.I * g (θ,0) := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side t p s v g h θ hθ
  obtain ⟨hzero,hfirst,hrim⟩ := the_native_column_extends_to_the_actual_seam_rim d a side
  obtain ⟨hn,hnear⟩ := hrim θ hθ
  have ht0 : -globalCollarWidth d < 0 := neg_lt_zero.mpr (globalCollarWidth_properties d).1
  have hb : s (θ,0) ∈ (surfaceChart d a).target := by
    change seamSurface d side (p (θ,0)) ∈ _
    have he : seamSurface d side (p (θ,0)) =
        Completion.surfaceCore d (properSourceBoundaryCurve d side θ) := hzero θ
    rw [he]
    exact hθ
  have hp (z : ℝ × ℝ) (hz : -globalCollarWidth d < z.2) :
      ContMDiffAt 𝓘(ℝ,ℝ × ℝ) Completion.surfaceEndModel ∞ p z := by
    have ht : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ t z.2 := by
      apply (ContMDiffAt.subtypeVal_comp_iff (Completion.seamTimeOpen d) t z.2).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hz] with r hr
      change (t r : ℝ) = r
      simp [t,show -globalCollarWidth d < r from hr]
    have hf : ContDiffAt ℝ ∞ (@Prod.fst ℝ ℝ) z := contDiffAt_fst
    have hs : ContDiffAt ℝ ∞ (@Prod.snd ℝ ℝ) z := contDiffAt_snd
    have hexp : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
    exact ((hexp z.1).comp z hf.contMDiffAt).prodMk (ht.comp z hs.contMDiffAt)
  have hs (z : ℝ × ℝ) (hz : -globalCollarWidth d < z.2) :
      ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡 2) ∞ s z :=
    (seamSurface_smooth d side (p z)).comp z (hp z hz)
  have hsm : ContDiffAt ℝ ∞ h (θ,0) := by
    let z : ℝ × ℝ := (θ,0)
    have hbase : s z ∈ localBaseSet d a := hb
    have ho := localBaseSet_isOpen d a
    have hv : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Model 2) ∞
        (fun u => localQuotientCoordinate d a (s u) (orientedNormalFrame d a 1 (s u))) z :=
      ((secondLocalColumn d a).contMDiffAt (ho.mem_nhds hbase)).comp z (hs z ht0)
    have hi := ((chartSeamInverse_smoothOn d side a).contMDiffAt
      ((ho.preimage (seamSurface_smooth d side).continuous).mem_nhds
        (show p z ∈ (seamSurface d side) ⁻¹' localBaseSet d a from hbase))).comp z (hp z ht0)
    exact normalComplexCLM.contDiff.contDiffAt.comp z (hi.clm_apply hv).contDiffAt
  refine ⟨hzero θ, hn, hsm, columnLimit g h θ (hfirst (θ,0) ht0 hb).2.1 hsm ?_⟩
  filter_upwards [hnear] with z hz hh
  let q : Circle × Completion.PositiveTime := (Circle.exp z.1,⟨z.2,hh⟩)
  have he : p z = (q.1,positiveToSeam d q.2) := by
    change (Circle.exp z.1,t z.2) = _
    rw [show t z.2 = positiveToSeam d q.2 by unfold t; rw [dite_eq_left (ht0.trans hh)]; rfl]
  have hbase : seamSurface d side (p z) ∈ localBaseSet d a := hz.2
  rw [he] at hbase
  have hg : g z = (nativeTransition d a side q 0 0 : ℂ) +
      (nativeTransition d a side q 1 0 : ℂ) * Complex.I :=
    ((hfirst z hz.1 hz.2).2.2 hh).2.1
  rw [hg]
  unfold h s
  rw [he]
  exact positiveSecondColumn d a side q hbase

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
    let h := fun z => normalComplexCLM (chartSeamInverse d side a (p z)
      (localQuotientCoordinate d a (s z) (orientedNormalFrame d a 1 (s z))))
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      s (θ,0) = Completion.surfaceCore d (properSourceBoundaryCurve d side θ) ∧
      ‖g (θ,0)‖ = 1 ∧ ContDiffAt ℝ ∞ h (θ,0) ∧ h (θ,0) = Complex.I * g (θ,0) := the_second_native_column_is_the_positive_rim_rotation

end KnotHolonomy.ProofExecution20261113.OriginalSecondNativeColumnIsThePositiveRimRotation
