import KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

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

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnExtendsToItsActualRim

open private actual_columns_order from KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection

private theorem inverseTransport {S : Type} {Q : S → Type}
    [∀ s, AddCommGroup (Q s)] [∀ s, Module ℝ (Q s)] [∀ s, TopologicalSpace (Q s)]
    {s t : S} (e : s = t) (A : Model 2 ≃L[ℝ] Q s) (B : Model 2 ≃L[ℝ] Q t)
    (h : Eq.mp (congrArg (fun p => Model 2 →L[ℝ] Q p) e) A.toContinuousLinearMap =
      B.toContinuousLinearMap) (F : ∀ p, Q p) :
    A.symm (F s) = B.symm (F t) := by
  cases e
  have hAB : A = B := by
    ext v
    exact DFunLike.congr_fun h v
  rw [hAB]

private theorem unitAtRim (g : ℝ × ℝ → ℂ) (θ : ℝ)
    (hg : ContDiffAt ℝ ∞ g (θ,0))
    (h : ∀ᶠ z in 𝓝 (θ,(0 : ℝ)), 0 < z.2 → ‖g z‖ = 1) :
    ‖g (θ,0)‖ = 1 := by
  have ht : Tendsto (fun r : ℝ => (θ,r)) (𝓝[>] 0) (𝓝 (θ,(0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  apply tendsto_nhds_unique_of_eventuallyEq (hg.continuousAt.norm.tendsto.comp ht)
    (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [ht.eventually h, self_mem_nhdsWithin] with r h₁ h₂ using h₁ h₂

private theorem orientedLocalColumn :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ a : Completion.Surface d,
      ContMDiffOn (𝓡 2) 𝓘(ℝ,Model 2) ∞
        (fun y => localQuotientCoordinate d a y (orientedNormalFrame d a 0 y))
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
      (orientedNormalFrame d a 0 y)) (localBaseSet d a) e.source := by
    intro y hy
    exact hy
  exact ((e.contMDiffOn_iff he).mp ((orientedNormalFrame_spec d a).1 0)).2

private theorem positiveCoordinate :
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
      (localQuotientCoordinate d a y (orientedNormalFrame d a 0 y)))
    z = (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I ∧ ‖z‖ = 1 := by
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
  let F := orientedNormalFrame d a 0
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
      simp only [localQuotientCoordinate]
      split
      · rfl
      · rename_i hn
        exact (hn hy).elim
    rw [hlocal]
    change (seamNormalFrame d side w).symm
      ((localFiberEquiv d a y hy).symm (localFiberEquiv d a y hy (F y))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let z := normalComplexCLM (chartSeamInverse d side a w (localQuotientCoordinate d a y (F y)))
  have hz : z = (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I := by
    unfold z A
    rw [hcoord, KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.normalComplexCLM_coordinates]
    simp [F, nativeTransition, CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_end, endFiberInner,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  refine ⟨hz,?_⟩
  change ‖z‖ = 1
  let C : Fin 2 → Model 2 := fun j => WithLp.toLp 2 (fun k => A k j)
  have hu : (A 0 0)^2 + (A 1 0)^2 = 1 :=
    (actual_columns_order d a side q hy' C (fun _ _ => rfl)).1
  have hn : Complex.normSq z = 1 := by
    rw [hz, Complex.normSq_apply]
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two] using hu
  have hsq : ‖z‖ ^ 2 = 1 := (Complex.normSq_eq_norm_sq _).symm.trans hn
  nlinarith [norm_nonneg z]

theorem the_native_column_extends_to_the_actual_seam_rim :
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
    let x := fun z => (CompletionOrientedNormalFrame.surfaceChart d a).symm (s z)
    let v := fun z => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (s z)
      (CompletionOrientedNormalFrame.orientedNormalFrame d a 0 (s z))
    let g := fun z => normalComplexCLM
      (CompletionNormalMetricSeam.chartSeamInverse d side a (p z) (v z))
    (∀ θ : ℝ, s (θ,0) = Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) ∧
    (∀ z : ℝ × ℝ, -globalCollarWidth d < z.2 →
      s z ∈ (CompletionOrientedNormalFrame.surfaceChart d a).target →
      ContDiffAt ℝ ∞ x z ∧ ContDiffAt ℝ ∞ g z ∧
      (∀ hh : 0 < z.2,
        let q : Circle × Completion.PositiveTime := (Circle.exp z.1,⟨z.2,hh⟩)
        let A := CompletionOrientedNormalFrame.nativeTransition d a side q
        s z = CompletionNativeEndNormalMetric.endSurface d side q ∧
        g z = (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I ∧ ‖g z‖ = 1)) ∧
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      ‖g (θ,0)‖ = 1 ∧ ∀ᶠ z in 𝓝 (θ,(0 : ℝ)),
        -globalCollarWidth d < z.2 ∧ s z ∈ (CompletionOrientedNormalFrame.surfaceChart d a).target := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side t p s x v g
  have ht0 : -globalCollarWidth d < 0 := neg_lt_zero.mpr (globalCollarWidth_properties d).1
  have hzero (θ : ℝ) : s (θ,0) = Completion.surfaceCore d (properSourceBoundaryCurve d side θ) := by
    have ht : (t 0 : ℝ) = 0 := by simp [t, ht0]
    have hz : (t 0 : ℝ) ≤ 0 := ht.le
    have hc : Completion.compactSeamTime d (t 0) hz = globalCollarTimeZero d :=
      Subtype.ext (by change -(t 0 : ℝ) = 0; rw [ht,neg_zero])
    cases side
    · change Completion.innerSurfaceSeam d (Circle.exp θ,t 0) =
        Completion.surfaceCore d (innerSourceCircle d (Circle.exp θ))
      rw [Completion.innerSurfaceSeam,dite_eq_left hz,hc,restrictedInnerSourceCollar_zero]
    · change Completion.outerSurfaceSeam d (Circle.exp θ,t 0) =
        Completion.surfaceCore d (outerSourceCircle d (Circle.exp θ))
      rw [Completion.outerSurfaceSeam,dite_eq_left hz,hc,restrictedOuterSourceCollar_zero]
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
  have hsm (z : ℝ × ℝ) (hz : -globalCollarWidth d < z.2)
      (ha : s z ∈ (surfaceChart d a).target) :
      ContDiffAt ℝ ∞ x z ∧ ContDiffAt ℝ ∞ g z := by
    have hb : s z ∈ localBaseSet d a := ha
    have ho := localBaseSet_isOpen d a
    have hv : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,Model 2) ∞ v z :=
      ((orientedLocalColumn d a).contMDiffAt (ho.mem_nhds hb)).comp z (hs z hz)
    have hi := ((chartSeamInverse_smoothOn d side a).contMDiffAt
      ((ho.preimage (seamSurface_smooth d side).continuous).mem_nhds
        (show p z ∈ (seamSurface d side) ⁻¹' localBaseSet d a from hb))).comp z (hp z hz)
    refine ⟨(((surfaceChart_spec d a).2.2.2.contMDiffAt
      ((surfaceChart d a).open_target.mem_nhds ha)).comp z (hs z hz)).contDiffAt,?_⟩
    exact normalComplexCLM.contDiff.contDiffAt.comp z (hi.clm_apply hv).contDiffAt
  have hpos (z : ℝ × ℝ) (ha : s z ∈ (surfaceChart d a).target) (hh : 0 < z.2) :
      let q : Circle × Completion.PositiveTime := (Circle.exp z.1,⟨z.2,hh⟩)
      let A := nativeTransition d a side q
      s z = endSurface d side q ∧
      g z = (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I ∧ ‖g z‖ = 1 := by
    intro q A
    have he : p z = (q.1,positiveToSeam d q.2) := by
      change (Circle.exp z.1,t z.2) = _
      rw [show t z.2 = positiveToSeam d q.2 by unfold t; rw [dite_eq_left (ht0.trans hh)]; rfl]
    have hb : seamSurface d side (p z) ∈ localBaseSet d a := ha
    rw [he] at hb
    constructor
    · exact (congrArg (seamSurface d side) he).trans (seamSurface_positive d side q)
    · unfold g v s
      rw [he]
      exact positiveCoordinate d a side q hb
  refine ⟨hzero, fun z hz ha => ⟨(hsm z hz ha).1,(hsm z hz ha).2,hpos z ha⟩,?_⟩
  intro θ hθ
  have hb : s (θ,0) ∈ (surfaceChart d a).target := by rw [hzero]; exact hθ
  have hnear : ∀ᶠ z in 𝓝 (θ,(0 : ℝ)),
      -globalCollarWidth d < z.2 ∧ s z ∈ (surfaceChart d a).target :=
    (continuousAt_snd.eventually (lt_mem_nhds ht0)).and
      ((hs (θ,0) ht0).continuousAt.eventually ((surfaceChart d a).open_target.mem_nhds hb))
  refine ⟨unitAtRim g θ (hsm (θ,0) ht0 hb).2 ?_, hnear⟩
  filter_upwards [hnear] with z hz hh using (hpos z hz.2 hh).2.2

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
    let x := fun z => (CompletionOrientedNormalFrame.surfaceChart d a).symm (s z)
    let v := fun z => CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (s z)
      (CompletionOrientedNormalFrame.orientedNormalFrame d a 0 (s z))
    let g := fun z => normalComplexCLM
      (CompletionNormalMetricSeam.chartSeamInverse d side a (p z) (v z))
    (∀ θ : ℝ, s (θ,0) = Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) ∧
    (∀ z : ℝ × ℝ, -globalCollarWidth d < z.2 →
      s z ∈ (CompletionOrientedNormalFrame.surfaceChart d a).target →
      ContDiffAt ℝ ∞ x z ∧ ContDiffAt ℝ ∞ g z ∧
      (∀ hh : 0 < z.2,
        let q : Circle × Completion.PositiveTime := (Circle.exp z.1,⟨z.2,hh⟩)
        let A := CompletionOrientedNormalFrame.nativeTransition d a side q
        s z = CompletionNativeEndNormalMetric.endSurface d side q ∧
        g z = (A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I ∧ ‖g z‖ = 1)) ∧
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      ‖g (θ,0)‖ = 1 ∧ ∀ᶠ z in 𝓝 (θ,(0 : ℝ)),
        -globalCollarWidth d < z.2 ∧ s z ∈ (CompletionOrientedNormalFrame.surfaceChart d a).target := the_native_column_extends_to_the_actual_seam_rim

end KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnExtendsToItsActualRim
