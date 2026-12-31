import KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnExtendsToItsActualRim
import KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod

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
open OriginalSeamNativeColumnExtendsToItsActualRim OriginalActualInverseNormalHasItsSignedRealAngularPeriod

namespace KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnReadsItsActualRimConnection

private theorem rimSmooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 2) ∞ (properSourceBoundaryCurve d side) := by
  cases side
  · exact (innerSourceCircle_smooth d).comp contMDiff_circleExp
  · exact (outerSourceCircle_smooth d).comp contMDiff_circleExp

private theorem phaseLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × ℝ → ℂ) (x : ℝ × ℝ → E) (A : E → E →L[ℝ] ℝ) (θ : ℝ)
    (hg : ContDiffAt ℝ ∞ g (θ,0)) (hx : ContDiffAt ℝ ∞ x (θ,0))
    (ha : ContinuousAt A (x (θ,0))) (hn : ‖g (θ,0)‖ = 1)
    (h : ∀ᶠ z in 𝓝 (θ,(0 : ℝ)), 0 < z.2 →
      ((g z)⁻¹ * fderiv ℝ g z (1,0)).im = A (x z) (fderiv ℝ x z (1,0))) :
    A (x (θ,0)) (fderiv ℝ (fun t => x (t,0)) θ 1) =
      angularRate (fun t => g (t,0)) θ := by
  have hne : g (θ,0) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hc : ContinuousAt (fun z => ((g z)⁻¹ * fderiv ℝ g z (1,0)).im) (θ,0) :=
    Complex.continuous_im.continuousAt.comp
      ((hg.continuousAt.inv₀ hne).mul
        ((hg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const))
  have hd : ContinuousAt (fun z => A (x z) (fderiv ℝ x z (1,0))) (θ,0) :=
    (ha.comp hx.continuousAt).clm_apply
      ((hx.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  have ht : Tendsto (fun r : ℝ => (θ,r)) (𝓝[>] 0) (𝓝 (θ,(0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have he : ((g (θ,0))⁻¹ * fderiv ℝ g (θ,0) (1,0)).im =
      A (x (θ,0)) (fderiv ℝ x (θ,0) (1,0)) := by
    apply tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.comp ht) (hd.tendsto.comp ht)
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with r h₁ h₂ using h₁ h₂
  have hs : HasDerivAt (fun t : ℝ => (t,(0 : ℝ))) (1,0) θ :=
    (hasDerivAt_id' θ).prodMk (hasDerivAt_const θ (0 : ℝ))
  have hx' : HasDerivAt (fun t => x (t,0)) (fderiv ℝ x (θ,0) (1,0)) θ :=
    (hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hs
  have hg' : HasDerivAt (fun t => g (t,0)) (fderiv ℝ g (θ,0) (1,0)) θ :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hs
  unfold angularRate
  change A (x (θ,0)) (deriv (fun t => x (t,0)) θ) = ((g (θ,0))⁻¹ * deriv (fun t => g (t,0)) θ).im
  rw [hx'.deriv, hg'.deriv, he]

private theorem phaseProduct (g f : ℝ → ℂ) (θ : ℝ)
    (hg : DifferentiableAt ℝ g θ) (hf : DifferentiableAt ℝ f θ)
    (hgn : g θ ≠ 0) (hfn : f θ ≠ 0) :
    angularRate g θ + angularRate f θ = angularRate (fun u => g u * f u) θ := by
  have hm : (g θ * f θ)⁻¹ * (deriv g θ * f θ + g θ * deriv f θ) =
      (g θ)⁻¹ * deriv g θ + (f θ)⁻¹ * deriv f θ := by field_simp
  unfold angularRate
  rw [deriv_fun_mul hg hf, hm, Complex.add_im]

theorem the_actual_rim_connection_is_the_native_column_angular_rate :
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
    let γ := fun θ : ℝ => g (θ,0)
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      ContDiffAt ℝ ∞ γ θ ∧ ‖γ θ‖ = 1 ∧
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ =
        angularRate γ θ ∧
      ∀ f : ℝ → ℂ, DifferentiableAt ℝ f θ → f θ ≠ 0 →
        properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ +
          angularRate f θ = angularRate (fun u => γ u * f u) θ := by
  intro K d G
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro a side t p s x v g γ θ hθ
  obtain ⟨hz,hsm,hrim⟩ := the_native_column_extends_to_the_actual_seam_rim d a side
  have hnear : ∀ᶠ z in 𝓝 (θ,(0 : ℝ)),
      -globalCollarWidth d < z.2 ∧ s z ∈ (surfaceChart d a).target :=
    (hrim θ hθ).2
  have hn : ‖g (θ,0)‖ = 1 := (hrim θ hθ).1
  have hb := hnear.self_of_nhds
  have hx : ContDiffAt ℝ ∞ x (θ,0) := (hsm _ hb.1 hb.2).1
  have hg : ContDiffAt ℝ ∞ g (θ,0) := (hsm _ hb.1 hb.2).2.1
  have hγ : ContDiffAt ℝ ∞ γ θ :=
    hg.comp (f := fun u : ℝ => (u,(0 : ℝ))) θ (contDiffAt_id.prodMk contDiffAt_const)
  let A := CompletionScalarNormalReadout.chartConnection d a
  have hA : ContinuousAt A (x (θ,0)) :=
    ((CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
      ((surfaceChart d a).open_source.mem_nhds ((surfaceChart d a).symm.map_source hb.2))).continuousAt
  have hphase : ∀ᶠ z in 𝓝 (θ,(0 : ℝ)), 0 < z.2 →
      ((g z)⁻¹ * fderiv ℝ g z (1,0)).im = A (x z) (fderiv ℝ x z (1,0)) := by
    filter_upwards [hnear, hnear.eventually_nhds] with z hz' hloc hh
    let q : Circle × Completion.PositiveTime := (Circle.exp z.1,⟨z.2,hh⟩)
    have he : s z = endSurface d side q := ((hsm z hz'.1 hz'.2).2.2 hh).1
    have hsrc : x z ∈ (surfaceChart d a).source := (surfaceChart d a).symm.map_source hz'.2
    have him : surfaceChart d a (x z) ∈ range (endSurface d side) :=
      ⟨q,he.symm.trans ((surfaceChart d a).right_inv hz'.2).symm⟩
    obtain ⟨ψ,_,hleft,_,hread⟩ :=
      the_actual_native_phase_reads_the_oriented_normal_connection d side q
    obtain ⟨w,hw,hws,_,hdw,_⟩ := hread a (x z) hsrc him
    have hwg : g =ᶠ[𝓝 z] w ∘ x := by
      filter_upwards [hloc, continuousAt_snd.eventually (lt_mem_nhds hh)] with u hu hu'
      have htu : 0 < u.2 := hu'
      let q' : Circle × Completion.PositiveTime := (Circle.exp u.1,⟨u.2,htu⟩)
      have hsu : s u = endSurface d side q' := ((hsm u hu.1 hu.2).2.2 htu).1
      have heq : ψ (surfaceChart d a (x u)) = q' :=
        (congrArg ψ (((surfaceChart d a).right_inv hu.2).trans hsu)).trans (hleft q')
      rw [Function.comp_apply, hw, heq]
      exact ((hsm u hu.1 hu.2).2.2 htu).2.1
    have hxz : ContDiffAt ℝ ∞ x z := (hsm z hz'.1 hz'.2).1
    rw [hwg.eq_of_nhds, hwg.fderiv_eq, fderiv_comp z
      (hws.differentiableAt (by simp)) (hxz.differentiableAt (by simp))]
    exact hdw _
  have hlim := phaseLimit g x A θ hg hx hA hn hphase
  let c := properSourceBoundaryCurve d side
  let X := (surfaceChart d a).symm ∘ Completion.surfaceCore d
  have hX : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ,Model 2) ∞ X (c θ) :=
    ((surfaceChart_spec d a).2.2.2.contMDiffAt
      ((surfaceChart d a).open_target.mem_nhds hθ)).comp (c θ) (G.surfaceCore_smooth (c θ))
  have hc : ContMDiffAt 𝓘(ℝ,ℝ) (𝓡∂ 2) ∞ c θ := rimSmooth d side θ
  have hv := mvfderiv_comp_apply θ (hX.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)
  rw [mvfderiv_eq_fderiv] at hv
  change fderiv ℝ (X ∘ c) θ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) θ).symm 1)) =
      mvfderiv (𝓡∂ 2) X (c θ) (properSourceBoundaryVelocity d side θ) at hv
  rw [ContinuousLinearEquiv.apply_symm_apply] at hv
  have heq : (fun u => x (u,0)) = X ∘ c := by
    funext u
    exact congrArg (surfaceChart d a).symm (hz u)
  have hdens : properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a)
      side θ = angularRate γ θ := by
    change A (X (c θ)) (mvfderiv (𝓡∂ 2) X (c θ) (properSourceBoundaryVelocity d side θ)) = _
    rw [← hv, ← show x (θ,0) = X (c θ) from congrFun heq θ]
    rw [heq] at hlim
    exact hlim
  refine ⟨hγ,hn,hdens,?_⟩
  intro f hf hfn
  have hγn : γ θ ≠ 0 := norm_ne_zero_iff.mp (show ‖g (θ,0)‖ ≠ 0 by rw [hn]; exact one_ne_zero)
  rw [hdens]
  exact phaseProduct γ f θ (hγ.differentiableAt (by simp)) hf hγn hfn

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
    let γ := fun θ : ℝ => g (θ,0)
    ∀ θ : ℝ, properSourceBoundaryCurve d side θ ∈ goodCorePatch d a →
      ContDiffAt ℝ ∞ γ θ ∧ ‖γ θ‖ = 1 ∧
      properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ =
        angularRate γ θ ∧
      ∀ f : ℝ → ℂ, DifferentiableAt ℝ f θ → f θ ≠ 0 →
        properSourceIntrinsicBoundaryCovectorDensity d (physicalChartCorePotential d a) side θ +
          angularRate f θ = angularRate (fun u => γ u * f u) θ := the_actual_rim_connection_is_the_native_column_angular_rate

end KnotHolonomy.ProofExecution20261113.OriginalSeamNativeColumnReadsItsActualRimConnection
