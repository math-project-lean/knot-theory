import KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral
import KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold MeasureTheory
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral
open KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsSmoothOperatorReadoutOnTheCompletedDisk

namespace KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurvatureReadsItsActualAreaAndBothRims

local notation "E" => Model 2
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "A" => CompletionScalarNormalReadout.chartConnection
local notation "G₀" => CompletionGeometryAssembly.geometryData

section Native
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Σ" => Completion.Surface d
local notation "Fiber" => TangentSpace (𝓡 2)

private def liftChart (a : Σ) (y : E) : E →L[ℝ] Fiber (χ d a y) :=
  (mfderiv 𝓘(ℝ,E) (𝓡 2) (χ d a) y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

private def chartValue (Ω : ∀ p : Σ, Fiber p →L[ℝ] Fiber p →L[ℝ] ℝ) (a : Σ) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (liftChart d a y)).comp ((Ω (χ d a y)).comp (liftChart d a y))

private theorem lift_chart_inverse (a s : Σ) (hs : s ∈ (χ d a).target) (v : Fiber s) :
    liftChart d a ((χ d a).symm s) (mvfderiv (𝓡 2) (χ d a).symm s v) = v := by
  let e := χ d a
  have h := CompletionOrientedNormalFrame.surfaceChart_spec d a
  have hd : e.MDifferentiable 𝓘(ℝ,E) (𝓡 2) :=
    ⟨h.2.2.1.mdifferentiableOn (by simp), h.2.2.2.mdifferentiableOn (by simp)⟩
  have hv := congrArg (fun L : Fiber s →L[ℝ] Fiber s => L v) (hd.comp_symm_deriv hs)
  let y := e.symm s
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let J := mfderiv (𝓡 2) 𝓘(ℝ,E) e.symm s
  let L := mfderiv 𝓘(ℝ,E) (𝓡 2) e y
  change @Eq E (L (J v)) v at hv
  change @Eq E (L (N.symm (N (J v)))) v
  rw [N.symm_apply_apply]
  exact hv

private def rimTime (x : ℝ) : Completion.SeamTime d :=
  ⟨max x 0, lt_of_lt_of_le (neg_neg_of_pos (globalCollarWidth_properties d).1) (le_max_right _ _)⟩

private def signedRimPath (side : Bool) (z : Circle) (t : ℝ) : Σ :=
  if side then Completion.outerSurfaceSeam d (z, rimTime d t)
  else Completion.innerSurfaceSeam d (z, rimTime d t)

private theorem signed_rim_path_continuous (side : Bool) (z : Circle) :
    Continuous (signedRimPath d side z) := by
  have ht : Continuous (rimTime d) :=
    (continuous_id.max continuous_const).subtype_mk _
  have hp : Continuous (fun t : ℝ => (z, rimTime d t)) := continuous_const.prodMk ht
  cases side
  · exact (G₀ d).innerSurfaceSeam_openEmbedding.continuous.comp hp
  · exact (G₀ d).outerSurfaceSeam_openEmbedding.continuous.comp hp

private theorem signed_rim_path_zero (side : Bool) (z : Circle) :
    signedRimPath d side z 0 =
      Completion.surfaceCore d (if side then outerSourceCircle d z else innerSourceCircle d z) := by
  let τ := rimTime d 0
  have ht : (τ : ℝ) = 0 := max_self _
  have h0 : (τ : ℝ) ≤ 0 := ht.le
  have he : Completion.compactSeamTime d τ h0 = globalCollarTimeZero d := by
    apply Subtype.ext
    change -(τ : ℝ) = 0
    rw [ht, neg_zero]
  cases side
  · change Completion.innerSurfaceSeam d (z, τ) = Completion.surfaceCore d (innerSourceCircle d z)
    rw [Completion.innerSurfaceSeam, dite_eq_left h0, he, restrictedInnerSourceCollar_zero]
  · change Completion.outerSurfaceSeam d (z, τ) = Completion.surfaceCore d (outerSourceCircle d z)
    rw [Completion.outerSurfaceSeam, dite_eq_left h0, he, restrictedOuterSourceCollar_zero]

private theorem signed_rim_path_positive (side : Bool) (z : Circle) (t : ℝ) (ht : 0 < t) :
    signedRimPath d side z t =
      CompletionNativeEndNormalMetric.endSurface d side (z, ⟨t, ht⟩) := by
  cases side
  · simp [signedRimPath, Completion.innerSurfaceSeam, rimTime, max_eq_left ht.le,
      ht.not_ge, CompletionNativeEndNormalMetric.endSurface, Completion.innerOpenSurfaceEnd,
      Completion.positiveTimeToEndTime]
  · simp [signedRimPath, Completion.outerSurfaceSeam, rimTime, max_eq_left ht.le,
      ht.not_ge, CompletionNativeEndNormalMetric.endSurface, Completion.outerOpenSurfaceEnd,
      Completion.positiveTimeToEndTime]

private theorem actual_rim_in_positive_end_closure (side : Bool) (z : Circle) :
    Completion.surfaceCore d (if side then outerSourceCircle d z else innerSourceCircle d z) ∈
      closure (range (CompletionNativeEndNormalMetric.endSurface d side)) := by
  have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact (show (0 : ℝ) ≤ (0 : ℝ) from le_rfl)
  have hImg : signedRimPath d side z '' Ioi (0 : ℝ) ⊆
      range (CompletionNativeEndNormalMetric.endSurface d side) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(z, ⟨t, ht⟩), (signed_rim_path_positive d side z t ht).symm⟩
  rw [← signed_rim_path_zero d side z]
  exact closure_mono hImg (mem_closure_image (signed_rim_path_continuous d side z).continuousAt h0)

private theorem zero_on_closure_of_physical_end (Ω : ∀ p : Σ, Fiber p →L[ℝ] Fiber p →L[ℝ] ℝ)
    (hsmooth : ∀ a : Σ, ContDiffOn ℝ ∞ (chartValue d Ω a) (χ d a).source)
    (side : Bool) (hEnd : ∀ p : Σ, p ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω p = 0)
    (a : Σ) (ha : a ∈ closure (range (CompletionNativeEndNormalMetric.endSurface d side))) :
    Ω a = 0 := by
  classical
  let e := χ d a
  let y := e.symm a
  have hTarget : a ∈ e.target := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.1
  have hSource : y ∈ e.source := e.symm.map_source hTarget
  have hRead : e y = a := e.right_inv hTarget
  have hInv : ContinuousAt (fun p : Σ => e.symm p) a := by
    exact ((CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.2.contMDiffAt
      (e.open_target.mem_nhds hTarget)).continuousAt
  have hChart : ContinuousAt (fun p : Σ => chartValue d Ω a (e.symm p)) a := by
    have hAt := ((hsmooth a y hSource).contDiffAt (e.open_source.mem_nhds hSource)).continuousAt
    exact hAt.comp hInv
  have hZero (U V : E) : chartValue d Ω a y U V = 0 := by
    let test : Σ → ℝ :=
      fun p => if p ∈ e.target then chartValue d Ω a (e.symm p) U V else 0
    have hc : ContinuousAt (fun p : Σ => chartValue d Ω a (e.symm p) U V) a :=
      (hChart.clm_apply continuousAt_const).clm_apply continuousAt_const
    have htest : ContinuousAt test a := by
      apply hc.congr
      filter_upwards [e.open_target.mem_nhds hTarget] with p hp
      exact (ite_eq_left hp).symm
    have himg : test '' range (CompletionNativeEndNormalMetric.endSurface d side) ⊆
        ({0} : Set ℝ) := by
      rintro _ ⟨p, hp, rfl⟩
      change test p = 0
      by_cases ht : p ∈ e.target
      · have hPoint : χ d a (e.symm p) = p := e.right_inv ht
        let F : Σ → E →L[ℝ] E →L[ℝ] ℝ := fun q => Ω q
        have hAt : F p = 0 := hEnd p hp
        have hz : Ω (χ d a (e.symm p)) = 0 :=
          (congrArg F hPoint).trans hAt
        simp [test, ht, chartValue, hz]
      · simp [test, ht]
    have hz : test a ∈ closure ({0} : Set ℝ) :=
      closure_mono himg (mem_closure_image htest ha)
    simpa [test, hTarget, y] using hz
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  let J := mvfderiv (𝓡 2) e.symm a
  have huv := hZero (J u) (J v)
  change Ω (e y) (liftChart d a y (J u)) (liftChart d a y (J v)) = 0 at huv
  rw [lift_chart_inverse d a a hTarget u, lift_chart_inverse d a a hTarget v] at huv
  let U : (s : Σ) → Fiber s := fun _ => (show E from u)
  let V : (s : Σ) → Fiber s := fun _ => (show E from v)
  have hh := congrArg (fun s => Ω s (U s) (V s)) hRead
  change Ω (e y) u v = Ω a u v at hh
  exact hh.symm.trans huv

end Native

/-- The exact physical area ratio reconstructs the entire alternating tensor,
including orientation reversal and degenerate test frames. Both actual compact
receivers see zero normal curl at their glued rims, without any boundary
connection or Euler value being set to zero. -/
theorem the_original_proper_source_curvature_reads_its_actual_area_and_both_rims :
    ∀ {K : KnotHolonomy.Unknotting.KnotType.Representative} (d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K),
    ∃ (α : KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceTwoForm d) (c : KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 2 → ℝ),
      (∀ (p : KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
        α p v = c p * KnotHolonomy.Dots.Development.ImmersedCobordism.properSourceReferenceArea d p v) ∧
      (∀ (p : KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p),
        (KnotHolonomy.Dots.Development.ImmersedCobordism.properSourceReferenceArea d p v ≠ 0 →
          α p v / KnotHolonomy.Dots.Development.ImmersedCobordism.properSourceReferenceArea d p v = c p) ∧
        (KnotHolonomy.Dots.Development.ImmersedCobordism.properSourceReferenceArea d p v = 0 → α p v = 0)) ∧
      (∀ (side : Bool) (θ : ℝ),
        let p := KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes.properSourceBoundaryCurve d side θ
        let V := KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes.properSourceBoundaryVelocity d side θ
        c p = 0 ∧
          ∀ w : TangentSpace (𝓡∂ 2) p, α p ![V,w] = 0 ∧ α p ![w,V] = 0) ∧
      ContDiffOn ℝ ∞ c (KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedSource d) ∧
      KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes.ProperSourceFormIntegrable d α ∧
      KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes.properSourceIntrinsicIntegral d α = ∫ x in (KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedSource d), c x := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨Ω, α, c, hEval, hEnd, hCore, hCoeff, hRatio, hc, hi, hIntegral⟩ :=
    the_original_scalar_normal_curvature_has_its_proper_source_intrinsic_integral d
  obtain ⟨Λ, ⟨_, hCharts, _⟩, _⟩ :=
    the_original_scalar_normal_curvature_has_its_smooth_operator_readout d
  have hΩ : ∀ a : Completion.Surface d, ContDiffOn ℝ ∞ (chartValue d Ω a) (χ d a).source := by
    intro a
    have hBase : ContDiffOn ℝ ∞ (chartValue d Λ a) (χ d a).source := (hCharts a).1
    apply hBase.congr
    intro y hy
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hΛ := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ => L u v) ((hCharts a).2.1 y hy)
    change chartValue d Ω a y u v = chartValue d Λ a y u v
    exact (hEval a y hy u v).trans (by
      simpa only [chartValue, liftChart, sub_apply, ContinuousLinearMap.flip_apply] using hΛ.symm)
  have hRim (side : Bool) (θ : ℝ) :
      Ω (Completion.surfaceCore d (properSourceBoundaryCurve d side θ)) = 0 := by
    apply zero_on_closure_of_physical_end d Ω hΩ side (hEnd side)
    exact actual_rim_in_positive_end_closure d side (Circle.exp θ)
  have hRead (p : PuncturedSource d) (v : Fin 2 → TangentSpace (𝓡∂ 2) p) :
      α p v = c p * properSourceReferenceArea d p v := by
    have h := properSourceFormRatio_smul d p (α p)
    rw [hRatio p] at h
    exact congrArg (fun X => X v) h
  refine ⟨α, c, hRead, ?_, ?_, hc, hi, hIntegral⟩
  · intro p v
    rw [hRead]
    exact ⟨fun hv => mul_div_cancel_right₀ _ hv, fun hv => by rw [hv, mul_zero]⟩
  · intro side θ
    simp only
    have hzero := hRim side θ
    refine ⟨?_, ?_⟩
    · simp only [hCoeff, hzero, zero_apply]
    · intro w
      exact ⟨by simp only [hCore, hzero, zero_apply], by simp only [hCore, hzero, zero_apply]⟩

end KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurvatureReadsItsActualAreaAndBothRims
