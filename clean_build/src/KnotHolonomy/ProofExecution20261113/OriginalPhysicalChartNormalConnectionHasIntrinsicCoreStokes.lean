import KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral
import KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6000000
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

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes

open private realCovectorExteriorDerivativeWithin_pullback from KnotHolonomy.ProofExecution20261113.OriginalProperSourceCurrentReferenceStokes
open private chart_inverse_signed_value chartLift from KnotHolonomy.ProofExecution20261113.OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral

local notation "E" => Model 2
local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "chart" => CompletionOrientedNormalFrame.surfaceChart
local notation "connection" => CompletionScalarNormalReadout.chartConnection

section Native
variable {K : Representative} (d : ImmersedDisk K)
local instance : ChartedSpace (Model 4) (Completion.Ambient d) := (G₀ d).ambientCharts
local instance : IsManifold (𝓡 4) ∞ (Completion.Ambient d) := (G₀ d).ambientManifold
local instance : ChartedSpace E (Completion.Surface d) := (G₀ d).surfaceCharts
local instance : IsManifold (𝓡 2) ∞ (Completion.Surface d) := (G₀ d).surfaceManifold
local notation "Core" => PuncturedSource d
local notation "Σ" => Completion.Surface d
local notation "TF" => TangentSpace (𝓡∂ 2)
local notation "CF" => TangentSpace (𝓡 2)
local notation "I" => 𝓡∂ 2
local notation "J" => 𝓘(ℝ,E)

def goodCorePatch (a : Σ) : Set Core :=
  (Completion.surfaceCore d) ⁻¹' (chart d a).target

private def physicalCoord (a : Σ) : Core → E :=
  (chart d a).symm ∘ Completion.surfaceCore d

/-- The actual B166 real normal connection covector, pulled back by the actual
completed physical chart and its derivative. Its values outside the patch will
only be used multiplied by a cutoff with support inside the patch. -/
def physicalChartCorePotential (a : Σ) (p : Core) : TF p →L[ℝ] ℝ :=
  (connection d a (physicalCoord d a p)).comp (mvfderiv I (physicalCoord d a) p)

def localizedCorePotential (a : Σ) (ρ : Core → ℝ) (p : Core) : TF p →L[ℝ] ℝ :=
  ρ p • physicalChartCorePotential d a p

/-- Literal public unpacking of the two connections between the B4450M witnesses;
not an assumption about a global potential or its exterior derivative. -/
def readsActualCurvature (Ω : ∀ q : Σ, CF q →L[ℝ] CF q →L[ℝ] ℝ)
    (α : ProperSourceTwoForm d) : Prop :=
  (∀ (a : Σ) (y : E), y ∈ (chart d a).source → ∀ u v : E,
    Ω (chart d a y) (chartLift d a y u) (chartLift d a y v) =
      fderiv ℝ (connection d a) y u v - fderiv ℝ (connection d a) y v u) ∧
  (∀ (p : Core) (v : Fin 2 → TF p),
    let D := mfderiv I (𝓡 2) (Completion.surfaceCore d) p
    α p v = Ω (Completion.surfaceCore d p) (D (v 0)) (D (v 1)))

private theorem goodCorePatch_open (a : Σ) : IsOpen (goodCorePatch d a) :=
  (chart d a).open_target.preimage (G₀ d).surfaceCore_smooth.continuous

private theorem physicalCoord_smooth_at (a : Σ) {p : Core} (hp : p ∈ goodCorePatch d a) :
    ContMDiffAt I J ∞ (physicalCoord d a) p := by
  exact ((CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.2.contMDiffAt
    ((chart d a).open_target.mem_nhds hp)).comp p ((G₀ d).surfaceCore_smooth p)

private theorem physicalPotential_smoothOn (a : Σ) :
    ContMDiffOn I ((𝓡∂ 2).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, physicalChartCorePotential d a p⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun p : Core => TF p →L[ℝ] Bundle.Trivial Core ℝ p)))
      (goodCorePatch d a) := by
  intro p hp
  let g := physicalCoord d a
  have hg := physicalCoord_smooth_at d a hp
  have hc : ContMDiffAt J 𝓘(ℝ,E →L[ℝ] ℝ) ∞ (connection d a) (g p) :=
    (((CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
      ((chart d a).open_source.mem_nhds ((chart d a).symm.map_source hp))).contMDiffAt)
  have hD := hg.mfderiv_const (m := ∞) (by simp)
  have hP := (hc.comp p hg).clm_comp hD
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_hom_bundle _).mpr
  refine ⟨contMDiffAt_id, hP.congr_of_eventuallyEq ?_⟩
  filter_upwards with q
  apply ContinuousLinearMap.ext
  intro v
  unfold inTangentCoordinates ContinuousLinearMap.inCoordinates
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply,
    TangentBundle.continuousLinearMapAt_model_space]
  let w : TF q := (trivializationAt E TF p).symmL ℝ q v
  change (Bundle.Trivial.trivialization (PuncturedSource d) ℝ).continuousLinearMapAt ℝ q
      (physicalChartCorePotential d a q w) =
    (connection d a (g q)) ((1 : E →L[ℝ] E)
      (mfderiv I J (physicalCoord d a) q w))
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] ; rfl

/-- Thus the extension by the test cutoff is smooth in the genuine cotangent
bundle topology, even at the two physical cut circles. -/
private theorem localizedCorePotential_smooth (a : Σ) (ρ : Core → ℝ)
    (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ) (hsub : tsupport ρ ⊆ goodCorePatch d a) :
    ContMDiff I ((𝓡∂ 2).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, localizedCorePotential d a ρ p⟩ :
        TotalSpace (E →L[ℝ] ℝ) (fun p : Core => TF p →L[ℝ] Bundle.Trivial Core ℝ p))) :=
  hρ.contMDiffOn.smul_section_of_tsupport (goodCorePatch_open d a) hsub
    (physicalPotential_smoothOn d a)

private theorem mem_closure_inter_open_of_mem {s u : Set E} {x : E}
    (hs : x ∈ closure s) (hu : IsOpen u) (hx : x ∈ u) :
    x ∈ closure (s ∩ u) := by
  rw [mem_closure_iff] at hs ⊢
  intro v hv hxv
  obtain ⟨z, hz, hzs⟩ := hs (v ∩ u) (hv.inter hu) ⟨hxv, hx⟩
  exact ⟨z, hz.1, hzs, hz.2⟩

/-- Both boundaries are in the closure of the genuine carrier interior.
The strict margin rules out a point simultaneously on its two cut circles. -/
private theorem core_mem_closure_interior (x : E) (hx : x ∈ (PuncturedSource d)) :
    x ∈ closure (interior (PuncturedSource d)) := by
  let c := (punctureGeometry d).center
  let r := (punctureGeometry d).radius
  have hr : 0 < r := (punctureGeometry d).radius_pos
  have hm : ‖c‖ + r < 1 := (punctureGeometry d).margin
  change x ∈ Metric.closedBall (0 : E) 1 \ Metric.ball c r at hx
  let V := Metric.ball (0 : E) 1
  let U := (Metric.closedBall c r)ᶜ
  have hV : IsOpen V := Metric.isOpen_ball
  have hU : IsOpen U := Metric.isClosed_closedBall.isOpen_compl
  have hsubset : V ∩ U ⊆ interior (PuncturedSource d) := by
    apply interior_maximal _ (hV.inter hU)
    intro y hy
    exact ⟨Metric.ball_subset_closedBall hy.1, fun h => hy.2 (Metric.ball_subset_closedBall h)⟩
  apply closure_mono hsubset
  by_cases h : x ∈ V
  · rw [inter_comm]
    apply mem_closure_inter_open_of_mem _ hV h
    change x ∈ closure (Metric.closedBall c r)ᶜ
    rw [closure_compl, interior_closedBall c hr.ne']
    exact hx.2
  · have hU' : x ∈ U := by
      intro hxc
      apply h
      change x ∈ Metric.ball (0 : E) 1
      have hdist := Metric.mem_closedBall.mp hxc
      rw [dist_eq_norm] at hdist
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm := norm_add_le (x - c) c
      rw [sub_add_cancel] at hnorm
      linarith
    apply mem_closure_inter_open_of_mem _ hU hU'
    change x ∈ closure (Metric.ball (0 : E) 1)
    rw [closure_ball _ one_ne_zero]
    exact hx.1

private theorem physicalCoord_total_deriv (a : Σ) (p₀ : Core) (x : E)
    (hx : x ∈ (PuncturedSource d))
    (ha : properSourceTotalization d p₀ x ∈ goodCorePatch d a) (w : E) :
    let τ := properSourceTotalization d p₀
    let p := τ x
    fderivWithin ℝ (physicalCoord d a ∘ τ) (PuncturedSource d) x w =
      mvfderiv I (physicalCoord d a) p ((properSourceInclusionEquiv d p).symm w) := by
  let τ := properSourceTotalization d p₀
  let p := τ x
  let g := physicalCoord d a
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have hτ := properSourceTotalization_contMDiffOn d p₀ x hx
  have hg := (physicalCoord_smooth_at d a ha).mdifferentiableAt (by simp)
  have hc := mvfderiv_comp_mfderivWithin x hg (hτ.mdifferentiableWithinAt (by simp))
    (properSourceCarrier_uniqueDiffOn d x hx).uniqueMDiffWithinAt
  rw [mvfderivWithin_eq_fderivWithin] at hc
  have hv := congrArg (fun L => L (N.symm w)) hc
  change fderivWithin ℝ (g ∘ τ) (PuncturedSource d) x (N (N.symm w)) =
    mvfderiv I g p (properSourceWithinTangent d p₀ x w) at hv
  rwa [N.apply_symm_apply, properSourceWithinTangent_eq_inverse d p₀ x hx] at hv

private theorem physicalCoord_forward_inverse (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) (w : TF p) :
    chartLift d a (physicalCoord d a p) (mvfderiv I (physicalCoord d a) p w) =
      mfderiv I (𝓡 2) (Completion.surfaceCore d) p w := by
  let s := Completion.surfaceCore d p
  let e := chart d a
  have he := ((CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.2.contMDiffAt
    (e.open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  have hf := ((G₀ d).surfaceCore_smooth p).mdifferentiableAt (by simp)
  change chartLift d a (e.symm s) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e.symm s))
    (mfderiv I J (e.symm ∘ Completion.surfaceCore d) p w)) = _
  rw [mfderiv_comp p he hf]
  exact chart_inverse_signed_value d a s hp _

/-- Pointwise exterior derivative of the actual uncut local normal potential.
Within derivatives keep the true tangent slots on the two boundary circles. -/
private theorem physicalChartCorePotential_curl (Ω : ∀ q : Σ, CF q →L[ℝ] CF q →L[ℝ] ℝ)
    (α : ProperSourceTwoForm d) (hΩ : readsActualCurvature d Ω α)
    (a : Σ) (p : Core) (hp : p ∈ goodCorePatch d a) :
    properSourceIntrinsicExteriorDerivative d (physicalChartCorePotential d a) p = α p := by
  let S : Set E := PuncturedSource d
  let x : E := p
  let τ := properSourceTotalization d p
  let g := physicalCoord d a ∘ τ
  let B := properSourceCovectorInclusionCoordinate d p (physicalChartCorePotential d a)
  let A := connection d a
  have hτp : properSourceTotalization d p x = p := properSourceTotalization_coe d p p
  have hτ := properSourceTotalization_contMDiffOn d p x p.property
  have hτgood : properSourceTotalization d p x ∈ goodCorePatch d a := by
    rw [hτp]
    exact hp
  have hChart : τ ⁻¹' goodCorePatch d a ∈ 𝓝[S] x :=
    hτ.continuousWithinAt.preimage_mem_nhdsWithin
      ((goodCorePatch_open d a).mem_nhds hτgood)
  obtain ⟨U₀, hU₀, hsU₀⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hChart
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  let T := S ∩ U
  have hU' : ∀ z ∈ T, τ z ∈ goodCorePatch d a := by
    intro z hz
    exact hsU₀ ⟨hUsub hz.2, hz.1⟩
  have hT : UniqueDiffOn ℝ T :=
    fun z hz => (properSourceCarrier_uniqueDiffOn d z hz.1).inter (hU.mem_nhds hz.2)
  have hxT : x ∈ T := ⟨p.property, hxU⟩
  have hxC : x ∈ closure (interior T) :=
    closure_mono (interior_maximal (by
      intro z hz
      exact ⟨interior_subset hz.1, hz.2⟩) (isOpen_interior.inter hU))
      (mem_closure_inter_open_of_mem (core_mem_closure_interior d x p.property) hU hxU)
  have hg : ContDiffWithinAt ℝ ∞ g T x :=
    ((physicalCoord_smooth_at d a (hU' x hxT)).comp_contMDiffWithinAt x hτ).contDiffWithinAt.mono
      inter_subset_left
  have hSource : g x ∈ (chart d a).source := (chart d a).symm.map_source (hU' x hxT)
  have hA : ContDiffWithinAt ℝ ∞ A Set.univ (g x) :=
    ((CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
      ((chart d a).open_source.mem_nhds hSource)).contDiffWithinAt
  have hB : EqOn B (fun z => (A (g z)).comp (fderivWithin ℝ g T z)) T := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro w
    have hd := physicalCoord_total_deriv d a p z hz.1 (hU' z hz) w
    change B z w = A (g z) (fderivWithin ℝ g T z w)
    rw [fderivWithin_inter (hU.mem_nhds hz.2), hd]
    rfl
  have hPull := realCovectorExteriorDerivativeWithin_pullback A g T Set.univ x
    hA hg hT uniqueDiffWithinAt_univ hxT hxC (mapsTo_univ _ _)
  let P := fun z => (A (g z)).comp (fderivWithin ℝ g T z)
  have hDB0 : fderivWithin ℝ B T x = fderivWithin ℝ B S x :=
    fderivWithin_inter (hU.mem_nhds hxU)
  have hDB1 : fderivWithin ℝ B T x = fderivWithin ℝ P T x :=
    fderivWithin_congr hB (hB hxT)
  have hDB : fderivWithin ℝ B S x = fderivWithin ℝ P T x :=
    hDB0.symm.trans hDB1
  have hDg : fderivWithin ℝ g T x = fderivWithin ℝ g S x :=
    fderivWithin_inter (hU.mem_nhds hxU)
  have hext : realCovectorExteriorDerivativeWithin B S x =
      (realCovectorExteriorDerivativeWithin A Set.univ (g x)).compContinuousLinearMap
        (fderivWithin ℝ g S x) := by
    calc
      realCovectorExteriorDerivativeWithin B S x =
          realCovectorExteriorDerivativeWithin P T x := by
        unfold realCovectorExteriorDerivativeWithin
        rw [hDB]
      _ = (realCovectorExteriorDerivativeWithin A Set.univ (g x)).compContinuousLinearMap
            (fderivWithin ℝ g T x) := hPull
      _ = _ := by rw [hDg]
  apply ContinuousAlternatingMap.ext
  intro v
  let W := properSourceInclusionEquiv d p
  let V : Fin 2 → E := fun i => W (v i)
  have hh := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V) hext
  change realCovectorExteriorDerivativeWithin B S x V =
    realCovectorExteriorDerivativeWithin A Set.univ (g x)
      (fun i => fderivWithin ℝ g S x (V i)) at hh
  simp only [realCovectorExteriorDerivativeWithin_apply A, fderivWithin_univ] at hh
  have hi := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V)
    (properSourceIntrinsicExteriorDerivative_inclusion d (physicalChartCorePotential d a) p p)
  change properSourceIntrinsicExteriorDerivative d (physicalChartCorePotential d a) p
    (fun i => W.symm (W (v i))) = realCovectorExteriorDerivativeWithin B S x V at hi
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hi
  have hd (i : Fin 2) : fderivWithin ℝ g S x (V i) =
      mvfderiv I (physicalCoord d a) p (v i) := by
    have h := physicalCoord_total_deriv d a p x p.property (hU' x hxT) (V i)
    dsimp only at h
    rw [hτp] at h
    change fderivWithin ℝ g S x (V i) =
      mvfderiv I (physicalCoord d a) p (W.symm (W (v i))) at h
    rw [W.symm_apply_apply] at h
    exact h
  rw [hi, hh]
  simp only [hd, show g x = physicalCoord d a p from congrArg (physicalCoord d a) hτp]
  let y := physicalCoord d a p
  let u := mvfderiv I (physicalCoord d a) p (v 0)
  let w := mvfderiv I (physicalCoord d a) p (v 1)
  have hy : y ∈ (chart d a).source := (chart d a).symm.map_source hp
  have hc := hΩ.1 a y hy u w
  rw [physicalCoord_forward_inverse d a p hp, physicalCoord_forward_inverse d a p hp,
    show chart d a y = Completion.surfaceCore d p from (chart d a).right_inv hp] at hc
  exact hc.symm.trans (hΩ.2 p v).symm

/-- This is the term that cannot be dropped in Stokes for a cutoff potential,
including when the actual curvature on the rim or end is zero. -/
def cutoffCorrection (a : Σ) (ρ : Core → ℝ) (p : Core) (v : Fin 2 → TF p) : ℝ :=
  mvfderiv I ρ p (v 0) * physicalChartCorePotential d a p (v 1) -
    mvfderiv I ρ p (v 1) * physicalChartCorePotential d a p (v 0)

private theorem physicalCut_differentiableWithin (a : Σ) (p : Core)
    (hp : p ∈ goodCorePatch d a) :
    DifferentiableWithinAt ℝ
      (properSourceCovectorInclusionCoordinate d p (physicalChartCorePotential d a))
      (PuncturedSource d) (p : E) := by
  let S : Set E := PuncturedSource d
  let x : E := p
  let τ := properSourceTotalization d p
  let g := physicalCoord d a ∘ τ
  let A := connection d a
  let B := properSourceCovectorInclusionCoordinate d p (physicalChartCorePotential d a)
  let P := fun z => (A (g z)).comp (fderivWithin ℝ g S z)
  have hτ := properSourceTotalization_contMDiffOn d p x p.property
  have hτp : properSourceTotalization d p x = p := properSourceTotalization_coe d p p
  have hτgood : properSourceTotalization d p x ∈ goodCorePatch d a := by
    rw [hτp]
    exact hp
  have hcon : τ ⁻¹' goodCorePatch d a ∈ 𝓝[S] x :=
    hτ.continuousWithinAt.preimage_mem_nhdsWithin
      ((goodCorePatch_open d a).mem_nhds hτgood)
  have hgc := (physicalCoord_smooth_at d a hτgood).comp_contMDiffWithinAt x hτ
  have hg : ContDiffWithinAt ℝ 2 g S x :=
    hgc.contDiffWithinAt.of_le (by simp)
  have hgD : DifferentiableWithinAt ℝ g S x :=
    hg.differentiableWithinAt (by simp)
  have hdg : ContDiffWithinAt ℝ 1 (fderivWithin ℝ g S) S x :=
    hg.fderivWithin_right (properSourceCarrier_uniqueDiffOn d) (by norm_num) p.property
  have hsrc : g x ∈ (chart d a).source := (chart d a).symm.map_source hτgood
  have hA : DifferentiableAt ℝ A (g x) :=
    ((CompletionScalarNormalReadout.chartConnection_smoothOn d a).contDiffAt
      ((chart d a).open_source.mem_nhds hsrc)).differentiableAt (by simp)
  have hAg : DifferentiableWithinAt ℝ (A ∘ g) S x :=
    DifferentiableAt.comp_differentiableWithinAt x hA hgD
  have hP : DifferentiableWithinAt ℝ P S x :=
    hAg.clm_comp (hdg.differentiableWithinAt one_ne_zero)
  have hm : ∀ᶠ z in 𝓝[S] x, z ∈ S := self_mem_nhdsWithin
  have he : B =ᶠ[𝓝[S] x] P := by
    filter_upwards [hcon, hm] with z hz hzs
    apply ContinuousLinearMap.ext
    intro w
    change B z w = A (g z) (fderivWithin ℝ g S z w)
    rw [physicalCoord_total_deriv d a p z hzs hz w] ; rfl
  exact hP.congr_of_eventuallyEq_of_mem he p.property

/-- Full localized Leibniz formula in the actual intrinsic definition; written
on ordered tangent slots so the sign of dρ∧A is explicit. -/
private theorem localizedCorePotential_curl (Ω : ∀ q : Σ, CF q →L[ℝ] CF q →L[ℝ] ℝ)
    (α : ProperSourceTwoForm d) (hΩ : readsActualCurvature d Ω α)
    (a : Σ) (ρ : Core → ℝ) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ)
    (p : Core) (hp : p ∈ goodCorePatch d a) (v : Fin 2 → TF p) :
    properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ) p v =
      ρ p * α p v + cutoffCorrection d a ρ p v := by
  let S : Set E := PuncturedSource d
  let x : E := p
  let W := properSourceInclusionEquiv d p
  let V : Fin 2 → E := fun i => W (v i)
  let τ := properSourceTotalization d p
  let b := ρ ∘ τ
  let B := properSourceCovectorInclusionCoordinate d p (physicalChartCorePotential d a)
  have hbM := (hρ (τ x)).comp_contMDiffWithinAt x
    (properSourceTotalization_contMDiffOn d p x p.property)
  have hb : DifferentiableWithinAt ℝ b S x :=
    hbM.contDiffWithinAt.differentiableWithinAt (by simp)
  have hB := physicalCut_differentiableWithin d a p hp
  have hCut : properSourceCovectorInclusionCoordinate d p (localizedCorePotential d a ρ) =
      fun z => b z • B z := by
    funext z
    ext w
    rfl
  have hdx (i : Fin 2) : fderivWithin ℝ b S x (V i) = mvfderiv I ρ p (v i) := by
    let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
    have hT := properSourceTotalization_contMDiffOn d p x p.property
    have h := mvfderiv_comp_mfderivWithin x ((hρ (τ x)).mdifferentiableAt (by simp))
      (hT.mdifferentiableWithinAt (by simp))
      (properSourceCarrier_uniqueDiffOn d x p.property).uniqueMDiffWithinAt
    rw [mvfderivWithin_eq_fderivWithin] at h
    have hv := congrArg (fun L => L (N.symm (V i))) h
    change fderivWithin ℝ b S x (N (N.symm (V i))) =
      mvfderiv I ρ (τ x) (properSourceWithinTangent d p x (V i)) at hv
    rw [N.apply_symm_apply, properSourceWithinTangent_eq_inverse d p x p.property] at hv
    have hPoint : properSourceTotalization d p x = p :=
      properSourceTotalization_coe d p p
    change fderivWithin ℝ b S x (V i) =
      mvfderiv I ρ (properSourceTotalization d p x)
        ((properSourceInclusionEquiv d (properSourceTotalization d p x)).symm (V i)) at hv
    rw [hPoint] at hv
    change fderivWithin ℝ b S x (V i) =
      mvfderiv I ρ p (W.symm (W (v i))) at hv
    rw [W.symm_apply_apply] at hv
    exact hv
  have hBx (i : Fin 2) : B x (V i) = physicalChartCorePotential d a p (v i) := by
    change properSourceCovectorInclusionCoordinate d p (physicalChartCorePotential d a) p (V i) = _
    rw [properSourceCovectorInclusionCoordinate_value]
    change physicalChartCorePotential d a p (W.symm (W (v i))) =
      physicalChartCorePotential d a p (v i)
    rw [W.symm_apply_apply]
  have hAt (F : ∀ q : Core, TF q →L[ℝ] ℝ) :
      properSourceIntrinsicExteriorDerivative d F p v =
        realCovectorExteriorDerivativeWithin (properSourceCovectorInclusionCoordinate d p F) S x V := by
    have h := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L V)
      (properSourceIntrinsicExteriorDerivative_inclusion d F p p)
    change properSourceIntrinsicExteriorDerivative d F p (fun i => W.symm (W (v i))) = _ at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hraw := (hAt (physicalChartCorePotential d a)).symm.trans
    (congrArg (fun F : (TF p) [⋀^Fin 2]→L[ℝ] ℝ => F v)
      (physicalChartCorePotential_curl d Ω α hΩ a p hp))
  have hBL : DifferentiableWithinAt ℝ B S x := hB
  have hprod : fderivWithin ℝ (fun z => b z • B z) S x =
      b x • fderivWithin ℝ B S x + (fderivWithin ℝ b S x).smulRight (B x) :=
    fderivWithin_fun_smul (properSourceCarrier_uniqueDiffOn d x p.property) hb hBL
  rw [hAt, hCut, realCovectorExteriorDerivativeWithin_apply, hprod]
  rw [realCovectorExteriorDerivativeWithin_apply] at hraw
  change fderivWithin ℝ B S x (V 0) (V 1) -
      fderivWithin ℝ B S x (V 1) (V 0) = α p v at hraw
  have hb₀ : b x = ρ p := congrArg ρ (properSourceTotalization_coe d p p)
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change b x * fderivWithin ℝ B S x (V 0) (V 1) +
      fderivWithin ℝ b S x (V 0) * B x (V 1) -
      (b x * fderivWithin ℝ B S x (V 1) (V 0) +
        fderivWithin ℝ b S x (V 1) * B x (V 0)) =
    ρ p * α p v + cutoffCorrection d a ρ p v
  rw [hb₀, hdx 0, hdx 1, hBx 0, hBx 1, cutoffCorrection, ← hraw]
  ring

end Native

/-- On the actual B4450M curvature/core pair, each physical completed normal
frame supplies an intrinsic local connection covector. Localizing it on the
same proper punctured disk has the full Leibniz term. The smooth supported
covectors, not a postulated global frame, are the data for intrinsic Stokes. -/
theorem the_original_physical_chart_normal_connection_has_intrinsic_core_curl :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := G₀ d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ (Ω : ∀ q : Completion.Surface d, TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) q →L[ℝ] ℝ)
      (α : ProperSourceTwoForm d) (c : E → ℝ),
      readsActualCurvature d Ω α ∧
      (∀ (side : Bool) (q : Completion.Surface d),
        q ∈ range (CompletionNativeEndNormalMetric.endSurface d side) → Ω q = 0) ∧
      (∀ p : PuncturedSource d, properSourceFormRatio d p (α p) = c p) ∧
      ProperSourceFormIntegrable d α ∧
      properSourceIntrinsicIntegral d α = (∫ x in (PuncturedSource d), c x) ∧
      (∀ (a : Completion.Surface d) (p : PuncturedSource d), p ∈ goodCorePatch d a →
        properSourceIntrinsicExteriorDerivative d (physicalChartCorePotential d a) p = α p) ∧
      (∀ (a : Completion.Surface d) (ρ : PuncturedSource d → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ ρ → tsupport ρ ⊆ goodCorePatch d a →
        ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ,E →L[ℝ] ℝ)) ∞
          (fun p => (⟨p, localizedCorePotential d a ρ p⟩ :
            TotalSpace (E →L[ℝ] ℝ)
              (fun p : PuncturedSource d => TangentSpace (𝓡∂ 2) p →L[ℝ] Bundle.Trivial (PuncturedSource d) ℝ p)))) ∧
      (∀ (a : Completion.Surface d) (ρ : PuncturedSource d → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ,ℝ) ∞ ρ →
        ∀ (p : PuncturedSource d), p ∈ goodCorePatch d a →
        ∀ v : Fin 2 → TangentSpace (𝓡∂ 2) p,
          properSourceIntrinsicExteriorDerivative d (localizedCorePotential d a ρ) p v =
            ρ p * α p v + cutoffCorrection d a ρ p v) := by
  intro K d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨Ω, α, c, hEval, hEnd, hCore, _, hRatio, _, hInt, hValue⟩ :=
    OriginalScalarNormalCurvatureHasItsProperSourceIntrinsicIntegral.the_original_scalar_normal_curvature_has_its_proper_source_intrinsic_integral d
  have hRead : readsActualCurvature d Ω α := ⟨hEval, hCore⟩
  exact ⟨Ω, α, c, hRead, hEnd, hRatio, hInt, hValue,
    physicalChartCorePotential_curl d Ω α hRead, localizedCorePotential_smooth d,
    localizedCorePotential_curl d Ω α hRead⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalChartNormalConnectionHasIntrinsicCoreStokes
