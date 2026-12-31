import KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature
import KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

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
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalCompletedNormalConnectionHasItsActualCompactChartCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalNormalChartOverlapHasItsActualCompactCurvatureDefect

local notation "E" => Model 2
local notation "A1" => (Model 2 →L[ℝ] ℝ)
local notation "chart" => CompletionOrientedNormalFrame.surfaceChart
local notation "base" => CompletionNormalQuotientLocalFactory.localBaseSet
local notation "connection" => CompletionScalarNormalReadout.chartConnection
local notation "scalar" => CompletionScalarNormalReadout.scalarConnection
local notation "rotation" => CompletionOrientedNormalFrame.frameTransition

def actualOverlap {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) : Set E :=
  (chart d a).source ∩ (chart d a) ⁻¹' (base d a ∩ base d b)

theorem actualOverlap_isOpen {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) : IsOpen (actualOverlap d a b) :=
  (chart d a).isOpen_inter_preimage
    ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
      (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b))

def actualRotationEntry {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (i j : Fin 2) (y : E) : ℝ :=
  rotation d a b (chart d a y) i j

def actualRotationOneForm {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (y : E) : A1 :=
  actualRotationEntry d a b 0 0 y • fderiv ℝ (actualRotationEntry d a b 1 0) y -
    actualRotationEntry d a b 1 0 y • fderiv ℝ (actualRotationEntry d a b 0 0) y

/-- Read the second actual frame on the first actual parameter domain, rather
than treating the coordinate arrays from two different charts as identical. -/
def actualSecondFrameInFirst {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (y : E) : A1 :=
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  ((scalar d b (chart d a y)).comp (mfderiv 𝓘(ℝ, E) (𝓡 2) (chart d a) y)).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

private theorem actualRotationEntry_smoothAt {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (actualRotationEntry d a b i j) y := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  have hU := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)
  have hχ := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.1.contMDiffAt
    ((chart d a).open_source.mem_nhds hy.1)
  have he := ((CompletionOrientedNormalFrame.frameTransition_spec d a b).1 i j).contMDiffAt
    (hU.mem_nhds hy.2)
  exact (he.comp y hχ).contDiffAt

private theorem actualRotationEntry_derivative {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b)
    (i j : Fin 2) (u : E) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    fderiv ℝ (actualRotationEntry d a b i j) y u =
      mvfderiv (𝓡 2) (fun q => rotation d a b q i j) (chart d a y)
        (mfderiv 𝓘(ℝ, E) (𝓡 2) (chart d a) y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  let g := fun q => rotation d a b q i j
  let χ := chart d a
  have hU := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)
  have hχ := (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.1.contMDiffAt
    (χ.open_source.mem_nhds hy.1)
  have hg := ((CompletionOrientedNormalFrame.frameTransition_spec d a b).1 i j).contMDiffAt
    (hU.mem_nhds hy.2)
  have h := mvfderiv_comp_apply y
    (hg.mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
  rw [mvfderiv_eq_fderiv] at h
  change fderiv ℝ (g ∘ χ) y
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)) = _ at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

theorem actualSecondFrameInFirst_eq {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) :
    actualSecondFrameInFirst d a b y = connection d a y + actualRotationOneForm d a b y := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  ext u
  let X := mfderiv 𝓘(ℝ, E) (𝓡 2) (chart d a) y
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
  have h := CompletionScalarNormalReadout.scalarConnection_overlap d a b (chart d a y) hy.2 X
  have hc := actualRotationEntry_derivative d a b hy 0 0 u
  have hr := actualRotationEntry_derivative d a b hy 1 0 u
  change _ = mvfderiv (𝓡 2) _ (chart d a y) X at hc hr
  dsimp only at h
  rw [← hc, ← hr] at h
  simp only [actualSecondFrameInFirst, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, CompletionScalarNormalReadout.chartConnection_apply,
    actualRotationOneForm, add_apply, sub_apply,
    smul_apply, smul_eq_mul]
  change scalar d b (chart d a y) X =
    scalar d a (chart d a y) X +
      (actualRotationEntry d a b 0 0 y * fderiv ℝ (actualRotationEntry d a b 1 0) y u -
        actualRotationEntry d a b 1 0 y * fderiv ℝ (actualRotationEntry d a b 0 0) y u)
  have hh : scalar d b (chart d a y) X =
    scalar d a (chart d a y) X +
      actualRotationEntry d a b 0 0 y * fderiv ℝ (actualRotationEntry d a b 1 0) y u -
      actualRotationEntry d a b 1 0 y * fderiv ℝ (actualRotationEntry d a b 0 0) y u := h
  linarith

private theorem differentiableAt_derivative_of_smooth {f : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ ∞ f y) : DifferentiableAt ℝ (fderiv ℝ f) y := by
  have hf2 : ContDiffAt ℝ 2 f y := hf.of_le (by norm_num)
  obtain ⟨D, ⟨U, hU, hD⟩, hDs⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf2
  have he : fderiv ℝ f =ᶠ[𝓝 y] D := by
    filter_upwards [hU] with z hz
    exact (hD z hz).fderiv
  exact (hDs.differentiableAt (by simp)).congr_of_eventuallyEq he

private theorem orderedCurl_sub {A B : E → A1} {y : E}
    (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) (u v : E) :
    orderedCurl (fun z => A z - B z) y u v =
      orderedCurl A y u v - orderedCurl B y u v := by
  have hD : fderiv ℝ (fun z => A z - B z) y =
      fderiv ℝ A y - fderiv ℝ B y :=
    (hA.hasFDerivAt.sub hB.hasFDerivAt).fderiv
  simp only [orderedCurl, hD, sub_apply]
  ring

private theorem orderedCurl_add {A B : E → A1} {y : E}
    (hA : DifferentiableAt ℝ A y) (hB : DifferentiableAt ℝ B y) (u v : E) :
    orderedCurl (fun z => A z + B z) y u v =
      orderedCurl A y u v + orderedCurl B y u v := by
  have hD : fderiv ℝ (fun z => A z + B z) y =
      fderiv ℝ A y + fderiv ℝ B y :=
    (hA.hasFDerivAt.add hB.hasFDerivAt).fderiv
  simp only [orderedCurl, hD, add_apply]
  ring

private theorem orderedCurl_gradient {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ ∞ f y)
    (u v : E) :
    orderedCurl (fderiv ℝ f) y u v = 0 :=
  sub_eq_zero.mpr ((hf.isSymmSndFDerivAt (by simp)).eq u v)

private theorem unitPair_derivative {c r : E → ℝ} {y : E}
    (hc : DifferentiableAt ℝ c y) (hr : DifferentiableAt ℝ r y)
    (hunit : (fun z => c z * c z + r z * r z) =ᶠ[𝓝 y] (fun _ => 1)) (u : E) :
    c y * fderiv ℝ c y u + r y * fderiv ℝ r y u = 0 := by
  have hD : fderiv ℝ (fun z => c z * c z + r z * r z) y =
      (c y • fderiv ℝ c y + c y • fderiv ℝ c y) +
        (r y • fderiv ℝ r y + r y • fderiv ℝ r y) :=
    ((hc.hasFDerivAt.mul hc.hasFDerivAt).add
      (hr.hasFDerivAt.mul hr.hasFDerivAt)).fderiv
  rw [hunit.fderiv_eq (𝕜 := ℝ)] at hD
  have hzero : fderiv ℝ (fun _ : E => (1 : ℝ)) y = (0 : A1) :=
    (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) y).fderiv
  rw [hzero] at hD
  have h := congrArg (fun L : E →L[ℝ] ℝ => L u) hD
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul] at h
  linarith

private theorem unitPair_twoDirections {c r dcU dcV drU drV : ℝ}
    (hunit : c * c + r * r = 1) (hU : c * dcU + r * drU = 0) (hV : c * dcV + r * drV = 0) :
    dcU * drV - dcV * drU = 0 := by
  let W := dcU * drV - dcV * drU
  have hC : c * W = 0 := by
    calc
      c * W = drV * (c * dcU + r * drU) - drU * (c * dcV + r * drV) := by
        dsimp [W]
        ring
      _ = 0 := by simp [hU, hV]
  have hR : r * W = 0 := by
    calc
      r * W = dcU * (c * dcV + r * drV) - dcV * (c * dcU + r * drU) := by
        dsimp [W]
        ring
      _ = 0 := by simp [hU, hV]
  change W = 0
  calc
    W = (c * c + r * r) * W := by rw [hunit, one_mul]
    _ = c * (c * W) + r * (r * W) := by ring
    _ = 0 := by simp [hC, hR]

private theorem unitPair_angularClosed {c r : E → ℝ} {y : E}
    (hc : ContDiffAt ℝ ∞ c y) (hr : ContDiffAt ℝ ∞ r y)
    (hunit : (fun z => c z * c z + r z * r z) =ᶠ[𝓝 y] (fun _ => 1)) (u v : E) :
    orderedCurl (fun z => c z • fderiv ℝ r z - r z • fderiv ℝ c z) y u v = 0 := by
  have hc0 := hc.differentiableAt (by simp)
  have hr0 := hr.differentiableAt (by simp)
  have hc1 := differentiableAt_derivative_of_smooth hc
  have hr1 := differentiableAt_derivative_of_smooth hr
  have hw := unitPair_twoDirections hunit.self_of_nhds
    (unitPair_derivative hc0 hr0 hunit u) (unitPair_derivative hc0 hr0 hunit v)
  have hcr : DifferentiableAt ℝ (fun z => c z • fderiv ℝ r z) y := hc0.smul hr1
  have hrc : DifferentiableAt ℝ (fun z => r z • fderiv ℝ c z) y := hr0.smul hc1
  rw [orderedCurl_sub hcr hrc u v,
    orderedCurl_cutoff_rule hc0 hr1 u v, orderedCurl_cutoff_rule hr0 hc1 u v,
    orderedCurl_gradient hc u v, orderedCurl_gradient hr u v]
  nlinarith

theorem actualRotationOneForm_differentiableAt {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) :
    DifferentiableAt ℝ (actualRotationOneForm d a b) y := by
  have hc := actualRotationEntry_smoothAt d a b hy 0 0
  have hr := actualRotationEntry_smoothAt d a b hy 1 0
  have h₁ := (hc.differentiableAt (by simp)).smul (differentiableAt_derivative_of_smooth hr)
  have h₂ := (hr.differentiableAt (by simp)).smul (differentiableAt_derivative_of_smooth hc)
  exact h₁.sub h₂

theorem actualRotationOneForm_closed {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) {y : E} (hy : y ∈ actualOverlap d a b) (u v : E) :
    orderedCurl (actualRotationOneForm d a b) y u v = 0 := by
  let c := actualRotationEntry d a b 0 0
  let r := actualRotationEntry d a b 1 0
  have hc : ContDiffAt ℝ ∞ c y := actualRotationEntry_smoothAt d a b hy 0 0
  have hr : ContDiffAt ℝ ∞ r y := actualRotationEntry_smoothAt d a b hy 1 0
  have hunit : (fun z => c z * c z + r z * r z) =ᶠ[𝓝 y] (fun _ => 1) := by
    have hO := (actualOverlap_isOpen d a b).mem_nhds hy
    filter_upwards [hO] with z hz
    have h := ((CompletionOrientedNormalFrame.frameTransition_spec d a b).2
      (chart d a z) hz.2).2.2.2.2
    simpa only [c, r, actualRotationEntry, pow_two] using h
  exact unitPair_angularClosed hc hr hunit u v

/-- The cutoff input is the exact witness of M's stored existential output.
No choice of a second cutoff in the second chart enters these identities. -/
def actualSecondCut {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x) : E → A1 :=
  fun y => ψ y • actualSecondFrameInFirst d a b y

def actualCollarDefect {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x)
    (y u v : E) : ℝ :=
  fderiv ℝ (ψ : E → ℝ) y u * actualRotationOneForm d a b y v -
    fderiv ℝ (ψ : E → ℝ) y v * actualRotationOneForm d a b y u

theorem actualSecondCut_germ {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x)
    {y : E} (hy : y ∈ actualOverlap d a b) :
    actualSecondCut d a b x ψ =ᶠ[𝓝 y]
      (fun z => ψ z • connection d a z +
        ψ z • actualRotationOneForm d a b z) := by
  filter_upwards [(actualOverlap_isOpen d a b).mem_nhds hy] with z hz
  rw [actualSecondCut, actualSecondFrameInFirst_eq d a b hz, smul_add]

theorem actualCut_curvature_difference {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x)
    (hSmooth : ContDiff ℝ ∞ (fun z => ψ z • connection d a z))
    {y : E} (hy : y ∈ actualOverlap d a b) (u v : E) :
    orderedCurl (actualSecondCut d a b x ψ) y u v -
      orderedCurl (fun z => ψ z • connection d a z) y u v =
        actualCollarDefect d a b x ψ y u v := by
  let P := fun z => ψ z • connection d a z
  let φ := (ψ : E → ℝ)
  let τ := actualRotationOneForm d a b
  have hP : DifferentiableAt ℝ P y :=
    hSmooth.contDiffAt.differentiableAt (by simp)
  have hφSmooth : ContDiff ℝ ∞ φ := ψ.contDiff
  have hφ : DifferentiableAt ℝ φ y :=
    hφSmooth.contDiffAt.differentiableAt (by simp)
  have hτ : DifferentiableAt ℝ τ y := actualRotationOneForm_differentiableAt d a b hy
  have hΓ : fderiv ℝ (actualSecondCut d a b x ψ) y =
      fderiv ℝ (fun z => P z + φ z • τ z) y :=
    (actualSecondCut_germ d a b x ψ hy).fderiv_eq (𝕜 := ℝ)
  have hcurl : orderedCurl (actualSecondCut d a b x ψ) y u v =
      orderedCurl (fun z => P z + φ z • τ z) y u v := by
    simp only [orderedCurl, hΓ]
  have hcut : DifferentiableAt ℝ (fun z => φ z • τ z) y := hφ.smul hτ
  change orderedCurl (actualSecondCut d a b x ψ) y u v - orderedCurl P y u v = _
  rw [hcurl, orderedCurl_add hP hcut u v, orderedCurl_cutoff_rule hφ hτ u v]
  change orderedCurl P y u v +
      (φ y * orderedCurl τ y u v + actualCollarDefect d a b x ψ y u v) -
      orderedCurl P y u v = _
  have hτclosed : orderedCurl τ y u v = 0 := actualRotationOneForm_closed d a b hy u v
  rw [hτclosed, mul_zero, zero_add, add_sub_cancel_left]

private theorem actualCollarDefect_zero_inner {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x)
    {y : E} (hy : y ∈ Metric.ball x ψ.rIn) (u v : E) :
    actualCollarDefect d a b x ψ y u v = 0 := by
  have h : (ψ : E → ℝ) =ᶠ[𝓝 y] (fun _ => 1) := ψ.eventuallyEq_one_of_mem_ball hy
  have hD : fderiv ℝ (ψ : E → ℝ) y = 0 := by
    rw [h.fderiv_eq]
    simp
  simp only [actualCollarDefect, hD, zero_apply, zero_mul, sub_self]

private theorem actualCollarDefect_zero_outside {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x)
    {y : E} (hy : y ∉ Metric.closedBall x ψ.rOut) (u v : E) :
    actualCollarDefect d a b x ψ y u v = 0 := by
  have hn : y ∉ tsupport (ψ : E → ℝ) := by
    rw [ψ.tsupport_eq]
    exact hy
  have h : (ψ : E → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have hD : fderiv ℝ (ψ : E → ℝ) y = 0 := by
    rw [h.fderiv_eq]
    simp
  simp only [actualCollarDefect, hD, zero_apply, zero_mul, sub_self]

theorem actualCollarDefect_tsupport {K : Representative} (d : ImmersedDisk K)
    (a b : Completion.Surface d) (x : E) (ψ : ContDiffBump x) (u v : E) :
    tsupport (fun y => actualCollarDefect d a b x ψ y u v) ⊆
      Metric.closedBall x ψ.rOut \ Metric.ball x ψ.rIn := by
  have hClosed : IsClosed (Metric.closedBall x ψ.rOut \ Metric.ball x ψ.rIn) :=
    Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl
  apply closure_minimal _ hClosed
  intro y hy
  refine ⟨?_, ?_⟩
  · by_contra hn
    exact hy (actualCollarDefect_zero_outside d a b x ψ hn u v)
  · intro h
    exact hy (actualCollarDefect_zero_inner d a b x ψ h u v)

/-- Retain the original M witness and all of its compact chart data, and add
the actual transition law on the common parameter domain. The same ψ appears
in both cut connections; only the collar defect remains on the overlap. -/
theorem the_original_normal_chart_overlap_has_its_actual_compact_curvature_defect
    {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d)
      (x : Model 2) (hx : x ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source) :
      ∃ ψ : ContDiffBump x,
        let G := CompletionGeometryAssembly.geometryData d
        letI := G.ambientCharts
        letI := G.ambientManifold
        letI := G.surfaceCharts
        letI := G.surfaceManifold
        let χ := CompletionOrientedNormalFrame.surfaceChart d a
        let V := χ.source ∩ χ ⁻¹'
          (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
            CompletionNormalQuotientLocalFactory.localBaseSet d b)
        let c := fun y : Model 2 => CompletionOrientedNormalFrame.frameTransition d a b (χ y) 0 0
        let r := fun y : Model 2 => CompletionOrientedNormalFrame.frameTransition d a b (χ y) 1 0
        let τ : Model 2 → Model 2 →L[ℝ] ℝ :=
          fun y => c y • fderiv ℝ r y - r y • fderiv ℝ c y
        let A := CompletionScalarNormalReadout.chartConnection d a
        let P : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y • A y
        let U := Metric.ball x ψ.rIn
        let L := Metric.closedBall x ψ.rOut
        let Q : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y •
          (((CompletionScalarNormalReadout.scalarConnection d b (χ y)).comp
            (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y)).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap)
        let D := fun y u v : Model 2 =>
          fderiv ℝ (ψ : Model 2 → ℝ) y u * τ y v -
            fderiv ℝ (ψ : Model 2 → ℝ) y v * τ y u
        U ⊆ χ.source ∧ L ⊆ χ.source ∧
        ContDiff ℝ ∞ P ∧ tsupport P ⊆ L ∧ MemLp P 2 volume ∧
        MemLp (fderiv ℝ P) 2 volume ∧
        (∀ y ∈ U, (P =ᶠ[𝓝 y] A) ∧
          ∀ u v : Model 2, orderedCurl P y u v = orderedCurl A y u v) ∧
        (∀ u v : Model 2, ContDiff ℝ ∞ (fun y => orderedCurl P y u v) ∧
          tsupport (fun y => orderedCurl P y u v) ⊆ L ∧
          MemLp (fun y => orderedCurl P y u v) 2 volume) ∧
        (∀ u v : Model 2, tsupport (fun y => D y u v) ⊆ L \ U) ∧
        (∀ y ∈ V, ∀ u v : Model 2,
          orderedCurl τ y u v = 0 ∧
          orderedCurl Q y u v - orderedCurl P y u v = D y u v) ∧
        (∀ y ∈ V ∩ U, ∀ u v : Model 2,
          orderedCurl Q y u v = orderedCurl A y u v) := by
  obtain ⟨ψ, hU, hL, hP, hSupp, hLP, hDP, hCore, hCurl⟩ :=
    the_original_completed_normal_connection_has_its_actual_compact_chart_curvature d a x hx
  refine ⟨ψ, hU, hL, hP, hSupp, hLP, hDP, hCore, hCurl,
    actualCollarDefect_tsupport d a b x ψ, ?_, ?_⟩
  · intro y hy u v
    exact ⟨actualRotationOneForm_closed d a b hy u v,
      actualCut_curvature_difference d a b x ψ hP hy u v⟩
  · intro y hy u v
    have h := actualCut_curvature_difference d a b x ψ hP hy.1 u v
    rw [actualCollarDefect_zero_inner d a b x ψ hy.2 u v] at h
    exact (sub_eq_zero.mp h).trans ((hCore y hy.2).2 u v)

/-- Stock formula with its unused internal proof-binder renamed.
The directed call preserves the public named hx interface. -/
private theorem stock_formula_for_actual_overlap_named_api :
    ∀ {K : Representative} (d : ImmersedDisk K) (a b : Completion.Surface d)
      (x : Model 2) (_hx : x ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source),
      ∃ ψ : ContDiffBump x,
        let G := CompletionGeometryAssembly.geometryData d
        letI := G.ambientCharts
        letI := G.ambientManifold
        letI := G.surfaceCharts
        letI := G.surfaceManifold
        let χ := CompletionOrientedNormalFrame.surfaceChart d a
        let V := χ.source ∩ χ ⁻¹'
          (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
            CompletionNormalQuotientLocalFactory.localBaseSet d b)
        let c := fun y : Model 2 => CompletionOrientedNormalFrame.frameTransition d a b (χ y) 0 0
        let r := fun y : Model 2 => CompletionOrientedNormalFrame.frameTransition d a b (χ y) 1 0
        let τ : Model 2 → Model 2 →L[ℝ] ℝ :=
          fun y => c y • fderiv ℝ r y - r y • fderiv ℝ c y
        let A := CompletionScalarNormalReadout.chartConnection d a
        let P : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y • A y
        let U := Metric.ball x ψ.rIn
        let L := Metric.closedBall x ψ.rOut
        let Q : Model 2 → Model 2 →L[ℝ] ℝ := fun y => ψ y •
          (((CompletionScalarNormalReadout.scalarConnection d b (χ y)).comp
            (mfderiv 𝓘(ℝ, Model 2) (𝓡 2) χ y)).comp
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap)
        let D := fun y u v : Model 2 =>
          fderiv ℝ (ψ : Model 2 → ℝ) y u * τ y v -
            fderiv ℝ (ψ : Model 2 → ℝ) y v * τ y u
        U ⊆ χ.source ∧ L ⊆ χ.source ∧
        ContDiff ℝ ∞ P ∧ tsupport P ⊆ L ∧ MemLp P 2 volume ∧
        MemLp (fderiv ℝ P) 2 volume ∧
        (∀ y ∈ U, (P =ᶠ[𝓝 y] A) ∧
          ∀ u v : Model 2, orderedCurl P y u v = orderedCurl A y u v) ∧
        (∀ u v : Model 2, ContDiff ℝ ∞ (fun y => orderedCurl P y u v) ∧
          tsupport (fun y => orderedCurl P y u v) ⊆ L ∧
          MemLp (fun y => orderedCurl P y u v) 2 volume) ∧
        (∀ u v : Model 2, tsupport (fun y => D y u v) ⊆ L \ U) ∧
        (∀ y ∈ V, ∀ u v : Model 2,
          orderedCurl τ y u v = 0 ∧
          orderedCurl Q y u v - orderedCurl P y u v = D y u v) ∧
        (∀ y ∈ V ∩ U, ∀ u v : Model 2,
          orderedCurl Q y u v = orderedCurl A y u v) := by
  intro K d a b x hx
  exact the_original_normal_chart_overlap_has_its_actual_compact_curvature_defect (K := K) (d := d) (a := a) (b := b) (x := x) (hx := hx)

end KnotHolonomy.ProofExecution20261113.OriginalNormalChartOverlapHasItsActualCompactCurvatureDefect
