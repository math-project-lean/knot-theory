import KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold Topology
open scoped _root_.Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsNativePositiveEndFlatness

local notation "E" => Model 2
local notation "End" => Circle × Completion.PositiveTime
local notation "IE" => Completion.surfaceEndModel
local notation "IS" => 𝓡 2
local notation "χ" => CompletionOrientedNormalFrame.surfaceChart
local notation "base" => CompletionNormalQuotientLocalFactory.localBaseSet
local notation "iEnd" => CompletionNativeEndNormalMetric.endSurface
local notation "frm" => CompletionOrientedNormalFrame.orientedNormalFrame
local notation "nfrm" => CompletionNativeEndNormalMetric.endNormalFrame
local notation "T" => CompletionOrientedNormalFrame.nativeTransition
local notation "A" => CompletionScalarNormalReadout.chartConnection
local notation "α" => CompletionScalarNormalReadout.scalarConnection

/-- Actual inverse on the range of the same positive cylinder, with neither
a compact-seam specialization nor a replacement surface. -/
private theorem nativeInverse {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (q : End) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    ∃ ψ : Completion.Surface d → End,
      ContMDiffOn IS IE ∞ ψ (range (iEnd d side)) ∧
      (∀ p, ψ (iEnd d side p) = p) ∧
      (∀ z ∈ range (iEnd d side), iEnd d side (ψ z) = z) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  let φ := iEnd d side
  have hO : IsOpenEmbedding φ := by
    cases side with
    | false => exact G.innerOpenSurfaceEnd_openEmbedding
    | true => exact G.outerOpenSurfaceEnd_openEmbedding
  have hI : IsImmersion IE IS ∞ φ := by
    cases side with
    | false => exact G.innerOpenSurfaceEnd_immersion
    | true => exact G.outerOpenSurfaceEnd_immersion
  let : Nonempty End := ⟨q⟩
  let e := hO.toOpenPartialHomeomorph φ
  have hr : ∀ z ∈ range φ, φ (e.symm z) = z :=
    fun _ hz => hO.toOpenPartialHomeomorph_right_inv φ hz
  have hs : ContMDiffOn IS IE ∞ e.symm (range φ) := by
    intro z hz
    have hT : z ∈ e.target := by simpa [e] using hz
    have hG : (φ ∘ e.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [hO.isOpen_range.mem_nhds hz] with w hw
      exact hr w hw
    exact ((ContMDiffAt.iff_comp_isImmersionAt (hI.isImmersionAt (e.symm z))).2
      ⟨e.continuousAt_symm hT, contMDiffAt_id.congr_of_eventuallyEq hG⟩).contMDiffWithinAt
  exact ⟨e.symm, hs, fun p => hO.injective (hr (φ p) ⟨p, rfl⟩), hr⟩

private def nativeColumn {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (side : Bool) (j : Fin 2) (p : End) : E :=
  (nfrm d side p).symm (frm d a j (iEnd d side p))

private theorem nativeColumn_entry {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (side : Bool) (j k : Fin 2) (p : End) :
    nativeColumn d a side j p k = T d a side p k j := by
  symm
  simp [nativeColumn, CompletionOrientedNormalFrame.nativeTransition,
    CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private theorem nativeColumn_inner {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (side : Bool) (p : End) (hp : iEnd d side p ∈ base d a)
    (j k : Fin 2) :
    inner ℝ (nativeColumn d a side j p) (nativeColumn d a side k p) =
      if j = k then 1 else 0 := by
  have h := ((CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).2.2 _ hp).2.1 j k
  simpa only [CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner,
    nativeColumn] using h

/-- This uses the actual inverse of the chart lift in B144. It recovers the
endomorphism-valued source coordinate of the original oriented section. -/
private theorem nativeColumn_smoothAt {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (side : Bool) (j : Fin 2) (p : End)
    (hp : iEnd d side p ∈ base d a) :
    ContMDiffAt IE 𝓘(ℝ, E) ∞ (nativeColumn d a side j) p := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let := CompletionNormalFiberBundle.normalFiberBundle d
  let := CompletionNormalVectorBundle.normalVectorBundle d
  let := CompletionRelativeNormalConnection.normalSmoothBundle d
  let e := CompletionNormalQuotientTrivialization.quotientTrivialization d a
  let := CompletionNormalFiberBundle.quotientTrivialization_memAtlas d a
  have hB : IsOpen (base d a) := CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a
  have hi := CompletionNativeEndNormalMetric.endSurface_smooth d side
  have hn : (iEnd d side) ⁻¹' base d a ∈ 𝓝 p :=
    (hB.preimage hi.continuous).mem_nhds hp
  have he : iEnd d side p ∈ e.baseSet := by
    simpa [e, CompletionNormalQuotientTrivialization.quotientTrivialization_baseSet] using hp
  have hF := ((CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).1 j).contMDiffAt
    (hB.mem_nhds hp)
  have hFc := (e.contMDiffAt_section_iff he).mp hF
  have hInv := (CompletionNativeEndNormalMetric.chartEndInverse_smoothOn d side a).contMDiffAt hn
  have hprod := hInv.clm_apply (hFc.comp p hi.contMDiffAt)
  apply hprod.congr_of_eventuallyEq
  filter_upwards [hn] with z hz
  symm
  have hz' : iEnd d side z ∈ base d a := hz
  have hcoord := CompletionNormalQuotientTrivialization.quotientTrivialization_fiber
    d a (iEnd d side z) hz' (frm d a j (iEnd d side z))
  change CompletionNativeEndNormalMetric.chartEndInverse d side a z
      (e (Bundle.TotalSpace.mk' E (iEnd d side z) (frm d a j (iEnd d side z)))).2 = _
  rw [hcoord, CompletionNativeEndNormalMetric.chartEndInverse]
  dsimp only
  rw [CompletionNativeEndNormalMetric.chartEndLift_actual d side a z hz',
    ContinuousLinearMap.inverse_equiv]
  simp [CompletionNativeEndNormalMetric.chartEndFrame, nativeColumn]

private theorem scalar_native {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (side : Bool) (p : End) (hp : iEnd d side p ∈ base d a) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.surfaceCharts
    ∀ X : TangentSpace IE p,
    α d a (iEnd d side p) (mfderiv IE IS (iEnd d side) p X) =
      inner ℝ (nativeColumn d a side 1 p)
        (mfderiv IE 𝓘(ℝ,E) (nativeColumn d a side 0) p X) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let := CompletionNormalFiberBundle.normalFiberBundle d
  let := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro X
  have hF := (((CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).1 0).contMDiffAt
    ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hp)).mdifferentiableAt
      (by simp)
  rw [CompletionScalarNormalReadout.scalarConnection_apply,
    CompletionMetricCompatibleNormalConnection.metricNormalConnection_end,
    CompletionRelativeNormalConnection.relativeNormalConnection_end_formula d side p
      (frm d a 0) hF X,
    CompletionRelativeNormalMetric.relativeInnerCLM_apply,
    CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner]
  let v : E := mfderiv IE 𝓘(ℝ,E) (nativeColumn d a side 0) p X
  change inner ℝ (nativeColumn d a side 1 p) ((nfrm d side p).symm ((nfrm d side p) v)) =
    inner ℝ (nativeColumn d a side 1 p) v
  exact congrArg (fun w : E => inner ℝ (nativeColumn d a side 1 p) w)
    ((nfrm d side p).symm_apply_apply v)

private theorem chart_native {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (side : Bool) (y : E) (P : E → End)
    (hP : ContMDiffAt 𝓘(ℝ,E) IE ∞ P y)
    (hχ : (iEnd d side ∘ P) =ᶠ[𝓝 y] χ d a)
    (hB : iEnd d side (P y) ∈ base d a) (u : E) :
    A d a y u = inner ℝ (nativeColumn d a side 1 (P y))
      (fderiv ℝ (nativeColumn d a side 0 ∘ P) y u) := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let N := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let X : TangentSpace IE (P y) := mfderiv 𝓘(ℝ,E) IE P y (N.symm u)
  have hAt : iEnd d side (P y) = χ d a y := hχ.eq_of_nhds
  have hp := hP.mdifferentiableAt (by simp)
  have hi := (CompletionNativeEndNormalMetric.endSurface_smooth d side).mdifferentiableAt (x := P y) (by simp)
  have hPush : mfderiv IE IS (iEnd d side) (P y) X =
      mfderiv 𝓘(ℝ,E) IS (χ d a) y (N.symm u) := by
    calc
      _ = mfderiv 𝓘(ℝ,E) IS (iEnd d side ∘ P) y (N.symm u) :=
        (mfderiv_comp_apply y hi hp (N.symm u)).symm
      _ = _ := by
        rw [hχ.mfderiv_eq]
        rfl
  have hCol := mfderiv_comp_apply y ((nativeColumn_smoothAt d a side 0 (P y) hB).mdifferentiableAt
    (by simp)) hp (N.symm u)
  rw [mfderiv_eq_fderiv] at hCol
  let N' := NormedSpace.fromTangentSpace (𝕜 := ℝ) (nativeColumn d a side 0 (P y))
  change N'.symm (fderiv ℝ (nativeColumn d a side 0 ∘ P) y (N (N.symm u))) =
    mfderiv IE 𝓘(ℝ,E) (nativeColumn d a side 0) (P y) X at hCol
  rw [N.apply_symm_apply] at hCol
  have hCol' : (mfderiv IE 𝓘(ℝ,E) (nativeColumn d a side 0) (P y) X : E) =
      fderiv ℝ (nativeColumn d a side 0 ∘ P) y u := by
    rw [← hCol]
    rfl
  calc
    _ = α d a (iEnd d side (P y)) (mfderiv IE IS (iEnd d side) (P y) X) := by
      rw [CompletionScalarNormalReadout.chartConnection_apply, hPush, hAt]
    _ = _ := by rw [scalar_native d a side (P y) hB X, hCol']

private theorem inner_components (u v : E) :
    inner ℝ u v = v 0 * u 0 + v 1 * u 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private theorem differentiableAt_derivative {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ (fderiv ℝ f) x := by
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  obtain ⟨D, ⟨U, hU, hD⟩, hDs⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp hf2
  have hEq : fderiv ℝ f =ᶠ[𝓝 x] D := by
    filter_upwards [hU] with z hz
    exact (hD z hz).fderiv
  exact (hDs.differentiableAt (by simp)).congr_of_eventuallyEq hEq

private theorem tangentToUnit {f g : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y)
    (hUnit : (fun z => f z * f z + g z * g z) =ᶠ[𝓝 y] fun _ => (1 : ℝ)) (u : E) :
    f y * fderiv ℝ f y u + g y * fderiv ℝ g y u = 0 := by
  have h := ((hf.hasFDerivAt.mul hf.hasFDerivAt).add
    (hg.hasFDerivAt.mul hg.hasFDerivAt)).fderiv
  change fderiv ℝ (fun z => f z * f z + g z * g z) y = _ at h
  have hz : fderiv ℝ (fun z => f z * f z + g z * g z) y = 0 := by
    rw [hUnit.fderiv_eq (𝕜 := ℝ)]
    exact fderiv_const_apply (𝕜 := ℝ) (1 : ℝ)
  rw [hz] at h
  have hu := congrArg (fun L : E →L[ℝ] ℝ => L u) h
  simp only [zero_apply, add_apply, smul_apply, smul_eq_mul] at hu
  linear_combination -(1 / 2 : ℝ) * hu

/-- The tangent columns of an orthogonal matrix have zero mixed pairing.
This calculation works with either determinant sign and makes no global
selection of a rotation angle. -/
private theorem cross_tangent_zero {a b c d x y z w : ℝ}
    (hab : a*a + b*b = 1) (hcd : c*c + d*d = 1)
    (hort : a*c + b*d = 0) (hx : a*x + b*y = 0) (hz : c*z + d*w = 0) :
    x*z + y*w = 0 := by
  have h1 : x = -b * (a*y - b*x) := by linear_combination a * hx - x * hab
  have h2 : y = a * (a*y - b*x) := by linear_combination b * hx - y * hab
  have h3 : z = -d * (c*w - d*z) := by linear_combination c * hz - z * hcd
  have h4 : w = c * (c*w - d*z) := by linear_combination d * hz - w * hcd
  calc
    _ = (-b * (a*y - b*x)) * (-d * (c*w - d*z)) +
        (a * (a*y - b*x)) * (c * (c*w - d*z)) :=
      calc
        _ = (-b * (a*y - b*x)) * z + (a * (a*y - b*x)) * w := by
          exact h1 ▸ h2 ▸ rfl
        _ = _ := by exact h3 ▸ h4 ▸ rfl
    _ = 0 := by linear_combination (a*y-b*x)*(c*w-d*z) * hort

private theorem orderedCurl_zero {f g r s : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y)
    (hr : ContDiffAt ℝ ∞ r y) (hs : ContDiffAt ℝ ∞ s y)
    (h0 : (fun z => f z*f z + g z*g z) =ᶠ[𝓝 y] fun _ => (1 : ℝ))
    (h1 : (fun z => r z*r z + s z*s z) =ᶠ[𝓝 y] fun _ => (1 : ℝ))
    (h01 : f y*r y + g y*s y = 0) (u v : E) :
    let B := fun z => r z • fderiv ℝ f z + s z • fderiv ℝ g z
    fderiv ℝ B y u v = fderiv ℝ B y v u := by
  dsimp only
  have hf' := hf.differentiableAt (by simp)
  have hg' := hg.differentiableAt (by simp)
  have hr' := hr.differentiableAt (by simp)
  have hs' := hs.differentiableAt (by simp)
  have hU := cross_tangent_zero h0.eq_of_nhds h1.eq_of_nhds h01
    (tangentToUnit hf' hg' h0 v) (tangentToUnit hr' hs' h1 u)
  have hV := cross_tangent_zero h0.eq_of_nhds h1.eq_of_nhds h01
    (tangentToUnit hf' hg' h0 u) (tangentToUnit hr' hs' h1 v)
  have hD := ((hr'.hasFDerivAt.smul (differentiableAt_derivative hf).hasFDerivAt).add
    (hs'.hasFDerivAt.smul (differentiableAt_derivative hg).hasFDerivAt)).fderiv
  change fderiv ℝ (fun z => r z • fderiv ℝ f z + s z • fderiv ℝ g z) y = _ at hD
  rw [hD]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [(hf.isSymmSndFDerivAt (by simp)).eq u v, (hg.isSymmSndFDerivAt (by simp)).eq u v]
  linear_combination hU - hV

private theorem proj_smooth {C : E → E} {z : E} (h : ContDiffAt ℝ ∞ C z) (k : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => C y k) z :=
  ((EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.contDiffAt).comp z h

private theorem proj_deriv {C : E → E} {z : E} (h : DifferentiableAt ℝ C z)
    (k : Fin 2) (u : E) :
    fderiv ℝ (fun y => C y k) z u = (fderiv ℝ C z u) k := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj k
  change fderiv ℝ (L ∘ C) z u = L (fderiv ℝ C z u)
  rw [fderiv_comp z L.differentiableAt h, L.fderiv]
  rfl

/-- On either genuine positive end of the same completed disk the actual chart
coefficient is the first native column derivative paired with the second
column. This identity holds as a germ; its two ordered derivatives agree. -/
theorem the_original_completed_disk_has_its_native_positive_end_flatness
    {K : Representative} (d : ImmersedDisk K) (side : Bool)
      (q : Circle × Completion.PositiveTime) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ ψ : Completion.Surface d → (Circle × Completion.PositiveTime),
      ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ ψ
        (range (CompletionNativeEndNormalMetric.endSurface d side)) ∧
      (∀ p, ψ (CompletionNativeEndNormalMetric.endSurface d side p) = p) ∧
      (∀ z ∈ range (CompletionNativeEndNormalMetric.endSurface d side),
        CompletionNativeEndNormalMetric.endSurface d side (ψ z) = z) ∧
      ∀ (a : Completion.Surface d) (y : Model 2),
        y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source →
        CompletionOrientedNormalFrame.surfaceChart d a y ∈ range (CompletionNativeEndNormalMetric.endSurface d side) →
        ∃ C : Model 2 → Fin 2 → Model 2,
          (∀ z j k, C z j k = CompletionOrientedNormalFrame.nativeTransition d a side
            (ψ (CompletionOrientedNormalFrame.surfaceChart d a z)) k j) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun z => C z j) y) ∧
          (∀ᶠ z in 𝓝 y, ∀ u, CompletionScalarNormalReadout.chartConnection d a z u =
            inner ℝ (C z 1) (fderiv ℝ (fun w => C w 0) z u)) ∧
          ∀ u v, fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y u v -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u = 0 := by
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  dsimp only
  obtain ⟨ψ, hψ, hleft, hright⟩ := nativeInverse d side q
  refine ⟨ψ, hψ, hleft, hright, ?_⟩
  intro a y hy hyR
  let U := (χ d a).source ∩ (χ d a) ⁻¹' range (iEnd d side)
  let P := ψ ∘ χ d a
  let C := fun z j => nativeColumn d a side j (P z)
  have hOpen : IsOpen (range (iEnd d side)) := by
    cases side with
    | false => exact G.innerOpenSurfaceEnd_openEmbedding.isOpen_range
    | true => exact G.outerOpenSurfaceEnd_openEmbedding.isOpen_range
  have hχAt : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ,E) IS ∞ (χ d a) z := by
    intro z hz
    exact (CompletionOrientedNormalFrame.surfaceChart_spec d a).2.2.1.contMDiffAt
      ((χ d a).open_source.mem_nhds hz.1)
  have hNb : ∀ z ∈ U, U ∈ 𝓝 z := by
    intro z hz
    exact inter_mem ((χ d a).open_source.mem_nhds hz.1)
      ((hχAt z hz).continuousAt.preimage_mem_nhds (hOpen.mem_nhds hz.2))
  have hP : ∀ z ∈ U, ContMDiffAt 𝓘(ℝ,E) IE ∞ P z := by
    intro z hz
    exact (hψ.contMDiffAt (hOpen.mem_nhds hz.2)).comp z (hχAt z hz)
  have hR : ∀ z ∈ U, iEnd d side (P z) = χ d a z :=
    fun z hz => hright (χ d a z) hz.2
  have hBase : ∀ z ∈ U, iEnd d side (P z) ∈ base d a := by
    intro z hz
    rw [hR z hz, ← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1]
    exact (χ d a).map_source hz.1
  have hC : ∀ z ∈ U, ∀ j, ContDiffAt ℝ ∞ (fun w => C w j) z := by
    intro z hz j
    exact ((nativeColumn_smoothAt d a side j (P z) (hBase z hz)).comp z (hP z hz)).contDiffAt
  have hEq : ∀ᶠ z in 𝓝 y, ∀ u, A d a z u =
      inner ℝ (C z 1) (fderiv ℝ (fun w => C w 0) z u) := by
    filter_upwards [hNb y ⟨hy, hyR⟩] with z hz
    have hG : iEnd d side ∘ P =ᶠ[𝓝 z] χ d a := by
      filter_upwards [hNb z hz] with w hw
      exact hR w hw
    exact chart_native d a side z P (hP z hz) hG (hBase z hz)
  refine ⟨C, fun z j k => nativeColumn_entry d a side j k (P z), hC y ⟨hy, hyR⟩, hEq, ?_⟩
  intro u v
  let f := fun z => C z 0 0
  let g := fun z => C z 0 1
  let r := fun z => C z 1 0
  let s := fun z => C z 1 1
  have h0 : (fun z => f z*f z + g z*g z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hNb y ⟨hy, hyR⟩] with z hz
    have h := nativeColumn_inner d a side (P z) (hBase z hz) 0 0
    change inner ℝ (C z 0) (C z 0) = (if (0 : Fin 2) = 0 then 1 else 0) at h
    have h00 : (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    rw [inner_components, h00] at h
    exact h
  have h1 : (fun z => r z*r z + s z*s z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    filter_upwards [hNb y ⟨hy, hyR⟩] with z hz
    have h := nativeColumn_inner d a side (P z) (hBase z hz) 1 1
    change inner ℝ (C z 1) (C z 1) = (if (1 : Fin 2) = 1 then 1 else 0) at h
    have h11 : (if (1 : Fin 2) = 1 then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
    rw [inner_components, h11] at h
    exact h
  have h01 : f y*r y + g y*s y = 0 := by
    have h := nativeColumn_inner d a side (P y) (hBase y ⟨hy, hyR⟩) 1 0
    change inner ℝ (C y 1) (C y 0) = (if (1 : Fin 2) = 0 then 1 else 0) at h
    rw [inner_components, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at h
    exact h
  have hA : A d a =ᶠ[𝓝 y] fun z => r z • fderiv ℝ f z + s z • fderiv ℝ g z := by
    filter_upwards [hNb y ⟨hy, hyR⟩, hEq] with z hz hPoint
    ext b
    have hc := (hC z hz 0).differentiableAt (by simp)
    rw [hPoint b, inner_components]
    change fderiv ℝ (fun w => C w 0) z b 0 * r z +
      fderiv ℝ (fun w => C w 0) z b 1 * s z =
        r z * fderiv ℝ f z b + s z * fderiv ℝ g z b
    rw [show fderiv ℝ f z b = fderiv ℝ (fun w => C w 0) z b 0 from proj_deriv hc 0 b,
      show fderiv ℝ g z b = fderiv ℝ (fun w => C w 0) z b 1 from proj_deriv hc 1 b]
    ring
  rw [hA.fderiv_eq (𝕜 := ℝ)]
  exact sub_eq_zero.mpr (orderedCurl_zero
    (proj_smooth (hC y ⟨hy, hyR⟩ 0) 0) (proj_smooth (hC y ⟨hy, hyR⟩ 0) 1)
    (proj_smooth (hC y ⟨hy, hyR⟩ 1) 0) (proj_smooth (hC y ⟨hy, hyR⟩ 1) 1)
    h0 h1 h01 u v)


private theorem anonymous_native_end_contract_from_actual_named_end :
    ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool)
      (_ : Circle × Completion.PositiveTime),
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ ψ : Completion.Surface d → (Circle × Completion.PositiveTime),
      ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ ψ
        (range (CompletionNativeEndNormalMetric.endSurface d side)) ∧
      (∀ p, ψ (CompletionNativeEndNormalMetric.endSurface d side p) = p) ∧
      (∀ z ∈ range (CompletionNativeEndNormalMetric.endSurface d side),
        CompletionNativeEndNormalMetric.endSurface d side (ψ z) = z) ∧
      ∀ (a : Completion.Surface d) (y : Model 2),
        y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source →
        CompletionOrientedNormalFrame.surfaceChart d a y ∈ range (CompletionNativeEndNormalMetric.endSurface d side) →
        ∃ C : Model 2 → Fin 2 → Model 2,
          (∀ z j k, C z j k = CompletionOrientedNormalFrame.nativeTransition d a side
            (ψ (CompletionOrientedNormalFrame.surfaceChart d a z)) k j) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun z => C z j) y) ∧
          (∀ᶠ z in 𝓝 y, ∀ u, CompletionScalarNormalReadout.chartConnection d a z u =
            inner ℝ (C z 1) (fderiv ℝ (fun w => C w 0) z u)) ∧
          ∀ u v, fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y u v -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u = 0 :=
  @the_original_completed_disk_has_its_native_positive_end_flatness

private theorem actual_named_end_contract_from_anonymous_native_end
    {K : Representative} (d : ImmersedDisk K) (side : Bool)
      (q : Circle × Completion.PositiveTime) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ ψ : Completion.Surface d → (Circle × Completion.PositiveTime),
      ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ ψ
        (range (CompletionNativeEndNormalMetric.endSurface d side)) ∧
      (∀ p, ψ (CompletionNativeEndNormalMetric.endSurface d side p) = p) ∧
      (∀ z ∈ range (CompletionNativeEndNormalMetric.endSurface d side),
        CompletionNativeEndNormalMetric.endSurface d side (ψ z) = z) ∧
      ∀ (a : Completion.Surface d) (y : Model 2),
        y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source →
        CompletionOrientedNormalFrame.surfaceChart d a y ∈ range (CompletionNativeEndNormalMetric.endSurface d side) →
        ∃ C : Model 2 → Fin 2 → Model 2,
          (∀ z j k, C z j k = CompletionOrientedNormalFrame.nativeTransition d a side
            (ψ (CompletionOrientedNormalFrame.surfaceChart d a z)) k j) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun z => C z j) y) ∧
          (∀ᶠ z in 𝓝 y, ∀ u, CompletionScalarNormalReadout.chartConnection d a z u =
            inner ℝ (C z 1) (fderiv ℝ (fun w => C w 0) z u)) ∧
          ∀ u v, fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y u v -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u = 0 :=
  @anonymous_native_end_contract_from_actual_named_end K d side q

private theorem actual_native_end_point_argument_stays_named
    {K : Representative} (d : ImmersedDisk K) (side : Bool)
      (q : Circle × Completion.PositiveTime) :
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ ψ : Completion.Surface d → (Circle × Completion.PositiveTime),
      ContMDiffOn (𝓡 2) Completion.surfaceEndModel ∞ ψ
        (range (CompletionNativeEndNormalMetric.endSurface d side)) ∧
      (∀ p, ψ (CompletionNativeEndNormalMetric.endSurface d side p) = p) ∧
      (∀ z ∈ range (CompletionNativeEndNormalMetric.endSurface d side),
        CompletionNativeEndNormalMetric.endSurface d side (ψ z) = z) ∧
      ∀ (a : Completion.Surface d) (y : Model 2),
        y ∈ (CompletionOrientedNormalFrame.surfaceChart d a).source →
        CompletionOrientedNormalFrame.surfaceChart d a y ∈ range (CompletionNativeEndNormalMetric.endSurface d side) →
        ∃ C : Model 2 → Fin 2 → Model 2,
          (∀ z j k, C z j k = CompletionOrientedNormalFrame.nativeTransition d a side
            (ψ (CompletionOrientedNormalFrame.surfaceChart d a z)) k j) ∧
          (∀ j, ContDiffAt ℝ ∞ (fun z => C z j) y) ∧
          (∀ᶠ z in 𝓝 y, ∀ u, CompletionScalarNormalReadout.chartConnection d a z u =
            inner ℝ (C z 1) (fderiv ℝ (fun w => C w 0) z u)) ∧
          ∀ u v, fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y u v -
            fderiv ℝ (CompletionScalarNormalReadout.chartConnection d a) y v u = 0 :=
  the_original_completed_disk_has_its_native_positive_end_flatness (K := K) (d := d) (side := side) (q := q)

end KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsNativePositiveEndFlatness
