import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open scoped Topology ContDiff MeasureTheory ENNReal Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay (Z2 Z3 Z4 tubeFaceCoord bulkCoord₄ tangentPart)
open KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes (polarEmbedding)
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement (originalGlobalNativeRelativeThreeForm)
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
namespace KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
universe u
local notation "N4" => Model 4
local notation "I4" => 𝓘(ℝ, N4)
local notation "IR" => 𝓘(ℝ, ℝ)

open private tube_membership coordinate_tubes_mono coordinate_tube_compact same_chart_normal_radius_positive from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private polar_normal_radius polar_map_contDiff original_polar_columns from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes

section OriginalGeometry
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

/-- The exact original adapted chart inverse on the regular complement.
No extension of either connection, and no replacement radius. -/
def actualAdaptedRadius (C : ASDGeometry.AdaptedNormalChart G) (p : P) : ℝ :=
  ‖ASDGeometry.normalProjection (C.chart.symm p.val)‖

def actualAdaptedRegularChart (C : ASDGeometry.AdaptedNormalChart G) : Set P :=
  (Subtype.val : P → Completion.Ambient d) ⁻¹' C.chart.target

def actualAdaptedClosedShell (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (a e : ℝ) : Set P :=
  actualRegularRegion C (originalCoordinateTube lo hi e ∩
    {x | a ≤ ‖ASDGeometry.normalProjection x‖})

/-- This support condition is tangential and refers only to the actual
chart. In particular it does not require support bounded away from the
axis or require the original multiplier to have compact support in P. -/
def actualAdaptedTangentialSupport (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (ψ : P → ℝ) : Prop :=
  ∀ p, ψ p ≠ 0 → p ∈ actualAdaptedRegularChart C ∧
    tangentPart (bulkCoord₄ (C.chart.symm p.val)) ∈ Icc lo hi

/-- Independently oriented, canonically smoothed increasing real ramp,
with transition values inside its named true radial interval. -/
def actualRadialRamp (a b : ℝ) (r : ℝ) : ℝ :=
  Real.smoothTransition ((r-a)/(b-a))

def actualAdaptedRadialBand (C : ASDGeometry.AdaptedNormalChart G)
    (a b c e : ℝ) (p : P) : ℝ :=
  actualRadialRamp a b (actualAdaptedRadius C p) - actualRadialRamp c e (actualAdaptedRadius C p)

def actualAdaptedRadialTest (C : ASDGeometry.AdaptedNormalChart G)
    (a b c e : ℝ) (ψ : P → ℝ) (p : P) : ℝ :=
  ψ p * actualAdaptedRadialBand C a b c e p

theorem actual_adapted_regular_chart_open (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpen (actualAdaptedRegularChart C) :=
  C.chart.open_target.preimage continuous_subtype_val

private theorem actual_adapted_point_outside_axis (p : P) :
    p.val ∉ range (Completion.surfaceMap d) := p.property

private theorem coordinates_in_original_target (C : ASDGeometry.AdaptedNormalChart G)
    {p : P} (hp : p ∈ actualAdaptedRegularChart C) :
    C.chart.symm p.val ∈ C.chart.source :=
  C.chart.map_target hp

theorem actual_adapted_radius_positive_at (C : ASDGeometry.AdaptedNormalChart G)
    {p : P} (hp : p ∈ actualAdaptedRegularChart C) : 0 < actualAdaptedRadius C p := by
  apply (same_chart_normal_radius_positive C (coordinates_in_original_target C hp)).mp
  rw [C.chart.right_inv hp]
  exact actual_adapted_point_outside_axis p

theorem actual_adapted_radius_smooth_at (C : ASDGeometry.AdaptedNormalChart G)
    {p : P} (hp : p ∈ actualAdaptedRegularChart C) :
    ContMDiffAt I4 IR ∞ (actualAdaptedRadius C) p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let n : P → N4 := fun q => C.chart.symm q.val
  have hInv : ContMDiffAt I4 I4 ∞ n p :=
    (C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)).comp p
      (contMDiff_subtype_val (I := I4) (n := ∞) (U := G.complementOpen)).contMDiffAt
  have hn : ContMDiffAt I4 (𝓘(ℝ, Model 2)) ∞
      (ASDGeometry.normalProjection ∘ n) p :=
    ASDGeometry.normalProjection.contDiff.contMDiff.contMDiffAt.comp p hInv
  have hNorm : ContDiffAt ℝ ∞ (norm : Model 2 → ℝ) (ASDGeometry.normalProjection (n p)) :=
    contDiffAt_norm ℝ (norm_pos_iff.mp (actual_adapted_radius_positive_at C hp))
  exact hNorm.contMDiffAt.comp p hn

theorem actual_adapted_closed_shell_mem_iff (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (a e : ℝ) (hC : originalCoordinateTube lo hi e ⊆ C.chart.source) (p : P) :
    p ∈ actualAdaptedClosedShell C lo hi a e ↔
    p ∈ actualAdaptedRegularChart C ∧
      C.chart.symm p.val ∈ originalCoordinateTube lo hi e ∧ a ≤ actualAdaptedRadius C p := by
  change p.val ∈ C.chart '' (originalCoordinateTube lo hi e ∩ _) ↔ _
  constructor
  · rintro ⟨x, ⟨hx, ha⟩, hx'⟩
    have hT : p ∈ actualAdaptedRegularChart C := by
      change p.val ∈ C.chart.target
      rw [← hx']
      exact C.chart.map_source (hC hx)
    have he : C.chart.symm p.val = x := by rw [← hx', C.chart.left_inv (hC hx)]
    refine ⟨hT, he.symm ▸ hx, ?_⟩
    change a ≤ ‖ASDGeometry.normalProjection x‖ at ha
    simpa only [actualAdaptedRadius, he] using ha
  · rintro ⟨hp, ht, ha⟩
    exact ⟨C.chart.symm p.val, ⟨ht, ha⟩, C.chart.right_inv hp⟩

theorem actual_adapted_closed_shell_compact (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (a e : ℝ) (ha : 0 < a)
    (hC : originalCoordinateTube lo hi e ⊆ C.chart.source) :
    IsCompact (actualAdaptedClosedShell C lo hi a e) := by
  let D := originalCoordinateTube lo hi e ∩ {x | a ≤ ‖ASDGeometry.normalProjection x‖}
  have hD : IsCompact D := (coordinate_tube_compact lo hi e).inter_right
    (isClosed_le continuous_const (continuous_norm.comp ASDGeometry.normalProjection.continuous))
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let f : D → P := fun x => ⟨C.chart x.val,
    (same_chart_normal_radius_positive C (hC x.property.1)).mpr (ha.trans_le x.property.2)⟩
  have hf : Continuous f :=
    (continuousOn_iff_continuous_domRestrict.mp (C.chart.continuousOn.mono
      (show D ⊆ C.chart.source from fun x hx => hC hx.1))).subtype_mk _
  have hEq : actualAdaptedClosedShell C lo hi a e = range f := by
    ext p
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨⟨x,hx⟩, Subtype.ext he⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,rfl⟩
  rw [hEq]
  exact isCompact_range hf

theorem actual_radial_ramp_smooth (a b : ℝ) : ContDiff ℝ ∞ (actualRadialRamp a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem actual_radial_ramp_zero {a b r : ℝ} (hab : a < b) (hr : r ≤ a) :
    actualRadialRamp a b r = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr hab.le))

theorem actual_radial_ramp_one {a b r : ℝ} (hab : a < b) (hr : b ≤ r) :
    actualRadialRamp a b r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)

theorem actual_radial_ramp_deriv_zero_of_lt {a b r : ℝ} (hab : a < b) (hr : r < a) :
    deriv (actualRadialRamp a b) r = 0 := by
  rw [show deriv (actualRadialRamp a b) r = deriv (fun _ : ℝ => (0 : ℝ)) r from
    Filter.EventuallyEq.deriv_eq (by filter_upwards [Iio_mem_nhds hr] with s hs using actual_radial_ramp_zero hab hs.le)]
  simp

theorem actual_radial_ramp_deriv_zero_of_gt {a b r : ℝ} (hab : a < b) (hr : b < r) :
    deriv (actualRadialRamp a b) r = 0 := by
  rw [show deriv (actualRadialRamp a b) r = deriv (fun _ : ℝ => (1 : ℝ)) r from
    Filter.EventuallyEq.deriv_eq (by filter_upwards [Ioi_mem_nhds hr] with s hs using actual_radial_ramp_one hab hs.le)]
  simp

private theorem actualBand_eq_zero_of_outside
    (C : ASDGeometry.AdaptedNormalChart G) {a b c e : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hce : c < e) (p : P)
    (h : actualAdaptedRadius C p ≤ a ∨ e ≤ actualAdaptedRadius C p) :
    actualAdaptedRadialBand C a b c e p = 0 := by
  rcases h with h | h
  · simp [actualAdaptedRadialBand, actual_radial_ramp_zero hab h,
      actual_radial_ramp_zero hce (h.trans (hab.le.trans hbc))]
  · simp [actualAdaptedRadialBand, actual_radial_ramp_one hce h,
      actual_radial_ramp_one hab (hbc.trans (hce.le.trans h))]

private theorem actualBand_support
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    {a b c e : ℝ} (_ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hce : c < e)
    (hC : originalCoordinateTube lo hi e ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : actualAdaptedTangentialSupport C lo hi ψ) :
    support (actualAdaptedRadialTest C a b c e ψ) ⊆ actualAdaptedClosedShell C lo hi a e := by
  intro p hp
  change ψ p * actualAdaptedRadialBand C a b c e p ≠ 0 at hp
  have ⟨hpT,hpTan⟩ := hψ p (left_ne_zero_of_mul hp)
  have hIn : a < actualAdaptedRadius C p :=
    lt_of_not_ge fun h => right_ne_zero_of_mul hp (actualBand_eq_zero_of_outside C hab hbc hce p (Or.inl h))
  have hOut : actualAdaptedRadius C p < e :=
    lt_of_not_ge fun h => right_ne_zero_of_mul hp (actualBand_eq_zero_of_outside C hab hbc hce p (Or.inr h))
  exact (actual_adapted_closed_shell_mem_iff C lo hi a e hC p).2
    ⟨hpT, (tube_membership lo hi e _).2 ⟨hpTan,hOut.le⟩, hIn.le⟩

theorem actual_adapted_radial_test_is_smooth_compact
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    {a b c e : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hce : c < e)
    (hC : originalCoordinateTube lo hi e ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : actualAdaptedTangentialSupport C lo hi ψ)
    (hψs : ContMDiff I4 IR ∞ ψ) :
    ContMDiff I4 IR ∞ (actualAdaptedRadialTest C a b c e ψ) ∧
    HasCompactSupport (actualAdaptedRadialTest C a b c e ψ) ∧
    tsupport (actualAdaptedRadialTest C a b c e ψ) ⊆ actualAdaptedClosedShell C lo hi a e := by
  let L := actualAdaptedClosedShell C lo hi a e
  let f := actualAdaptedRadialTest C a b c e ψ
  have hL : IsCompact L := actual_adapted_closed_shell_compact C lo hi a e ha hC
  have hSub : support f ⊆ L := actualBand_support C lo hi ha hab hbc hce hC ψ hψ
  have hTS : tsupport f ⊆ L := closure_minimal hSub hL.isClosed
  refine ⟨?_,hL.of_isClosed_subset isClosed_closure hTS,hTS⟩
  intro p
  by_cases hp : p ∈ actualAdaptedRegularChart C
  · have hpR := actual_adapted_radius_smooth_at C hp
    exact hψs.contMDiffAt.mul
      (((actual_radial_ramp_smooth a b).contMDiff.contMDiffAt.comp p hpR).sub
        ((actual_radial_ramp_smooth c e).contMDiff.contMDiffAt.comp p hpR))
  · have hpL : p ∈ Lᶜ := fun h => hp ((actual_adapted_closed_shell_mem_iff C lo hi a e hC p).1 h).1
    have he : f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hpL] with q hq
      exact notMem_support.mp (fun h => hq (hSub h))
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq he

end OriginalGeometry
section AnalyticWhole
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
variable (A B : ASDConfiguration.SmoothSU2Connection S.bundle)

/-- Coefficient of the derivative of the actual native adapted radius,
on the original metric volume and with the original normalized relative form. -/
def originalAdaptedRadialEdgeDensity (C : ASDGeometry.AdaptedNormalChart G)
    (ψ : P → ℝ) (a b : ℝ) (p : P) : ℝ :=
  (ψ p * deriv (actualRadialRamp a b) (actualAdaptedRadius C p)) *
    nativeRelativeDerivativeDensity S A B (actualAdaptedRadius C) p

def originalAdaptedLateralTestDensity (C : ASDGeometry.AdaptedNormalChart G)
    (ψ : P → ℝ) (a b c e : ℝ) (p : P) : ℝ :=
  actualAdaptedRadialBand C a b c e p * nativeRelativeDerivativeDensity S A B ψ p

private theorem actual_ramp_radius_differential_apply
    (C : ASDGeometry.AdaptedNormalChart G) (a b : ℝ)
    (p : P) (hp : p ∈ actualAdaptedRegularChart C) (v : TangentSpace I4 p) :
    mvfderiv I4 (actualRadialRamp a b ∘ actualAdaptedRadius C) p v =
      deriv (actualRadialRamp a b) (actualAdaptedRadius C p) *
        mvfderiv I4 (actualAdaptedRadius C) p v := by
  have hr := (actual_adapted_radius_smooth_at C hp).mdifferentiableAt (by simp)
  have hb := (actual_radial_ramp_smooth a b).differentiable (by simp) (actualAdaptedRadius C p)
  have hc := mvfderiv_comp_apply p hb.mdifferentiableAt hr v
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    hb.hasDerivAt.hasFDerivAt.fderiv] at hc
  change _ = deriv (actualRadialRamp a b) (actualAdaptedRadius C p) *
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (actualAdaptedRadius C p))
      (mfderiv I4 IR (actualAdaptedRadius C) p v)
  simpa [ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using hc

private theorem actual_radial_test_leibniz
    (C : ASDGeometry.AdaptedNormalChart G) (ψ : P → ℝ) (hψs : ContMDiff I4 IR ∞ ψ)
    (a b c e : ℝ) (p : P) (hp : p ∈ actualAdaptedRegularChart C) :
    nativeRelativeDerivativeDensity S A B (actualAdaptedRadialTest C a b c e ψ) p =
      originalAdaptedLateralTestDensity S A B C ψ a b c e p +
        originalAdaptedRadialEdgeDensity S A B C ψ a b p -
        originalAdaptedRadialEdgeDensity S A B C ψ c e p := by
  let r := actualAdaptedRadius C
  let F := actualRadialRamp a b ∘ r
  let H := actualRadialRamp c e ∘ r
  have hr := (actual_adapted_radius_smooth_at C hp).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I4 IR F p :=
    ((actual_radial_ramp_smooth a b).differentiable (by simp) (r p)).mdifferentiableAt.comp p hr
  have hh : MDifferentiableAt I4 IR H p :=
    ((actual_radial_ramp_smooth c e).differentiable (by simp) (r p)).mdifferentiableAt.comp p hr
  have hψ := hψs.mdifferentiableAt (by simp) (x := p)
  have hD (v : TangentSpace I4 p) :
      mvfderiv I4 (actualAdaptedRadialTest C a b c e ψ) p v =
        (F p - H p) * mvfderiv I4 ψ p v +
        (ψ p * deriv (actualRadialRamp a b) (r p)) * mvfderiv I4 r p v -
        (ψ p * deriv (actualRadialRamp c e) (r p)) * mvfderiv I4 r p v := by
    change mvfderiv I4 (ψ * (F-H)) p v = _
    rw [mvfderiv_mul hψ (hf.sub hh), mvfderiv_sub hf hh]
    simp only [add_apply, sub_apply,
      smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [show mvfderiv I4 F p v = deriv (actualRadialRamp a b) (r p) * mvfderiv I4 r p v
      from actual_ramp_radius_differential_apply S C a b p hp v,
      show mvfderiv I4 H p v = deriv (actualRadialRamp c e) (r p) * mvfderiv I4 r p v
      from actual_ramp_radius_differential_apply S C c e p hp v]
    ring
  unfold originalAdaptedLateralTestDensity originalAdaptedRadialEdgeDensity nativeRelativeDerivativeDensity
  simp only [native_differential_wedge_apply, hD, Fin.sum_univ_four, zsmul_eq_mul, smul_eq_mul]
  change _ = (F p - H p) * _ + _ - _
  ring

private theorem zero_native_jet_where_compact_test_absent (f : P → ℝ) {L : Set P}
    (hL : IsClosed L) (hLS : support f ⊆ L) (p : P) (hp : p ∉ L) :
    nativeRelativeDerivativeDensity S A B f p = 0 := by
  have he : f =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hL.isOpen_compl.mem_nhds hp] with q hq
    exact notMem_support.mp (fun h => hq (hLS h))
  have hd : mvfderiv I4 f p = 0 := by
    change mfderiv I4 IR f p = 0
    rw [he.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  rw [nativeRelativeDerivativeDensity, native_differential_wedge_apply, hd]
  simp

private theorem compact_weighted_integrable_under_true_original_test
    (hInt : ∀ f : P → ℝ, ContMDiff I4 IR ∞ f → HasCompactSupport f →
        Integrable (nativeRelativeDerivativeDensity S A B f) S.measure)
    {L U : Set P} (hL : IsCompact L) (hU : IsOpen U) (hLU : L ⊆ U)
    (f w : P → ℝ) (hf : ∀ p ∈ U, ContMDiffAt I4 IR ∞ f p) (hw : ContinuousOn w L) :
    IntegrableOn (fun p => w p * nativeRelativeDerivativeDensity S A B f p) L S.measure := by
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace N4 P
  letI : SigmaCompactSpace P := inferInstance
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨W,hW,hLW,hWU,hWK⟩ := exists_open_between_and_isCompact_closure hL hU hLU
  obtain ⟨V,hV,hLV,hVW,_⟩ := exists_open_between_and_isCompact_closure hL hW hLW
  obtain ⟨ξ,hξ,_,hSupp,hOne⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := I4) (n := (⊤ : ENat)) hW isClosed_closure hVW
  let g : P → ℝ := fun p => ξ p * f p
  have hGS : support g ⊆ closure W := by
    intro p hp
    change ξ p * f p ≠ 0 at hp
    apply subset_closure
    rw [← hSupp]
    exact left_ne_zero_of_mul hp
  have hGC : HasCompactSupport g := hWK.of_isClosed_subset isClosed_closure
    (closure_minimal hGS isClosed_closure)
  have hG : ContMDiff I4 IR ∞ g := by
    intro p
    by_cases hpU : p ∈ U
    · exact hξ.contMDiffAt.mul (hf p hpU)
    · have hpW : p ∈ (closure W)ᶜ := fun h => hpU (hWU h)
      have hEq : g =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpW] with q hq
        exact notMem_support.mp (fun h => hq (hGS h))
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hEq
  have hI : IntegrableOn (nativeRelativeDerivativeDensity S A B f) L S.measure := by
    apply (hInt g hG hGC).integrableOn.congr
    filter_upwards [ae_restrict_mem hL.measurableSet] with p hp
    have hEq : g =ᶠ[𝓝 p] f := by
      filter_upwards [hV.mem_nhds (hLV hp)] with q hq
      change ξ q * f q = f q
      rw [(hOne q).mp (subset_closure hq),one_mul]
    have hj : mvfderiv I4 g p = mvfderiv I4 f p := by
      change mfderiv I4 IR g p = mfderiv I4 IR f p
      rw [hEq.mfderiv_eq]
      ext v
      rfl
    simp only [nativeRelativeDerivativeDensity, nativeDifferentialWedgedWithRelative, hj]
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn hw
  apply hI.bdd_mul (hw.aestronglyMeasurable hL.measurableSet) (c := M)
  filter_upwards [ae_restrict_mem hL.measurableSet] with p hp
  exact hM p hp

end AnalyticWhole
def ExpectedWholeB2817OriginalNativeAdaptedRadialShell : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      ∀ (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (a b c e : ℝ),
      0 < a → a < b → b ≤ c → c < e →
      originalCoordinateTube lo hi e ⊆ C.chart.source →
      ∀ (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
      actualAdaptedTangentialSupport C lo hi ψ →
      let φ := actualAdaptedRadialTest C a b c e ψ
      let κ := nativeSignedCurvatureDifference S A B
      let J := originalAdaptedRadialEdgeDensity S A B C ψ
      let Side := originalAdaptedLateralTestDensity S A B C ψ a b c e
      let Inner := actualAdaptedClosedShell C lo hi a b
      let Outer := actualAdaptedClosedShell C lo hi c e
      let L := actualAdaptedClosedShell C lo hi a e
      (∀ p : P, b ≤ actualAdaptedRadius C p → actualAdaptedRadius C p ≤ c → φ p = ψ p) ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ L ∧
      (IsCompact Inner ∧ IsCompact Outer ∧ IsCompact L) ∧
      Integrable (fun p => φ p * κ p) S.measure ∧
      IntegrableOn (J a b) Inner S.measure ∧ IntegrableOn (J c e) Outer S.measure ∧
      IntegrableOn Side L S.measure ∧
      (∀ p, nativeRelativeDerivativeDensity S A B φ p =
        L.indicator Side p + Inner.indicator (J a b) p - Outer.indicator (J c e) p) ∧
      (∫ p, φ p * κ p ∂S.measure) + (∫ p in L, Side p ∂S.measure) =
        (∫ p in Outer, J c e p ∂S.measure) - (∫ p in Inner, J a b p ∂S.measure)
section MainRead
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

private theorem actual_adapted_closed_shell_mono (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) {a b c e : ℝ} (hac : a ≤ c) (hbe : b ≤ e) :
    actualAdaptedClosedShell C lo hi c b ⊆ actualAdaptedClosedShell C lo hi a e := by
  rintro p ⟨x,hx,h⟩
  exact ⟨x, ⟨coordinate_tubes_mono lo hi hbe hx.1,hac.trans hx.2⟩,h⟩

end MainRead

theorem the_same_original_native_curvature_pair_has_its_actual_adapted_radial_shell :
    ExpectedWholeB2817OriginalNativeAdaptedRadialShell.{u} := by
  intro K d ν omega S hS A B FA FB hFA hFB
  dsimp only
  intro C lo hi a b c e ha hab hbc hce hC ψ hψs hψ
  classical
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let U := actualAdaptedRegularChart C
  let φ := actualAdaptedRadialTest C a b c e ψ
  let κ := nativeSignedCurvatureDifference S A B
  let J := originalAdaptedRadialEdgeDensity S A B C ψ
  let Side := originalAdaptedLateralTestDensity S A B C ψ a b c e
  let Inner := actualAdaptedClosedShell C lo hi a b
  let Outer := actualAdaptedClosedShell C lo hi c e
  let L := actualAdaptedClosedShell C lo hi a e
  have hcb : originalCoordinateTube lo hi b ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi (hbc.trans hce.le)).trans hC
  have hIc : IsCompact Inner := actual_adapted_closed_shell_compact C lo hi a b ha hcb
  have hOc : IsCompact Outer := actual_adapted_closed_shell_compact C lo hi c e (ha.trans_le (hab.le.trans hbc)) hC
  have hLc : IsCompact L := actual_adapted_closed_shell_compact C lo hi a e ha hC
  have hIin : Inner ⊆ L := actual_adapted_closed_shell_mono C lo hi le_rfl (hbc.trans hce.le)
  have hOin : Outer ⊆ L := actual_adapted_closed_shell_mono C lo hi (hab.le.trans hbc) le_rfl
  have hLU : L ⊆ U := fun p hp => ((actual_adapted_closed_shell_mem_iff C lo hi a e hC p).1 hp).1
  have hU : IsOpen U := actual_adapted_regular_chart_open C
  have hR : ∀ p ∈ U, ContMDiffAt I4 IR ∞ (actualAdaptedRadius C) p :=
    fun _ h => actual_adapted_radius_smooth_at C h
  have hRc : ContinuousOn (actualAdaptedRadius C) U :=
    fun p hp => (hR p hp).continuousAt.continuousWithinAt
  have hφ := actual_adapted_radial_test_is_smooth_compact C lo hi ha hab hbc hce hC ψ hψ hψs
  have hStokes := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hS A B FA FB hFA hFB).1
  have hInt (f : P → ℝ) (hf : ContMDiff I4 IR ∞ f) (hc : HasCompactSupport f) :
      Integrable (nativeRelativeDerivativeDensity S A B f) S.measure := (hStokes f hf hc).2.1
  have h0 := hStokes φ hφ.1 hφ.2.1
  have hBulk : Integrable (fun p => φ p * κ p) S.measure := h0.1
  have hJ {a₀ b₀ : ℝ} {D : Set P} (hD : IsCompact D) (hDU : D ⊆ U) :
      IntegrableOn (J a₀ b₀) D S.measure := by
    apply compact_weighted_integrable_under_true_original_test S A B hInt hD hU hDU
      (actualAdaptedRadius C) (fun p => ψ p * deriv (actualRadialRamp a₀ b₀) (actualAdaptedRadius C p)) hR
    exact hψs.continuous.continuousOn.mul
      (((actual_radial_ramp_smooth a₀ b₀).continuous_deriv (by simp)).comp_continuousOn (hRc.mono hDU))
  have hI : IntegrableOn (J a b) Inner S.measure := hJ hIc (hIin.trans hLU)
  have hO : IntegrableOn (J c e) Outer S.measure := hJ hOc (hOin.trans hLU)
  have hSide : IntegrableOn Side L S.measure := by
    apply compact_weighted_integrable_under_true_original_test S A B hInt hLc hU hLU ψ
      (actualAdaptedRadialBand C a b c e) (fun _ _ => hψs.contMDiffAt)
    exact (((actual_radial_ramp_smooth a b).continuous.comp_continuousOn (hRc.mono hLU)).sub
      ((actual_radial_ramp_smooth c e).continuous.comp_continuousOn (hRc.mono hLU)))
  have hJoutside (p : P) (hp : p ∈ L) :
      (p ∉ Inner → J a b p = 0) ∧ (p ∉ Outer → J c e p = 0) := by
    obtain ⟨hpU, hpBox, hpa⟩ := (actual_adapted_closed_shell_mem_iff C lo hi a e hC p).1 hp
    obtain ⟨htan,hpe⟩ := (tube_membership lo hi e _).1 hpBox
    constructor
    · intro hn
      have hb : b < actualAdaptedRadius C p := lt_of_not_ge fun hh =>
        hn ((actual_adapted_closed_shell_mem_iff C lo hi a b hcb p).2
          ⟨hpU,(tube_membership lo hi b _).2 ⟨htan,hh⟩,hpa⟩)
      simp [J, originalAdaptedRadialEdgeDensity, actual_radial_ramp_deriv_zero_of_gt hab hb]
    · intro hn
      have hc : actualAdaptedRadius C p < c := lt_of_not_ge fun hh =>
        hn ((actual_adapted_closed_shell_mem_iff C lo hi c e hC p).2 ⟨hpU,hpBox,hh⟩)
      simp [J, originalAdaptedRadialEdgeDensity, actual_radial_ramp_deriv_zero_of_lt hce hc]
  have hJet (p : P) : nativeRelativeDerivativeDensity S A B φ p =
      L.indicator Side p + Inner.indicator (J a b) p - Outer.indicator (J c e) p := by
    by_cases hp : p ∈ L
    · have h₁ : Inner.indicator (J a b) p = J a b p := by
        by_cases hpI : p ∈ Inner
        · exact indicator_of_mem hpI _
        · rw [indicator_of_notMem hpI,(hJoutside p hp).1 hpI]
      have h₂ : Outer.indicator (J c e) p = J c e p := by
        by_cases hpO : p ∈ Outer
        · exact indicator_of_mem hpO _
        · rw [indicator_of_notMem hpO,(hJoutside p hp).2 hpO]
      rw [indicator_of_mem hp,h₁,h₂]
      exact actual_radial_test_leibniz S A B C ψ hψs a b c e p (hLU hp)
    · have hZ := zero_native_jet_where_compact_test_absent S A B φ hLc.isClosed
        (subset_closure.trans hφ.2.2) p hp
      rw [hZ, indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hIin h)),
        indicator_of_notMem (fun h => hp (hOin h)), zero_add, sub_zero]
  have hSi := (integrable_indicator_iff hLc.measurableSet).2 hSide
  have hIi := (integrable_indicator_iff hIc.measurableSet).2 hI
  have hOi := (integrable_indicator_iff hOc.measurableSet).2 hO
  have hMeasure :
      (∫ p, nativeRelativeDerivativeDensity S A B φ p ∂S.measure) =
      (∫ p in L, Side p ∂S.measure) + (∫ p in Inner, J a b p ∂S.measure) -
      (∫ p in Outer, J c e p ∂S.measure) := by
    simp_rw [hJet]
    have hAdd : Integrable (fun p => L.indicator Side p + Inner.indicator (J a b) p) S.measure := hSi.add hIi
    rw [integral_sub hAdd hOi, integral_add hSi hIi,
      integral_indicator hLc.measurableSet, integral_indicator hIc.measurableSet,
      integral_indicator hOc.measurableSet]
  have hPlateau (p : P) (hb : b ≤ actualAdaptedRadius C p) (hc : actualAdaptedRadius C p ≤ c) :
      φ p = ψ p := by
    simp [φ, actualAdaptedRadialTest, actualAdaptedRadialBand,
      actual_radial_ramp_one hab hb, actual_radial_ramp_zero hce hc]
  refine ⟨hPlateau,hφ.1,hφ.2.1,hφ.2.2,⟨hIc,hOc,hLc⟩,hBulk,hI,hO,hSide,hJet,?_⟩
  have hEq := h0.2.2
  change (∫ p, φ p * κ p ∂S.measure) = -∫ p, nativeRelativeDerivativeDensity S A B φ p ∂S.measure at hEq
  rw [hMeasure] at hEq
  linarith
section PositiveAngularCurrent
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
open private normal_proj_eq from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
  (original_complement_inclusion_derivative_is_identity original_complement_inclusion_inverse_is_identity)

private theorem positive_polar_ne_normal_zero (z : N4) (hz : 0 < z 2) :
    ¬ (polarEmbedding z 2 = 0 ∧ polarEmbedding z 3 = 0) := by
  rintro ⟨h2,h3⟩
  have he : ASDGeometry.normalProjection (polarEmbedding z) = 0 := by
    rw [normal_proj_eq,h2,h3,zero_smul,zero_smul,add_zero]
  have hr := polar_normal_radius z hz.le
  rw [he,norm_zero] at hr
  exact hz.ne' hr.symm

/-- The original positive polar chart gives this actual native point and
these four actual vectors through the original chart and open inclusion.
The angular derivative retains the physical radius. -/
def originalAdaptedPolarPoint (C : ASDGeometry.AdaptedNormalChart G) (z : N4)
    (hC : polarEmbedding z ∈ C.chart.source) (hz : 0 < z 2) : P :=
  ASDGeometry.normalChartPoint G C (polarEmbedding z) hC (positive_polar_ne_normal_zero z hz)

def originalAdaptedPolarTangent (C : ASDGeometry.AdaptedNormalChart G) (z : N4)
    (hC : polarEmbedding z ∈ C.chart.source) (hz : 0 < z 2)
    (v : N4) : TangentSpace I4 (originalAdaptedPolarPoint S C z hC hz) :=
  ASDGeometry.normalChartVector G C (polarEmbedding z) hC
    (positive_polar_ne_normal_zero z hz) (fderiv ℝ polarEmbedding z v)

local notation "unitBasis" => (EuclideanSpace.basisFun (Fin 4) ℝ)

def originalAdaptedPolarRadialFaceRead
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart G) (z : N4)
    (hC : polarEmbedding z ∈ C.chart.source) (hz : 0 < z 2) : ℝ :=
  originalGlobalNativeRelativeThreeForm S.bundle A B (originalAdaptedPolarPoint S C z hC hz)
    (fun i : Fin 3 => originalAdaptedPolarTangent S C z hC hz
      (unitBasis ((2 : Fin 4).succAbove i)))

/-- The exact normalized radial derivative wedge is read in slot 2 of
the genuine positive polar chart. A negative ambient chart orientation,
if present, is carried by the signed volume separately. -/
def ExpectedB2817OriginalPositivePolarRead : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} d ν omega)
      (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (C : ASDGeometry.AdaptedNormalChart S.completion) (z : N4)
      (hC : polarEmbedding z ∈ C.chart.source) (hz : 0 < z 2),
      let p := originalAdaptedPolarPoint S C z hC hz
      let D := originalAdaptedPolarTangent S C z hC hz
      actualAdaptedRadius C p = z 2 ∧
      (∀ v : N4, mvfderiv I4 (actualAdaptedRadius C) p (D v) = v 2) ∧
      nativeDifferentialWedgedWithRelative S A B (actualAdaptedRadius C) p (fun i => D (unitBasis i)) =
        originalAdaptedPolarRadialFaceRead S A B C z hC hz

private theorem original_positive_polar_radius_in_original_tangent
    (C : ASDGeometry.AdaptedNormalChart G) (z : N4)
    (hC : polarEmbedding z ∈ C.chart.source) (hz : 0 < z 2) (v : N4) :
    mvfderiv I4 (actualAdaptedRadius C) (originalAdaptedPolarPoint S C z hC hz)
      (originalAdaptedPolarTangent S C z hC hz v) = v 2 := by
  letI := (S.completion).ambientCharts
  letI := (S.completion).ambientManifold
  let p := originalAdaptedPolarPoint S C z hC hz
  let R : Completion.Ambient d → ℝ := fun x => ‖ASDGeometry.normalProjection (C.chart.symm x)‖
  let F : N4 → Completion.Ambient d := C.chart ∘ polarEmbedding
  let inc : P → Completion.Ambient d := Subtype.val
  let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v
  have hp : p.val ∈ C.chart.target := C.chart.map_source hC
  have hN : ASDGeometry.normalProjection (C.chart.symm p.val) ≠ 0 := by
    change ASDGeometry.normalProjection (C.chart.symm (C.chart (polarEmbedding z))) ≠ 0
    rw [C.chart.left_inv hC,← norm_pos_iff,polar_normal_radius z hz.le]
    exact hz
  have hR : MDifferentiableAt (𝓡 4) IR R p.val := by
    have hInv := C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds hp)
    have hMid := ASDGeometry.normalProjection.contDiff.contMDiff.contMDiffAt.comp p.val hInv
    exact ((contDiffAt_norm ℝ hN).contMDiffAt.comp p.val hMid).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hC' := (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds hC)).mdifferentiableAt (by simp)
  have hπ := (polar_map_contDiff.contMDiff.contMDiffAt (x := z)).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt I4 (𝓡 4) F z := hC'.comp z hπ
  have hInc : MDifferentiableAt (𝓡 4) (𝓡 4) inc p :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := (S.completion).complementOpen)).mdifferentiableAt (by simp)
  have hIncD : mfderiv (𝓡 4) (𝓡 4) inc p = ContinuousLinearMap.id ℝ N4 :=
    original_complement_inclusion_derivative_is_identity S.completion p
  have hInverse (w : TangentSpace (𝓡 4) p.val) : ASDGeometry.inclusionDerivativeInverse G p w = w :=
    original_complement_inclusion_inverse_is_identity S.completion p w
  have hDπ : (mfderiv I4 I4 polarEmbedding z : N4 →L[ℝ] N4) = fderiv ℝ polarEmbedding z :=
    mfderiv_eq_fderiv
  let DC : N4 →L[ℝ] N4 := mfderiv I4 (𝓡 4) C.chart (polarEmbedding z)
  have hDcomp : (mfderiv I4 (𝓡 4) F z : N4 →L[ℝ] N4) =
      DC.comp (fderiv ℝ polarEmbedding z) := by
    change (mfderiv I4 (𝓡 4) (C.chart ∘ polarEmbedding) z : N4 →L[ℝ] N4) = _
    rw [mfderiv_comp z hC' hπ, hDπ]
  have hd : originalAdaptedPolarTangent S C z hC hz v = mfderiv I4 (𝓡 4) F z v₀ := by
    unfold originalAdaptedPolarTangent ASDGeometry.normalChartVector
    rw [show ASDGeometry.normalChartPoint G C (polarEmbedding z) hC
      (positive_polar_ne_normal_zero z hz) = p from rfl,hInverse]
    change DC (fderiv ℝ polarEmbedding z v) = (mfderiv I4 (𝓡 4) F z : N4 →L[ℝ] N4) v
    exact (congrArg (fun L : N4 →L[ℝ] N4 => L v) hDcomp).symm
  have hr (w : TangentSpace I4 p) :
      mvfderiv I4 (actualAdaptedRadius C) p w =
        mvfderiv (𝓡 4) R p.val w := by
    change mvfderiv I4 (R ∘ inc) p w = _
    rw [mvfderiv_comp p hR hInc, ContinuousLinearMap.comp_apply, hIncD]
    rfl
  have hEq : R ∘ F =ᶠ[𝓝 z] fun x : N4 => x 2 := by
    have hZ : {x : N4 | 0 < x 2} ∈ 𝓝 z :=
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2)).mem_nhds hz
    have hP := polar_map_contDiff.continuous.continuousAt.preimage_mem_nhds
      (C.chart.open_source.mem_nhds hC)
    filter_upwards [hZ,hP] with x hx hxs
    change ‖ASDGeometry.normalProjection (C.chart.symm (C.chart (polarEmbedding x)))‖ = x 2
    rw [C.chart.left_inv hxs,polar_normal_radius x hx.le]
  let coord : N4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 2
  have hApp := mvfderiv_comp_apply z hR hF v₀
  rw [mvfderiv_eq_fderiv, hEq.fderiv_eq, show (fun x : N4 => x 2) = coord from rfl,
    coord.fderiv, ContinuousLinearMap.comp_apply] at hApp
  rw [hd,hr]
  exact hApp.symm

theorem the_same_native_radial_jet_reads_the_actual_positive_angular_face :
    ExpectedB2817OriginalPositivePolarRead.{u} := by
  intro K d ν omega S A B C z hC hz
  dsimp only
  have hr := original_positive_polar_radius_in_original_tangent S C z hC hz
  refine ⟨?_,hr,?_⟩
  · change ‖ASDGeometry.normalProjection (C.chart.symm (C.chart (polarEmbedding z)))‖ = z 2
    rw [C.chart.left_inv hC, polar_normal_radius z hz.le]
  · rw [native_differential_wedge_apply S A B (actualAdaptedRadius C)]
    simp only [hr, Fin.sum_univ_four, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    norm_num [originalAdaptedPolarRadialFaceRead]
    congr 1

end PositiveAngularCurrent

end KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
