import KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume

noncomputable section
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff ENNReal MeasureTheory Manifold BigOperators Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
  (Z2 Z3 Z4 tangentPart bulkCoord₄ angularRectangle)
open KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open KnotHolonomy.ProofExecution20261113.OriginalAdaptedAnnuliKeepTheirActualAmbientOrientationSign
open KnotHolonomy.ProofExecution20261113.OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
universe u
local notation "N4" => Model 4
local notation "I4" => 𝓘(ℝ, N4)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "basis4" => (EuclideanSpace.basisFun (Fin 4) ℝ)
open private coordinate_tubes_mono tube_membership dyadic_positive dyadic_below dyadic_to_zero from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open private compact_weighted_integrable_under_true_original_test from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsActualAdaptedRadialShell
open private polar_map_contDiff from
  KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
open private actual_native_adapted_ext_differential actual_adapted_ext_rechart_inverse
  positive_native_polar_pack_mem_actual_closed_box actual_positive_closed_polar_box_maps_shell
  actual_adapted_coordinate_closed_shell_is_positive from
  KnotHolonomy.ProofExecution20261113.OriginalNativeAdaptedRadialShellHasItsActualPolarMeasureTransport
open private originalInverseChart from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

section SameNativeSharpShell
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
local notation "P" => ASDGeometry.Complement G

/-- The open radial interval on the original fixed tangential window, not a new physical measure. -/
def actualOpenRadialAnnulusOnSameTangentialWindow (C : ASDGeometry.AdaptedNormalChart G)
    (lo hi : Z2) (s t : ℝ) : Set P :=
  actualAdaptedClosedShell C lo hi s t \
    (actualAdaptedClosedShell C lo hi s s ∪ actualAdaptedClosedShell C lo hi t t)

/-- Exact lower and upper native radii of the closed supported annulus. -/
theorem actual_closed_shell_reads_its_same_tangential_row_and_radius
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (s t : ℝ)
    (hC : originalCoordinateTube lo hi t ⊆ C.chart.source) (p : P) :
    p ∈ actualAdaptedClosedShell C lo hi s t ↔
      p ∈ actualAdaptedRegularChart C ∧
        tangentPart (bulkCoord₄ (C.chart.symm p.val)) ∈ Icc lo hi ∧
        actualAdaptedRadius C p ∈ Icc s t := by
  rw [actual_adapted_closed_shell_mem_iff C lo hi s t hC p, tube_membership]
  change (_ ∧ (_ ∧ actualAdaptedRadius C p ≤ t) ∧ s ≤ actualAdaptedRadius C p) ↔ _
  simp only [mem_Icc]
  -- Arrange the same two actual radius inequalities in interval order.
  tauto

theorem actual_native_radius_level_is_its_zero_width_shell
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (s t r : ℝ)
    (hC : originalCoordinateTube lo hi t ⊆ C.chart.source) (hr : r ∈ Icc s t) :
    actualAdaptedClosedShell C lo hi s t ∩ {p | actualAdaptedRadius C p = r} =
      actualAdaptedClosedShell C lo hi r r := by
  have hCr : originalCoordinateTube lo hi r ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hr.2).trans hC
  ext p
  rw [mem_inter_iff,actual_closed_shell_reads_its_same_tangential_row_and_radius C lo hi s t hC,
    actual_closed_shell_reads_its_same_tangential_row_and_radius C lo hi r r hCr]
  constructor
  · rintro ⟨⟨hp,hpT,_⟩,hR⟩
    have hR' : actualAdaptedRadius C p = r := hR
    refine ⟨hp,hpT,?_⟩
    rw [hR']
    exact ⟨le_rfl,le_rfl⟩
  · rintro ⟨hp,hpT,hR⟩
    have hR' : actualAdaptedRadius C p = r := le_antisymm hR.2 hR.1
    refine ⟨⟨hp,hpT,?_⟩,hR'⟩
    rw [hR']
    exact hr

theorem actual_sharp_open_annulus_keeps_exact_same_tangential_coordinates
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (s t : ℝ) (hst : s < t)
    (hC : originalCoordinateTube lo hi t ⊆ C.chart.source) (p : P) :
    p ∈ actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s t ↔
      p ∈ actualAdaptedClosedShell C lo hi s t ∧ s < actualAdaptedRadius C p ∧ actualAdaptedRadius C p < t := by
  have hS := actual_native_radius_level_is_its_zero_width_shell C lo hi s t s hC ⟨le_rfl,hst.le⟩
  have hT := actual_native_radius_level_is_its_zero_width_shell C lo hi s t t hC ⟨hst.le,le_rfl⟩
  unfold actualOpenRadialAnnulusOnSameTangentialWindow
  rw [← hS,← hT,Set.mem_sdiff,mem_union,mem_inter_iff,mem_inter_iff]
  change (p ∈ actualAdaptedClosedShell C lo hi s t ∧ ¬
    ((p ∈ actualAdaptedClosedShell C lo hi s t ∧ actualAdaptedRadius C p = s) ∨
     (p ∈ actualAdaptedClosedShell C lo hi s t ∧ actualAdaptedRadius C p = t))) ↔ _
  constructor
  · rintro ⟨hp,hn⟩
    have hb := ((actual_closed_shell_reads_its_same_tangential_row_and_radius C lo hi s t hC p).mp hp).2.2
    exact ⟨hp,lt_of_le_of_ne hb.1 (fun he => hn (Or.inl ⟨hp,he.symm⟩)),
      lt_of_le_of_ne hb.2 (fun he => hn (Or.inr ⟨hp,he⟩))⟩
  · rintro ⟨hp,hs,ht⟩
    exact ⟨hp,fun hn => hn.elim (fun h => (ne_of_gt hs) h.2) (fun h => (ne_of_lt ht) h.2)⟩

end SameNativeSharpShell

section PhysicalMeasure
variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

private theorem original_native_compact_shell_has_finite_same_volume
    (hS : S.GeometryConditions) (H : Set P) (hH : IsCompact H) :
    S.measure H < ⊤ := by
  let ι : P → Completion.Ambient d := Subtype.val
  have hm : IsCompact (ι '' H) := hH.image continuous_subtype_val
  have hM : S.measure (ι ⁻¹' (ι '' H)) < ⊤ :=
    (the_original_asd_completed_compacts_have_their_actual_finite_volume S hS).2 (ι '' H) hm
  have he : ι ⁻¹' (ι '' H) = H := by
    ext p
    constructor
    · rintro ⟨q,hq,hqp⟩
      exact Subtype.val_injective hqp ▸ hq
    · intro hp
      exact ⟨p,hp,rfl⟩
  simpa only [he] using hM

/-- On the same original S.measure a genuine positive radius slice has zero volume, by the
actual metric-aware coarea of B2821 at a zero-width interval. -/
theorem the_same_native_positive_radius_has_zero_physical_slice_measure
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P)
    (lo hi : Z2) (r : ℝ) (hr : 0 < r)
    (hC : originalCoordinateTube lo hi r ⊆ C.chart.source) :
    S.measure (actualAdaptedClosedShell C lo hi r r) = 0 := by
  let E := actualAdaptedClosedShell C lo hi r r
  have hK := actual_adapted_closed_shell_compact C lo hi r r hr hC
  have hF := original_native_compact_shell_has_finite_same_volume S hS E hK
  letI : IsFiniteMeasure (S.measure.restrict E) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hF⟩
  have h1 : IntegrableOn (fun _ : P => (1 : ℝ)) E S.measure := integrable_const 1
  obtain ⟨_,_,_,_,_,_,_,_,hEq⟩ :=
    the_same_original_closed_positive_shell_has_actual_radial_angular_measure
      S hS C p₀ lo hi r r hr hC (fun _ : P => (1 : ℝ)) h1
  have hEq' : (∫ p in E, (1 : ℝ) ∂S.measure) =
      ∫ r' in Icc r r, ∫ z in angularRectangle lo hi,
        originalPositivePolarValue S C p₀ (fun _ : P => (1 : ℝ)) (nativePolarRadiusFirstPack r' z) := hEq
  have hZ : (S.measure E).toReal = 0 := by
    simpa [Icc_self, Measure.real] using hEq'
  exact ((ENNReal.ofReal_toReal hF.ne).symm.trans (by rw [hZ, ENNReal.ofReal_zero]) :
    S.measure E = 0)

theorem original_native_closed_sharp_annulus_drops_only_its_actual_null_radius_levels
    (hS : S.GeometryConditions) (C : ASDGeometry.AdaptedNormalChart G) (p₀ : P)
    (lo hi : Z2) (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (hC : originalCoordinateTube lo hi t ⊆ C.chart.source) :
    let H := actualAdaptedClosedShell C lo hi s t
    let V := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s t
    IsCompact H ∧ S.measure H < ⊤ ∧ MeasurableSet H ∧ MeasurableSet V ∧
    (∀ r ∈ Icc s t, S.measure (H ∩ {p | actualAdaptedRadius C p = r}) = 0) ∧
    H =ᵐ[S.measure] V := by
  dsimp only
  let E := actualAdaptedClosedShell C lo hi s t
  let L := actualAdaptedClosedShell C lo hi s s
  let R := actualAdaptedClosedShell C lo hi t t
  have hCs : originalCoordinateTube lo hi s ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hst.le).trans hC
  have hE : IsCompact E := actual_adapted_closed_shell_compact C lo hi s t hs hC
  have hL : IsCompact L := actual_adapted_closed_shell_compact C lo hi s s hs hCs
  have hR : IsCompact R := actual_adapted_closed_shell_compact C lo hi t t (hs.trans hst) hC
  have hSlice (r : ℝ) (hr : r ∈ Icc s t) :
      S.measure (E ∩ {p | actualAdaptedRadius C p = r}) = 0 := by
    have hrC : originalCoordinateTube lo hi r ⊆ C.chart.source :=
      (coordinate_tubes_mono lo hi hr.2).trans hC
    rw [show E ∩ {p | actualAdaptedRadius C p = r} = actualAdaptedClosedShell C lo hi r r from
      actual_native_radius_level_is_its_zero_width_shell C lo hi s t r hC hr]
    exact the_same_native_positive_radius_has_zero_physical_slice_measure S hS C p₀ lo hi r
      (hs.trans_le hr.1) hrC
  have hL0 : S.measure L = 0 :=
    the_same_native_positive_radius_has_zero_physical_slice_measure S hS C p₀ lo hi s hs hCs
  have hR0 : S.measure R = 0 :=
    the_same_native_positive_radius_has_zero_physical_slice_measure S hS C p₀ lo hi t (hs.trans hst) hC
  have hn : S.measure (L ∪ R) = 0 := le_antisymm
    ((measure_union_le L R).trans (by simp [hL0,hR0])) bot_le
  refine ⟨hE,original_native_compact_shell_has_finite_same_volume S hS E hE,hE.measurableSet,
    hE.measurableSet.diff (hL.measurableSet.union hR.measurableSet),hSlice,?_⟩
  have hLoc : ∀ᵐ p ∂S.measure, p ∉ (L ∪ R) := by
    apply ae_iff.2
    have hDiff : {p : P | ¬ (p ∉ (L ∪ R))} = L ∪ R := by
      ext p
      change (¬ ¬ p ∈ L ∪ R) ↔ p ∈ L ∪ R
      exact not_not
    rw [hDiff]
    exact hn
  filter_upwards [hLoc] with p hp
  change (p ∈ E) = (p ∈ E \ (L ∪ R))
  simp [hp]

end PhysicalMeasure

section OriginalRealRampLimit

private theorem original_smooth_transition_derivative_continuous :
    Continuous (deriv Real.smoothTransition) := by
  have hF : Continuous (fderiv ℝ Real.smoothTransition) := continuousOn_univ.mp
    (((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp
      Real.smoothTransition.contDiff.contDiffOn).2.continuousOn)
  change Continuous (fun x : ℝ => fderiv ℝ Real.smoothTransition x 1)
  exact hF.clm_apply continuous_const

/-- Actual given radial ramp after the true one-dimensional affine Lebesgue change.
The 1/(b-a) derivative and (b-a) Lebesgue factor are both computed, not postulated. -/
private theorem original_radial_ramp_has_its_exact_affine_integral
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ) :
    (∫ r in Icc a b, deriv (actualRadialRamp a b) r * F r) =
      ∫ u in Icc (0 : ℝ) 1, deriv Real.smoothTransition u * F (a + (b-a)*u) := by
  let D := b - a
  let w : ℝ → ℝ := fun u => a + D * u
  let g : ℝ → ℝ := fun r => deriv (actualRadialRamp a b) r * F r
  let I : Set ℝ := Icc 0 1
  have hd : 0 < D := sub_pos.mpr hab
  have hIm : w '' I = Icc a b := by
    ext r
    constructor
    · rintro ⟨u,hu,rfl⟩
      have h₀ : 0 ≤ D*u := mul_nonneg hd.le hu.1
      have h₁ : D*u ≤ D*1 := mul_le_mul_of_nonneg_left hu.2 hd.le
      change a ≤ a + D*u ∧ a + D*u ≤ b
      constructor
      · linarith
      · dsimp [D] at *
        linarith
    · intro hr
      refine ⟨(r-a)/D,⟨div_nonneg (sub_nonneg.mpr hr.1) hd.le,?_⟩,?_⟩
      · calc
          (r-a)/D ≤ D/D := div_le_div_of_nonneg_right (by
            change r-a ≤ b-a
            linarith [hr.2]) hd.le
          _ = 1 := div_self hd.ne'
      · change a + D*((r-a)/D) = r
        field_simp [hd.ne']
        ring
  have hInj : InjOn w I := by
    intro u _ v _ huv
    change a + D*u = a + D*v at huv
    exact mul_left_cancel₀ hd.ne' (add_left_cancel huv)
  have hw (u : ℝ) : HasFDerivAt w (D • ContinuousLinearMap.id ℝ ℝ) u :=
    ((hasFDerivAt_id u).const_smul D).const_add a
  have hFW (u : ℝ) (_hu : u ∈ I) : HasFDerivWithinAt w (fderiv ℝ w u) I u := by
    rw [(hw u).fderiv]
    exact (hw u).hasFDerivWithinAt
  have hCov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure ℝ)
    (show MeasurableSet I from measurableSet_Icc) hFW hInj g
  change (∫ r in Icc a b, g r) = _
  rw [← hIm,hCov]
  apply setIntegral_congr_fun (show MeasurableSet I from measurableSet_Icc)
  intro u _
  have hDet : (fderiv ℝ w u).det = D := by
    rw [(hw u).fderiv]
    simp [ContinuousLinearMap.det]
  have hInv : (w u - a) / D = u := by
    change (a + D*u - a)/D = u
    field_simp [hd.ne']
    ring
  have hx (r : ℝ) : HasDerivAt (fun r : ℝ => (r-a)/D) (1/D) r :=
    ((hasDerivAt_id r).sub_const a).div_const D
  have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hBeta :=
    (hSmooth.differentiable (by simp) ((w u-a)/D)).hasDerivAt
  have hR := hBeta.comp (w u) (hx (w u))
  change HasDerivAt (actualRadialRamp a b) (deriv Real.smoothTransition ((w u-a)/D) * (1/D))
    (w u) at hR
  change |(fderiv ℝ w u).det| * (deriv (actualRadialRamp a b) (w u) * F (w u)) =
    deriv Real.smoothTransition u * F (w u)
  rw [hDet,abs_of_pos hd,hR.deriv,hInv]
  field_simp [hd.ne']

private theorem actual_smooth_transition_derivative_has_unit_interval_mass :
    (∫ u in Icc (0 : ℝ) 1, deriv Real.smoothTransition u) = 1 := by
  have hI : IntervalIntegrable (deriv Real.smoothTransition) volume 0 1 :=
    original_smooth_transition_derivative_continuous.intervalIntegrable 0 1
  have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hDer (x : ℝ) : DifferentiableAt ℝ Real.smoothTransition x :=
    hSmooth.differentiable (by norm_num) x
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hDer x) hI]
  rw [Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero]

/-- Shrinking the support of the *original* smooth ramp derivative reads the actual flux at
the one true endpoint. No positivity of that derivative or model normalization hypothesis. -/
theorem same_original_radial_ramp_shrinking_reads_the_continuous_endpoint
    (F : ℝ → ℝ) (s t z : ℝ) (hz : z ∈ Icc s t)
    (hF : ContinuousOn F (Icc s t)) (a b : ℕ → ℝ)
    (hab : ∀ n, a n < b n)
    (ha : ∀ n, a n ∈ Icc s t) (hb : ∀ n, b n ∈ Icc s t)
    (haLim : Tendsto a atTop (𝓝 z)) (hbLim : Tendsto b atTop (𝓝 z)) :
    Tendsto (fun n => ∫ r in Icc (a n) (b n), deriv (actualRadialRamp (a n) (b n)) r * F r)
      atTop (𝓝 (F z)) := by
  let R := Icc s t
  let I : Set ℝ := Icc 0 1
  let μ := (volume : Measure ℝ).restrict I
  let D := deriv Real.smoothTransition
  let w : ℕ → ℝ → ℝ := fun n u => a n + (b n-a n)*u
  let h := fun n u => D u * F (w n u)
  have hD : Continuous D := original_smooth_transition_derivative_continuous
  have hW (n : ℕ) : MapsTo (w n) I R := by
    intro u hu
    have h₀ : 0 ≤ (b n-a n)*u := mul_nonneg (sub_nonneg.mpr (hab n).le) hu.1
    have h₁ : (b n-a n)*u ≤ (b n-a n)*1 :=
      mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr (hab n).le)
    change s ≤ a n + (b n-a n)*u ∧ a n + (b n-a n)*u ≤ t
    exact ⟨by linarith [(ha n).1],by linarith [(hb n).2]⟩
  have hw (n : ℕ) : Continuous (w n) := continuous_const.add (continuous_const.mul continuous_id)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact R).exists_bound_of_continuousOn hF
  have hMem : ∀ᵐ u ∂μ, u ∈ I := ae_restrict_mem measurableSet_Icc
  have hDom : Integrable (fun u => ‖D u‖ * M) μ :=
    (hD.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hFMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (h n) μ :=
    Eventually.of_forall (fun n =>
      (hD.continuousOn.mul (hF.comp (hw n).continuousOn (hW n))).aestronglyMeasurable
        measurableSet_Icc)
  have hBound : ∀ᶠ n in atTop, ∀ᵐ u ∂μ, ‖h n u‖ ≤ ‖D u‖ * M := by
    apply Eventually.of_forall
    intro n
    filter_upwards [hMem] with u hu
    rw [show h n u = D u * F (w n u) from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_left (hM (w n u) (hW n hu)) (norm_nonneg _)
  have hPt : ∀ᵐ u ∂μ, Tendsto (fun n => h n u) atTop (𝓝 (D u * F z)) := by
    filter_upwards [hMem] with u hu
    have hW0 : Tendsto (fun n => w n u) atTop (𝓝 z) := by
      simpa only [w,sub_self,zero_mul,add_zero] using haLim.add ((hbLim.sub haLim).mul tendsto_const_nhds)
    have hWI : Tendsto (fun n => w n u) atTop (𝓝[R] z) :=
      tendsto_inf.2 ⟨hW0,tendsto_principal.2 (Eventually.of_forall (fun n => hW n hu))⟩
    exact tendsto_const_nhds.mul ((hF z hz).tendsto.comp hWI)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := h) (f := fun u => D u * F z) (fun u => ‖D u‖ * M) hFMeas hBound hDom hPt
  have hzInt : (∫ u, D u * F z ∂μ) = F z := by
    rw [integral_mul_const]
    change (∫ u in Icc (0 : ℝ) 1, deriv Real.smoothTransition u) * F z = F z
    rw [actual_smooth_transition_derivative_has_unit_interval_mass,one_mul]
  rw [hzInt] at hlim
  refine hlim.congr' (Eventually.of_forall (fun n => ?_))
  exact (original_radial_ramp_has_its_exact_affine_integral (a n) (b n) (hab n) F).symm

end OriginalRealRampLimit

/-- Actual angular flux on a true positive level, including the given dθ tangent length. -/
def originalSharpNativeAngularFlux {K : Representative} {d : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (p₀ : ASDGeometry.Complement S.completion) (lo hi : Z2)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (r : ℝ) : ℝ :=
  ∫ z in angularRectangle lo hi,
    originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z)

section CompactFixedAngularParameter

/-- Only the ordinary integral operator on the original fixed compact angular rectangle.
The production caller supplies its true original integrand from the overlap proof. -/
private theorem continuous_integral_over_same_compact_angular_rectangle
    (lo hi : Z2) (s t : ℝ) (Φ : ℝ × Z3 → ℝ)
    (hΦ : ContinuousOn Φ (Icc s t ×ˢ angularRectangle lo hi)) :
    ContinuousOn (fun r => ∫ z in angularRectangle lo hi, Φ (r,z)) (Icc s t) ∧
      (∀ r ∈ Icc s t, IntegrableOn (fun z => Φ (r,z)) (angularRectangle lo hi)) := by
  let R := Icc s t
  let I := angularRectangle lo hi
  let μ := (volume : Measure Z3).restrict I
  let f : ℝ → Z3 → ℝ := fun r z => Φ (r,z)
  have hI : IsCompact I := isCompact_Icc
  have hm : MeasurableSet I := hI.measurableSet
  have hR : IsCompact R := isCompact_Icc
  have hZ (r : ℝ) : Continuous (fun z : Z3 => ((r,z) : ℝ × Z3)) :=
    continuous_const.prodMk continuous_id
  have hT (z : Z3) : Continuous (fun r : ℝ => ((r,z) : ℝ × Z3)) :=
    continuous_id.prodMk continuous_const
  have hzC (r : ℝ) (hr : r ∈ R) : ContinuousOn (f r) I := by
    have hMap : MapsTo (fun z : Z3 => ((r,z) : ℝ × Z3)) I (R ×ˢ I) :=
      fun z hz => ⟨hr,hz⟩
    exact hΦ.comp (hZ r).continuousOn hMap
  have hrC (z : Z3) (hz : z ∈ I) : ContinuousOn (fun r => f r z) R := by
    have hMap : MapsTo (fun r : ℝ => ((r,z) : ℝ × Z3)) R (R ×ˢ I) :=
      fun r hr => ⟨hr,hz⟩
    exact hΦ.comp (hT z).continuousOn hMap
  have hFI : ∀ r ∈ R, Integrable (f r) μ :=
    fun r hr => (hzC r hr).integrableOn_compact hI
  refine ⟨?_,hFI⟩
  intro r hr
  obtain ⟨M,hM⟩ := (hR.prod hI).exists_bound_of_continuousOn hΦ
  letI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure Z3).restrict I univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hI.measure_lt_top⟩
  have hMem : ∀ᵐ z ∂μ, z ∈ I := ae_restrict_mem hm
  have hNear : ∀ᶠ r' in 𝓝[R] r, r' ∈ R := self_mem_nhdsWithin
  have heM : ∀ᶠ r' in 𝓝[R] r, AEStronglyMeasurable (f r') μ :=
    hNear.mono (fun r' hr' => (hFI r' hr').aestronglyMeasurable)
  have hB : ∀ᶠ r' in 𝓝[R] r, ∀ᵐ z ∂μ, ‖f r' z‖ ≤ M :=
    hNear.mono (fun r' hr' => hMem.mono (fun z hz => hM (r',z) ⟨hr',hz⟩))
  have hD : Integrable (fun _ => M) μ := integrable_const _
  have hP : ∀ᵐ z ∂μ, Tendsto (fun r' => f r' z) (𝓝[R] r) (𝓝 (f r z)) :=
    hMem.mono (fun z hz => hrC z hz r hr)
  change Tendsto (fun r' => ∫ z, f r' z ∂μ) (𝓝[R] r) (𝓝 (∫ z, f r z ∂μ))
  exact tendsto_integral_filter_of_dominated_convergence
    (F := f) (f := f r) (fun _ => M) heM hB hD hP

end CompactFixedAngularParameter

section SameActualAngularRead
open KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open private originalNativeFrameOpen_open from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G

private theorem continuous_at_actual_composition
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z) (x : X) (hf : ContinuousAt f x) (hg : ContinuousAt g (f x)) :
    ContinuousAt (fun w => g (f w)) x :=
  hg.comp hf

/-- The choice of default point off the open adapted chart never affects its actual angular read. -/
theorem original_native_positive_angular_current_ignores_off_domain_fallback
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ q₀ : P) (ψ : P → ℝ) (z : N4)
    (hz : polarEmbedding z ∈ nativePositiveAdaptedDomain C) :
    originalPositiveNativeAngularCurrent S A B C p₀ ψ z =
      originalPositiveNativeAngularCurrent S A B C q₀ ψ z := by
  letI := (S.completion).ambientCharts
  letI := (S.completion).ambientManifold
  let y := polarEmbedding z
  let p := nativeAdaptedPhysicalPoint C p₀ y
  let q := nativeAdaptedPhysicalPoint C q₀ y
  let Lp : N4 →L[ℝ] N4 := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C p₀) y
  let Lq : N4 →L[ℝ] N4 := mfderiv I4 I4 (nativeAdaptedPhysicalPoint C q₀) y
  let α := originalGlobalNativeRelativeThreeForm S.bundle A B
  let V (i : Fin 3) := fderiv ℝ polarEmbedding z (basis4 ((2 : Fin 4).succAbove i))
  have hP : p = q := Subtype.ext
    ((native_adapted_physical_point_original_value C p₀ y hz).trans
      (native_adapted_physical_point_original_value C q₀ y hz).symm)
  have hD : Lp = Lq :=
    (original_native_adapted_chart_differential_reads_true_ambient C p₀ y hz).trans
      (original_native_adapted_chart_differential_reads_true_ambient C q₀ y hz).symm
  change ψ p * (α p : N4 [⋀^Fin 3]→L[ℝ] ℝ) (fun i => Lp (V i)) =
    ψ q * (α q : N4 [⋀^Fin 3]→L[ℝ] ℝ) (fun i => Lq (V i))
  rw [hP,hD]

/-- The actual α and both native derivative factors are evaluated, locally, in one true
regular frame. This transfers the original B2807 smooth tensor to the actual positive chart. -/
theorem original_same_native_angular_current_is_continuous_at_actual_positive_rows
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ) (z : N4)
    (hz : polarEmbedding z ∈ nativePositiveAdaptedDomain C) :
    ContinuousAt (originalPositiveNativeAngularCurrent S A B C p₀ ψ) z := by
  let y := polarEmbedding z
  let F := nativeAdaptedPhysicalPoint C p₀
  let a := F y
  let q := actualAdaptedExtRechart C p₀ a
  let D := actualAdaptedExtOverlap C p₀ a
  let U := originalNativeFrameOpen S.bundle a
  let α := originalGlobalNativeRelativeThreeForm S.bundle A B
  let β := actualNativeRelativeChartPullback α a
  let v (w : N4) (i : Fin 3) := fderiv ℝ polarEmbedding w (basis4 ((2 : Fin 4).succAbove i))
  let W (w : N4) (i : Fin 3) := fderiv ℝ q (polarEmbedding w) (v w i)
  have hD : IsOpen D := actual_adapted_ext_overlap_open C p₀ a
  have hyD : y ∈ D := ⟨hz,mem_extChartAt_source a⟩
  have hU : IsOpen U := originalNativeFrameOpen_open S.bundle a
  have hqU : q y ∈ U := original_relative_native_actual_center_lies_in_its_own_frame S.bundle a
  have hqS : ContDiffOn ℝ ∞ q D :=
    fun p hp => (actual_adapted_ext_rechart_smooth_at C p₀ a p hp).contDiffWithinAt
  have hqAt : ContDiffAt ℝ ∞ q y := hqS.contDiffAt (hD.mem_nhds hyD)
  have hπS : ContDiff ℝ ∞ polarEmbedding := polar_map_contDiff
  have hπ : ContinuousAt polarEmbedding z := hπS.continuous.continuousAt
  have hπOn : ContDiffOn ℝ ∞ polarEmbedding (univ : Set N4) := hπS.contDiffOn
  have hπ' : Continuous (fderiv ℝ polarEmbedding) :=
    continuousOn_univ.mp (hπOn.continuousOn_fderiv_of_isOpen isOpen_univ (by simp))
  have hq' : ContinuousAt (fderiv ℝ q) y :=
    (hqS.continuousOn_fderiv_of_isOpen hD (by simp)).continuousAt (hD.mem_nhds hyD)
  have hqπ' : ContinuousAt (fun w => fderiv ℝ q (polarEmbedding w)) z :=
    continuous_at_actual_composition polarEmbedding (fderiv ℝ q) z hπ hq'
  have hW : ContinuousAt W z := by
    apply continuousAt_pi.2
    intro i
    have hv : ContinuousAt (fun w => v w i) z :=
      hπ'.continuousAt.clm_apply continuousAt_const
    exact hqπ'.clm_apply hv
  have hβS : ContDiffOn ℝ ∞ β U :=
    actual_native_global_relative_three_form_has_smooth_chart_pullbacks S A B a
  have hqπ : ContinuousAt (fun w => q (polarEmbedding w)) z :=
    continuous_at_actual_composition polarEmbedding q z hπ hqAt.continuousAt
  have hβ' : ContinuousAt (fun w => β (q (polarEmbedding w))) z :=
    continuous_at_actual_composition (fun w => q (polarEmbedding w)) β z hqπ
      (hβS.contDiffAt (hU.mem_nhds hqU)).continuousAt
  have heval : ContinuousAt (fun w => β (q (polarEmbedding w)) (W w)) z :=
    (continuous_eval : Continuous (fun x : OriginalNativeRealThreeForm × (Fin 3 → N4) =>
      x.1 x.2)).continuousAt.comp (hβ'.prodMk hW)
  have hFπ : ContinuousAt (fun w => F (polarEmbedding w)) z :=
    continuous_at_actual_composition polarEmbedding F z hπ
      (native_adapted_physical_point_smooth_at C p₀ y hz).continuousAt
  have hψ' : ContinuousAt (fun w => ψ (F (polarEmbedding w))) z :=
    continuous_at_actual_composition (fun w => F (polarEmbedding w)) ψ z hFπ
      hψ.continuous.continuousAt
  have hNear : ∀ᶠ w in 𝓝 z, polarEmbedding w ∈ D :=
    hπ.preimage_mem_nhds (hD.mem_nhds hyD)
  have hEq : originalPositiveNativeAngularCurrent S A B C p₀ ψ =ᶠ[𝓝 z]
      (fun w => ψ (F (polarEmbedding w)) * β (q (polarEmbedding w)) (W w)) := by
    filter_upwards [hNear] with w hw
    let y' := polarEmbedding w
    let p' := F y'
    let Q := fderiv ℝ q y'
    let L := originalRelativeNativeChartTangent a (q y')
    have hi : originalInverseChart a (q y') = p' :=
      actual_adapted_ext_rechart_inverse C p₀ a y' hw
    have hf : (mfderiv I4 I4 F y' : N4 →L[ℝ] N4) = L.comp Q :=
      actual_native_adapted_ext_differential C p₀ a y' hw
    change ψ p' * (α p' : N4 [⋀^Fin 3]→L[ℝ] ℝ)
        (fun i => (mfderiv I4 I4 F y' : N4 →L[ℝ] N4) (v w i)) =
      ψ p' * ((α (originalInverseChart a (q y')) :
        N4 [⋀^Fin 3]→L[ℝ] ℝ).compContinuousLinearMap L) (W w)
    rw [hi,hf]
    rfl
  exact (hψ'.mul heval).congr hEq.symm

private theorem native_actual_radius_first_pack_is_continuous :
    Continuous (fun x : ℝ × Z3 => nativePolarRadiusFirstPack x.1 x.2) := by
  let V : ℝ × Z3 → Z4 := fun x => ![x.2 0,x.2 1,x.1,x.2 2]
  have hV : Continuous V := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
    · exact continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_snd
  have hEq : (fun x : ℝ × Z3 => nativePolarRadiusFirstPack x.1 x.2) =
      bulkCoord₄.symm ∘ V := by
    funext x
    apply congrArg bulkCoord₄.symm
    ext i
    fin_cases i <;> rfl
  rw [hEq]
  exact bulkCoord₄.symm.continuous.comp hV

/-- Actual compact angular product: feed the real native pointwise α to the fixed
compact-radial parameter integral, and keep the same read for every fallback. -/
theorem original_native_angular_read_has_continuous_radius_flux
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle) (C : ASDGeometry.AdaptedNormalChart G)
    (p₀ : P) (lo hi : Z2) (s t : ℝ) (hs : 0 < s)
    (hC : originalCoordinateTube lo hi t ⊆ C.chart.source)
    (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ) :
    ContinuousOn (originalSharpNativeAngularFlux S A B C p₀ lo hi ψ) (Icc s t) ∧
    (∀ r ∈ Icc s t, IntegrableOn (fun z =>
        originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z))
        (angularRectangle lo hi)) ∧
    (∀ (q₀ : P) (r : ℝ), r ∈ Icc s t →
        originalSharpNativeAngularFlux S A B C q₀ lo hi ψ r =
          originalSharpNativeAngularFlux S A B C p₀ lo hi ψ r) := by
  let R := Icc s t
  let I := angularRectangle lo hi
  let σ := fun x : ℝ × Z3 => nativePolarRadiusFirstPack x.1 x.2
  let Φ : ℝ × Z3 → ℝ := fun w => originalPositiveNativeAngularCurrent S A B C p₀ ψ (σ w)
  have hPos (w : ℝ × Z3) (hw : w ∈ R ×ˢ I) :
      polarEmbedding (σ w) ∈ nativePositiveAdaptedDomain C := by
    have hBox := positive_native_polar_pack_mem_actual_closed_box lo hi s t w hw
    exact actual_adapted_coordinate_closed_shell_is_positive C lo hi s t hs hC
      (actual_positive_closed_polar_box_maps_shell lo hi s t hs hBox)
  have hΦ : ContinuousOn Φ (R ×ˢ I) := by
    intro w hw
    have hα : ContinuousAt (originalPositiveNativeAngularCurrent S A B C p₀ ψ) (σ w) :=
      original_same_native_angular_current_is_continuous_at_actual_positive_rows
        S A B C p₀ ψ hψ (σ w) (hPos w hw)
    have hσ : ContinuousAt σ w := native_actual_radius_first_pack_is_continuous.continuousAt
    exact (continuous_at_actual_composition σ (originalPositiveNativeAngularCurrent S A B C p₀ ψ) w hσ hα).continuousWithinAt
  have hF := continuous_integral_over_same_compact_angular_rectangle lo hi s t Φ hΦ
  refine ⟨hF.1,hF.2,?_⟩
  intro q₀ r hr
  apply setIntegral_congr_fun (measurableSet_Icc : MeasurableSet I)
  intro z hz
  exact original_native_positive_angular_current_ignores_off_domain_fallback
    S A B C q₀ p₀ ψ (σ (r,z)) (hPos (r,z) ⟨hr,hz⟩)

end SameActualAngularRead

section NativeCompactSharpLimit

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d ν omega)
local notation "G" => S.completion
local notation "P" => ASDGeometry.Complement G
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

private theorem original_native_relative_tests_integrable_on_actual_compact
    (hS : S.GeometryConditions) (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA FB : ASDClosedGraph.TwoForm S.bundle)
    (hFA : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA)
    (hFB : ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB)
    (H : Set P) (hH : IsCompact H)
    (ψ : P → ℝ) (hψ : ContMDiff I4 IR ∞ ψ) :
    IntegrableOn (fun p => ψ p * nativeSignedCurvatureDifference S A B p) H S.measure ∧
      IntegrableOn (nativeRelativeDerivativeDensity S A B ψ) H S.measure := by
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace N4 P
  letI : SigmaCompactSpace P := inferInstance
  let κ := nativeSignedCurvatureDifference S A B
  have hAll := (the_same_original_native_curvature_pair_has_its_global_compact_test_stokes
    S hS A B FA FB hFA hFB).1
  obtain ⟨V,hV,hHV,_,hVC⟩ := exists_open_between_and_isCompact_closure hH isOpen_univ (subset_univ H)
  obtain ⟨W,hW,hHW,hWV,_⟩ := exists_open_between_and_isCompact_closure hH hV hHV
  obtain ⟨χ,hχ,_,hSupp,hOne⟩ := exists_contMDiff_support_eq_eq_one_iff (I := I4)
    (n := (⊤ : ENat)) hV isClosed_closure hWV
  have hKχ : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [tsupport,hSupp]
    exact hVC
  have ht : IntegrableOn κ H S.measure := by
    refine ((hAll χ hχ hKχ).1.integrableOn).congr ?_
    filter_upwards [ae_restrict_mem hH.measurableSet] with p hp
    change χ p * κ p = κ p
    rw [(hOne p).mp (subset_closure (hHW hp)),one_mul]
  have hψC : ContinuousOn ψ H := hψ.continuous.continuousOn
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn hψC
  constructor
  · apply ht.bdd_mul (hψC.aestronglyMeasurable hH.measurableSet) (c := M)
    filter_upwards [ae_restrict_mem hH.measurableSet] with p hp
    exact hM p hp
  · have hJ (f : P → ℝ) (hf : ContMDiff I4 IR ∞ f) (hK : HasCompactSupport f) :
      Integrable (nativeRelativeDerivativeDensity S A B f) S.measure := (hAll f hf hK).2.1
    have hU : IsOpen (univ : Set P) := isOpen_univ
    simpa only [one_mul] using compact_weighted_integrable_under_true_original_test S A B hJ
      hH hU (subset_univ H) ψ (fun _ => (1 : ℝ)) (fun _ _ => hψ.contMDiffAt) continuousOn_const

private theorem original_native_shrinking_radial_test_bands_limit_to_strict_physical_window
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (s t : ℝ) (hs : 0 < s) (hst : s < t)
    (hC : originalCoordinateTube lo hi t ⊆ C.chart.source)
    (g : P → ℝ) (hg : IntegrableOn g (actualAdaptedClosedShell C lo hi s t) S.measure)
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 < δ n) (hδb : ∀ n, δ n ≤ (t-s)/4)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in actualAdaptedClosedShell C lo hi s t,
        actualAdaptedRadialBand C s (s+δ n) (t-δ n) t p * g p ∂S.measure) atTop
      (𝓝 (∫ p in actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s t, g p ∂S.measure)) := by
  let H := actualAdaptedClosedShell C lo hi s t
  let L := actualAdaptedClosedShell C lo hi s s
  let R := actualAdaptedClosedShell C lo hi t t
  let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s t
  let r := actualAdaptedRadius C
  let μ := S.measure.restrict H
  let β := fun n => actualAdaptedRadialBand C s (s+δ n) (t-δ n) t
  let f := fun n p => β n p * g p
  have hH : IsCompact H := actual_adapted_closed_shell_compact C lo hi s t hs hC
  have hCs : originalCoordinateTube lo hi s ⊆ C.chart.source :=
    (coordinate_tubes_mono lo hi hst.le).trans hC
  have hL : IsCompact L := actual_adapted_closed_shell_compact C lo hi s s hs hCs
  have hR : IsCompact R := actual_adapted_closed_shell_compact C lo hi t t (hs.trans hst) hC
  have hD : MeasurableSet D := hH.measurableSet.diff (hL.measurableSet.union hR.measurableSet)
  have hDH : D ⊆ H := sdiff_subset
  have hMember : ∀ᵐ p ∂μ, p ∈ H := ae_restrict_mem hH.measurableSet
  have hr : ContinuousOn r H := by
    intro p hp
    have hp' := ((actual_adapted_closed_shell_mem_iff C lo hi s t hC p).1 hp).1
    exact (actual_adapted_radius_smooth_at C hp').continuousAt.continuousWithinAt
  have hβC (n : ℕ) : ContinuousOn (β n) H :=
    ((actual_radial_ramp_smooth s (s+δ n)).continuous.comp_continuousOn hr).sub
      ((actual_radial_ramp_smooth (t-δ n) t).continuous.comp_continuousOn hr)
  have hfM : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ :=
    Eventually.of_forall (fun n => ((hβC n).aestronglyMeasurable hH.measurableSet).mul hg.aestronglyMeasurable)
  have hBound : ∀ᶠ n in atTop, ∀ᵐ p ∂μ, ‖f n p‖ ≤ ‖g p‖ := by
    apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro p
    have hβ : ‖β n p‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_le]
      change -1 ≤ Real.smoothTransition ((r p-s)/(s+δ n-s)) -
        Real.smoothTransition ((r p-(t-δ n))/(t-(t-δ n))) ∧
        Real.smoothTransition ((r p-s)/(s+δ n-s)) -
          Real.smoothTransition ((r p-(t-δ n))/(t-(t-δ n))) ≤ 1
      constructor <;> linarith only [
        Real.smoothTransition.nonneg ((r p-s)/(s+δ n-s)),
        Real.smoothTransition.le_one ((r p-s)/(s+δ n-s)),
        Real.smoothTransition.nonneg ((r p-(t-δ n))/(t-(t-δ n))),
        Real.smoothTransition.le_one ((r p-(t-δ n))/(t-(t-δ n)))]
    rw [show f n p = β n p * g p from rfl,norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ (norm_nonneg (g p))
  have hPt : ∀ᵐ p ∂μ, Tendsto (fun n => f n p) atTop (𝓝 (D.indicator g p)) := by
    filter_upwards [hMember] with p hp
    have hp' : r p ∈ Icc s t :=
      ((actual_closed_shell_reads_its_same_tangential_row_and_radius C lo hi s t hC p).1 hp).2.2
    have hEq : (fun n => f n p) =ᶠ[atTop] (fun _ : ℕ => D.indicator g p) := by
      by_cases hpD : p ∈ D
      · have hRadii := (actual_sharp_open_annulus_keeps_exact_same_tangential_coordinates
          C lo hi s t hst hC p).1 hpD
        have hl : 0 < r p-s := sub_pos.mpr hRadii.2.1
        have hu : 0 < t-r p := sub_pos.mpr hRadii.2.2
        have hnear : ∀ᶠ n in atTop, δ n < min (r p-s) (t-r p) :=
          hδ (gt_mem_nhds (lt_min hl hu))
        filter_upwards [hnear] with n hn
        have hlow : s+δ n ≤ r p := by linarith [hn.trans_le (min_le_left (r p-s) (t-r p))]
        have hupp : r p ≤ t-δ n := by linarith [hn.trans_le (min_le_right (r p-s) (t-r p))]
        change (actualRadialRamp s (s+δ n) (r p) -
          actualRadialRamp (t-δ n) t (r p)) * g p = D.indicator g p
        rw [actual_radial_ramp_one (by linarith [hδ0 n]) hlow,
          actual_radial_ramp_zero (by linarith [hδ0 n]) hupp, sub_zero,one_mul,
          indicator_of_mem hpD]
      · have hEnd : r p = s ∨ r p = t := by
          by_contra! hE
          exact hpD ((actual_sharp_open_annulus_keeps_exact_same_tangential_coordinates
            C lo hi s t hst hC p).2 ⟨hp,lt_of_le_of_ne hp'.1 hE.1.symm,lt_of_le_of_ne hp'.2 hE.2⟩)
        apply Eventually.of_forall
        intro n
        have hLow : s < s+δ n := by linarith [hδ0 n]
        have hHigh : t-δ n < t := by linarith [hδ0 n]
        have hSep : s+δ n ≤ t-δ n := by linarith [hδb n]
        change (actualRadialRamp s (s+δ n) (r p) -
          actualRadialRamp (t-δ n) t (r p)) * g p = D.indicator g p
        rw [indicator_of_notMem hpD]
        rcases hEnd with hEnd|hEnd
        · rw [hEnd,actual_radial_ramp_zero hLow le_rfl,
            actual_radial_ramp_zero hHigh (hLow.le.trans hSep),sub_self,zero_mul]
        · rw [hEnd,actual_radial_ramp_one hLow (hSep.trans hHigh.le),
            actual_radial_ramp_one hHigh le_rfl,sub_self,zero_mul]
    exact tendsto_const_nhds.congr' hEq.symm
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (F := f) (f := D.indicator g) (fun p => ‖g p‖) hfM hBound hg.norm hPt
  have hCut : (∫ p, D.indicator g p ∂μ) = ∫ p in D, g p ∂S.measure := by
    rw [integral_indicator hD]
    change (∫ p, g p ∂((S.measure.restrict H).restrict D)) = _
    rw [Measure.restrict_restrict hD, inter_eq_left.2 hDH]
  rwa [hCut] at hlim

end NativeCompactSharpLimit

def ExpectedWholeB2824ActualSharpOriginalNativePositiveAnnularStokes : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
      (FA FB : ASDClosedGraph.TwoForm S.bundle),
      ASDClosedGraph.CurvatureRepresents S.bundle A.val.val FA →
      ASDClosedGraph.CurvatureRepresents S.bundle B.val.val FB →
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI : MeasurableSpace P := borel P
      ∀ (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (s t : ℝ)
        (hlo : lo ≤ hi) (hs : 0 < s) (hst : s < t)
        (hC : originalCoordinateTube lo hi t ⊆ C.chart.source)
        (ψ : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ψ →
        actualAdaptedTangentialSupport C lo hi ψ →
      let H := actualAdaptedClosedShell C lo hi s t
      let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s t
      let p₀ := chosenOriginalPositiveShellPoint C lo hi s t hs hlo hst.le hC
      let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
      let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
      let κ := nativeSignedCurvatureDifference S A B
      let j := nativeRelativeDerivativeDensity S A B ψ
      IsCompact H ∧ S.measure H < ⊤ ∧ MeasurableSet D ∧
      (∀ p : P, p ∈ D ↔ p ∈ H ∧ s < actualAdaptedRadius C p ∧ actualAdaptedRadius C p < t) ∧
      (∀ r ∈ Icc s t, S.measure (H ∩ {p : P | actualAdaptedRadius C p = r}) = 0) ∧
      ContinuousOn F (Icc s t) ∧
      (∀ r ∈ Icc s t, IntegrableOn (fun z =>
        originalPositiveNativeAngularCurrent S A B C p₀ ψ (nativePolarRadiusFirstPack r z))
        (angularRectangle lo hi)) ∧
      (∀ (q₀ : P) (r : ℝ), r ∈ Icc s t →
        originalSharpNativeAngularFlux S A B C q₀ lo hi ψ r = F r) ∧
      IntegrableOn (fun p => ψ p * κ p) H S.measure ∧ IntegrableOn j H S.measure ∧
      (∫ p in D, ψ p * κ p ∂S.measure) + (∫ p in D, j p ∂S.measure) =
        ε * (F t - F s) ∧
      (∫ p in H, ψ p * κ p ∂S.measure) + (∫ p in H, j p ∂S.measure) =
        ε * (F t - F s)

theorem the_same_original_positive_native_annulus_has_its_sharp_relative_stokes :
    ExpectedWholeB2824ActualSharpOriginalNativePositiveAnnularStokes.{u} := by
  intro K d ν omega S hS A B FA FB hFA hFB
  dsimp only
  intro C lo hi s t hlo hs hst hC ψ hψ hTan
  let P := ASDGeometry.Complement S.completion
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let H := actualAdaptedClosedShell C lo hi s t
  let D := actualOpenRadialAnnulusOnSameTangentialWindow C lo hi s t
  let p₀ := chosenOriginalPositiveShellPoint C lo hi s t hs hlo hst.le hC
  let F := originalSharpNativeAngularFlux S A B C p₀ lo hi ψ
  let ε := nativeOrientationSign (originalAdaptedOrientationCoefficient C (adaptedAnchorOnAxis lo))
  let κ := nativeSignedCurvatureDifference S A B
  let j := nativeRelativeDerivativeDensity S A B ψ
  obtain ⟨hH,hMass,hHm,hDm,hLevel,hAE⟩ :=
    original_native_closed_sharp_annulus_drops_only_its_actual_null_radius_levels
      S hS C p₀ lo hi s t hs hst hC
  obtain ⟨hFC,hFI,hInd⟩ := original_native_angular_read_has_continuous_radius_flux
    S A B C p₀ lo hi s t hs hC ψ hψ
  obtain ⟨hK,hJ⟩ := original_native_relative_tests_integrable_on_actual_compact
    S hS A B FA FB hFA hFB H hH ψ hψ
  let δ : ℕ → ℝ := originalPhysicalDyadicRadius ((t-s)/4)
  have hd : 0 < (t-s)/4 := div_pos (sub_pos.mpr hst) (by norm_num)
  have hd₀ (n : ℕ) : 0 < δ n := dyadic_positive ((t-s)/4) hd n
  have hdb (n : ℕ) : δ n ≤ (t-s)/4 := dyadic_below ((t-s)/4) hd.le n
  have hdLim : Tendsto δ atTop (𝓝 0) := dyadic_to_zero ((t-s)/4)
  have hδa (n : ℕ) : s < s+δ n := by linarith [hd₀ n]
  have hδc (n : ℕ) : t-δ n < t := by linarith [hd₀ n]
  have hSep (n : ℕ) : s+δ n ≤ t-δ n := by linarith [hdb n]
  have hIS (n : ℕ) : s+δ n ∈ Icc s t :=
    ⟨(hδa n).le,(hSep n).trans (hδc n).le⟩
  have hOS (n : ℕ) : t-δ n ∈ Icc s t :=
    ⟨(hδa n).le.trans (hSep n),(hδc n).le⟩
  have hULed : Tendsto (fun n => s+δ n) atTop (𝓝 s) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdLim (a := s)
  have hLLed : Tendsto (fun n => t-δ n) atTop (𝓝 t) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdLim (a := t)
  have hInLim := same_original_radial_ramp_shrinking_reads_the_continuous_endpoint
    F s t s ⟨le_rfl,hst.le⟩ hFC (fun _ => s) (fun n => s+δ n)
    hδa (fun _ => ⟨le_rfl,hst.le⟩) hIS tendsto_const_nhds hULed
  have hOutLim := same_original_radial_ramp_shrinking_reads_the_continuous_endpoint
    F s t t ⟨hst.le,le_rfl⟩ hFC (fun n => t-δ n) (fun _ => t)
    hδc hOS (fun _ => ⟨hst.le,le_rfl⟩) hLLed tendsto_const_nhds
  let β := fun n => actualAdaptedRadialBand C s (s+δ n) (t-δ n) t
  let g := fun p => ψ p * κ p + j p
  have hBridge (n : ℕ) :
      (∫ p in H, β n p * g p ∂S.measure) =
        ε * ((∫ r in Icc (t-δ n) t, deriv (actualRadialRamp (t-δ n) t) r * F r) -
          (∫ r in Icc s (s+δ n), deriv (actualRadialRamp s (s+δ n)) r * F r)) := by
    let φ := actualAdaptedRadialTest C s (s+δ n) (t-δ n) t ψ
    let side := originalAdaptedLateralTestDensity S A B C ψ s (s+δ n) (t-δ n) t
    obtain ⟨_,_,_,hTS,_,hBulk,hEin,hEout,hSide,_,_⟩ :=
      the_same_original_native_curvature_pair_has_its_actual_adapted_radial_shell
        S hS A B FA FB hFA hFB C lo hi s (s+δ n) (t-δ n) t hs
        (hδa n) (hSep n) (hδc n) hC ψ hψ hTan
    obtain ⟨_,_,_,_,_,_,hPhys⟩ :=
      the_same_original_native_relative_pair_has_its_actual_positive_angular_coarea
        S hS A B FA FB hFA hFB C lo hi s (s+δ n) (t-δ n) t hlo hs
        (hδa n) (hSep n) (hδc n) hC ψ hψ hTan
    have hI1 : IntegrableOn (fun p => β n p * (ψ p * κ p)) H S.measure := by
      apply hBulk.integrableOn.congr
      apply Eventually.of_forall
      intro p
      change (ψ p * β n p) * κ p = β n p * (ψ p * κ p)
      ring
    have hI2 : IntegrableOn (fun p => β n p * j p) H S.measure := hSide
    have hSup : (∫ p in H, β n p * (ψ p * κ p) ∂S.measure) =
        ∫ p, φ p * κ p ∂S.measure := by
      rw [← integral_indicator hHm]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      by_cases hp : p ∈ H
      · rw [indicator_of_mem hp]
        change β n p * (ψ p * κ p) = (ψ p * β n p) * κ p
        ring
      · have hz : φ p = 0 := notMem_support.mp (fun hh => hp (hTS (subset_tsupport φ hh)))
        rw [indicator_of_notMem hp]
        change 0 = φ p * κ p
        rw [hz,zero_mul]
    calc
      _ = (∫ p in H, β n p * (ψ p * κ p) ∂S.measure) + (∫ p in H, β n p * j p ∂S.measure) := by
        rw [← integral_add hI1 hI2]
        apply integral_congr_ae
        exact Eventually.of_forall (fun p => mul_add _ _ _)
      _ = (∫ p, φ p * κ p ∂S.measure) + (∫ p in H, side p ∂S.measure) :=
        congrArg (fun x => x + (∫ p in H, side p ∂S.measure)) hSup
      _ = _ := hPhys
  have hg : IntegrableOn g H S.measure := hK.add hJ
  have hNativeLimit := original_native_shrinking_radial_test_bands_limit_to_strict_physical_window
    S C lo hi s t hs hst hC g hg δ hd₀ hdb hdLim
  have hBdyLimit := (hOutLim.sub hInLim).const_mul ε
  have hN := (tendsto_congr' (Eventually.of_forall hBridge)).mpr hBdyLimit
  have hSharpG : (∫ p in D, g p ∂S.measure) = ε * (F t-F s) :=
    tendsto_nhds_unique hNativeLimit hN
  have hDH : D ⊆ H := sdiff_subset
  have hSharp : (∫ p in D, ψ p * κ p ∂S.measure) + (∫ p in D, j p ∂S.measure) =
      ε * (F t-F s) := by
    exact (integral_add (hK.mono_set hDH) (hJ.mono_set hDH)).symm.trans hSharpG
  have hKClosed : (∫ p in H, ψ p * κ p ∂S.measure) = ∫ p in D, ψ p * κ p ∂S.measure :=
    setIntegral_congr_set hAE
  have hJClosed : (∫ p in H, j p ∂S.measure) = ∫ p in D, j p ∂S.measure :=
    setIntegral_congr_set hAE
  have hClosed : (∫ p in H, ψ p * κ p ∂S.measure) + (∫ p in H, j p ∂S.measure) =
      ε * (F t-F s) :=
    (congrArg₂ (·+·) hKClosed hJClosed).trans hSharp
  exact ⟨hH,hMass,hDm,actual_sharp_open_annulus_keeps_exact_same_tangential_coordinates C lo hi s t hst hC,
    hLevel,hFC,hFI,hInd,hK,hJ,hSharp,hClosed⟩

end KnotHolonomy.ProofExecution20261113.OriginalNativePositiveAdaptedAnnulusHasItsSharpRelativeStokes
