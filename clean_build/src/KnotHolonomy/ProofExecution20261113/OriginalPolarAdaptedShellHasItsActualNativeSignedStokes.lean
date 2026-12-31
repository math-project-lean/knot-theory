import KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
import KnotHolonomy.ProofExecution20261113.OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes
import KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
import KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk

noncomputable section
open Set Filter Function MeasureTheory Matrix Manifold
open scoped _root_.Topology ContDiff BigOperators InnerProductSpace Manifold Matrix.Norms.Elementwise ENNReal
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk
open KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
universe u

local notation "N4" => Model 4
open private form natural_form signedForm form_basis from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
open private actual_rank_rechart_bulk_positive rank_pull_gauge from
  KnotHolonomy.ProofExecution20261113.OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk
open private unit_model2_actual_angle norm_normal_unit actual_slot_coord
  actual_proj_axis_plus_normal from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay

/-- The original chart coordinates in the physical positive polar order
(u₀,u₁,ρ,θ). Actual ambient orientation is carried separately by the
B2779 native chart compatibility hypotheses. -/
def polarEmbedding (x : N4) : N4 :=
  tubeFaceCoord (x 2) ![x 0,x 1,x 3]

def polarLo (lo : Z2) (δ : ℝ) : Z4 := ![lo 0,lo 1,δ,-Real.pi]
def polarHi (hi : Z2) (r : ℝ) : Z4 := ![hi 0,hi 1,r,Real.pi]

def polarClosedBox (lo hi : Z2) (δ r : ℝ) : Set Z4 :=
  Icc (polarLo lo δ) (polarHi hi r)

/-- This changes the domain of the four-dimensional integral only. The
closed radial and angular faces are still the actual Stokes faces. -/
def polarSeamCut (lo hi : Z2) (δ r : ℝ) : Set Z4 :=
  {x ∈ polarClosedBox lo hi δ r | δ < x 2 ∧ -Real.pi < x 3}

def actualPolarSeamCut (lo hi : Z2) (δ r : ℝ) : Set N4 :=
  bulkCoord₄.symm '' polarSeamCut lo hi δ r

def polarPhysicalSlot (i : Fin 4) (t : ℝ) (z : Z3) : N4 :=
  bulkCoord₄.symm (i.insertNth t z)

/-- Same actual B904 three-form applied to the three physical derivative
columns with the coordinate boundary sign for the omitted slot i. -/
def polarOrientedIntegrand (A B : RankForm) (i : Fin 4) (t : ℝ) (z : Z3) : ℝ :=
  let x := polarPhysicalSlot i t z
  (-1 : ℝ)^i.val * ((form A B (polarEmbedding x))
    (fun j => fderiv ℝ polarEmbedding x (rbasis (i.succAbove j)))).re / (8 * Real.pi^2)

def polarOrientedFace (A B : RankForm) (lo hi : Z2) (δ r : ℝ)
    (i : Fin 4) (top : Bool) : ℝ :=
  ∫ z in Icc (polarLo lo δ ∘ i.succAbove) (polarHi hi r ∘ i.succAbove),
    polarOrientedIntegrand A B i (if top then polarHi hi r i else polarLo lo δ i) z

def polarLateralSum (A B : RankForm) (lo hi : Z2) (δ r : ℝ) : ℝ :=
  ∑ i : Fin 2, (polarOrientedFace A B lo hi δ r (tangentSlot i) true -
    polarOrientedFace A B lo hi δ r (tangentSlot i) false)

def ExpectedWholeB2781 : Prop :=
  ∀ (knot : Representative) (disk : ImmersedDisk knot) (ν : ℕ) (omega : ℝ)
    (S : ASDSetup.Raw.{u} disk ν omega) (_hS : S.GeometryConditions)
    (C : ASDGeometry.AdaptedNormalChart S.completion)
    (Ωb Ωr : ASDConfiguration.SmoothSU2Connection S.bundle)
    (Fb Fr : ASDClosedGraph.TwoForm S.bundle)
    (_hFb : ASDClosedGraph.CurvatureRepresents S.bundle Ωb.val.val Fb)
    (_hFr : ASDClosedGraph.CurvatureRepresents S.bundle Ωr.val.val Fr)
    (lo hi : Z2) (R : ℝ) (A B : RankForm),
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
    let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
    lo ≤ hi → 0 < R →
    originalCoordinateTube lo hi R ⊆ C.chart.source →
    (∀ i, ContDiffOn ℝ ∞ (A i) C.chart.source ∧ ContDiffOn ℝ ∞ (B i) C.chart.source) →
    ActualTangentDiagonal A C.chart.source → ActualTangentDiagonal B C.chart.source →
    ActualRegularPatchCover S C Fb Fr A B (originalCoordinateTube lo hi R) →
    Integrable f S.measure → Integrable r₀ S.measure →
    (∀ x : N4, LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap = x 2) ∧
    (volume : Measure Z4) (closedCoordinateTube lo hi 0) = 0 ∧
    (∀ r δ, 0 < δ → δ ≤ r → r ≤ R →
      MeasurableSet (actualPolarSeamCut lo hi δ r) ∧
      (volume : Measure Z4) (polarClosedBox lo hi δ r \ polarSeamCut lo hi δ r) = 0 ∧
      InjOn polarEmbedding (actualPolarSeamCut lo hi δ r) ∧
      polarEmbedding '' actualPolarSeamCut lo hi δ r = originalCoordinateAnnulus lo hi r δ ∧
      polarOrientedFace A B lo hi δ r 3 true = polarOrientedFace A B lo hi δ r 3 false ∧
      polarOrientedFace A B lo hi δ r 2 true = orientedCoarseTubeFace A B lo hi r ∧
      polarOrientedFace A B lo hi δ r 2 false = orientedCoarseTubeFace A B lo hi δ ∧
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x - r₀ x ∂S.measure) =
        orientedCoarseTubeFace A B lo hi r - orientedCoarseTubeFace A B lo hi δ +
          polarLateralSum A B lo hi δ r) ∧
    (∀ r, 0 < r → r ≤ R →
      (∀ (i : Fin 2) (top : Bool),
        Tendsto (fun n => polarOrientedFace A B lo hi (originalPhysicalDyadicRadius r n) r (tangentSlot i) top)
          atTop (𝓝 (polarOrientedFace A B lo hi 0 r (tangentSlot i) top))) ∧
      (∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure) =
        orientedCoarseTubeFace A B lo hi r + polarLateralSum A B lo hi 0 r) ∧
    KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes.ActualOrderedLineBoxRead
      (originalAxisCoordinates ⁻¹' C.chart.source) (actualLineBulk A B lo hi) (actualLineFace A B lo hi) ∧
    actualLineBulk A B lo hi =
      ∑ i : Fin 2, (actualLineFace A B lo hi i true - actualLineFace A B lo hi i false)

private theorem normal_unit_exact_signed_seam :
    normalUnit (-Real.pi) = normalUnit Real.pi := by
  simp [normalUnit,Real.cos_neg,Real.sin_neg]

private theorem normal_unit_on_half_open_original_branch (x : E2) (hx : ‖x‖ = 1) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, normalUnit θ = x := by
  obtain ⟨θ,hθ,hunit⟩ := unit_model2_actual_angle x hx
  by_cases he : θ = -Real.pi
  · exact ⟨Real.pi,⟨by linarith only [Real.pi_pos],le_rfl⟩,
      normal_unit_exact_signed_seam.symm.trans (he ▸ hunit)⟩
  · exact ⟨θ,⟨lt_of_le_of_ne hθ.1 (Ne.symm he),hθ.2⟩,hunit⟩


open private normal_unit_slots normal_proj_eq from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
open private tube_membership annulus_membership coordinate_tubes_mono from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

private theorem polar_box_mem_iff (lo hi : Z2) (δ r : ℝ) (z : Z4) :
    z ∈ polarClosedBox lo hi δ r ↔
      (![z 0,z 1] : Z2) ∈ Icc lo hi ∧ z 2 ∈ Icc δ r ∧ z 3 ∈ Icc (-Real.pi) Real.pi := by
  change _ ∧ _ ↔ (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  simp only [Pi.le_def]
  simp [polarLo,polarHi,Fin.forall_fin_succ]
  tauto

private theorem polar_cut_mem_iff (lo hi : Z2) (δ r : ℝ) (x : N4) :
    x ∈ actualPolarSeamCut lo hi δ r ↔
      (![x 0,x 1] : Z2) ∈ Icc lo hi ∧ x 2 ∈ Ioc δ r ∧ x 3 ∈ Ioc (-Real.pi) Real.pi := by
  have hh : x ∈ actualPolarSeamCut lo hi δ r ↔ bulkCoord₄ x ∈ polarSeamCut lo hi δ r := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
    · intro hx
      exact ⟨bulkCoord₄ x,hx,bulkCoord₄.symm_apply_apply x⟩
  rw [hh]
  change (bulkCoord₄ x ∈ polarClosedBox lo hi δ r ∧ δ < x 2 ∧ -Real.pi < x 3) ↔ _
  rw [polar_box_mem_iff]
  change (_ ∧ (_ ∧ _) ∧ (_ ∧ _)) ∧ _ ∧ _ ↔ _ ∧ (_ ∧ _) ∧ (_ ∧ _)
  constructor
  · rintro ⟨⟨hxy,⟨_,hR⟩,⟨_,hθ⟩⟩,hδ,hπ⟩
    exact ⟨hxy,⟨hδ,hR⟩,⟨hπ,hθ⟩⟩
  · rintro ⟨hxy,⟨hδ,hR⟩,⟨hπ,hθ⟩⟩
    exact ⟨⟨hxy,⟨hδ.le,hR⟩,⟨hπ.le,hθ⟩⟩,hδ,hπ⟩

private theorem polar_as_axis_normal (x : N4) :
    polarEmbedding x = originalAxisCoordinates (sourceCoord₂.symm ![x 0,x 1]) +
      ASDGeometry.normalInclusion (x 2 • normalUnit (x 3)) := by
  rw [polarEmbedding,tubeFaceCoord,← map_smul]
  rfl

private theorem polar_normal_read (x : N4) :
    ASDGeometry.normalProjection (polarEmbedding x) = x 2 • normalUnit (x 3) := by
  rw [polar_as_axis_normal,actual_proj_axis_plus_normal]

private theorem polar_tangent_reads (x : N4) :
    polarEmbedding x 0 = x 0 ∧ polarEmbedding x 1 = x 1 := by
  rw [polar_as_axis_normal]
  have h := actual_slot_coord (sourceCoord₂.symm ![x 0,x 1]) (x 2 • normalUnit (x 3))
  exact ⟨h.1,h.2.1⟩

private theorem polar_normal_radius (x : N4) (hx : 0 ≤ x 2) :
    ‖ASDGeometry.normalProjection (polarEmbedding x)‖ = x 2 := by
  rw [polar_normal_read,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx,norm_normal_unit,mul_one]

private theorem original_components_separate (x y : N4)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (hN : ASDGeometry.normalProjection x = ASDGeometry.normalProjection y) :
    x = y := by
  have proj0 (z : N4) : ASDGeometry.normalProjection z 0 = z 2 := by simp [normal_proj_eq]
  have proj1 (z : N4) : ASDGeometry.normalProjection z 1 = z 3 := by simp [normal_proj_eq]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · change x 2 = y 2
    rw [←proj0 x,←proj0 y,hN]
  · change x 3 = y 3
    rw [←proj1 x,←proj1 y,hN]

private theorem original_half_open_angle_injective :
    InjOn normalUnit (Ioc (-Real.pi) Real.pi) := by
  intro θ hθ φ hφ he
  have hc := congrArg (fun z : E2 => z 0) he
  have hs := congrArg (fun z : E2 => z 1) he
  rw [(normal_unit_slots θ).1,(normal_unit_slots φ).1] at hc
  rw [(normal_unit_slots θ).2,(normal_unit_slots φ).2] at hs
  rw [← Complex.arg_cos_add_sin_mul_I hθ,← Complex.arg_cos_add_sin_mul_I hφ,
    ← Complex.ofReal_cos,← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_sin,hc,hs]

private theorem polar_cut_is_injective (lo hi : Z2) (δ r : ℝ) (hδ : 0 < δ) :
    InjOn polarEmbedding (actualPolarSeamCut lo hi δ r) := by
  intro x hx y hy hxy
  obtain ⟨hxt,hxr,hxθ⟩ := (polar_cut_mem_iff lo hi δ r x).mp hx
  obtain ⟨hyt,hyr,hyθ⟩ := (polar_cut_mem_iff lo hi δ r y).mp hy
  have h0 : x 0 = y 0 := by rw [← (polar_tangent_reads x).1,← (polar_tangent_reads y).1,hxy]
  have h1 : x 1 = y 1 := by rw [← (polar_tangent_reads x).2,← (polar_tangent_reads y).2,hxy]
  have hr : x 2 = y 2 := by rw [← polar_normal_radius x (hδ.trans hxr.1).le,
    ← polar_normal_radius y (hδ.trans hyr.1).le,hxy]
  have hN := congrArg ASDGeometry.normalProjection hxy
  rw [polar_normal_read,polar_normal_read,← hr] at hN
  have hh := congrArg (fun z : E2 => (x 2)⁻¹ • z) hN
  simp only [smul_smul,inv_mul_cancel₀ (ne_of_gt (hδ.trans hxr.1)),one_smul] at hh
  have hθ := original_half_open_angle_injective hxθ hyθ hh
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact hr
  · exact hθ

private theorem exact_polar_image_of_original_annulus (lo hi : Z2) (δ r : ℝ) (hδ : 0 < δ) :
    polarEmbedding '' actualPolarSeamCut lo hi δ r = originalCoordinateAnnulus lo hi r δ := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ht,hr,hθ⟩ := (polar_cut_mem_iff lo hi δ r x).mp hx
    have hp := polar_normal_radius x (hδ.trans hr.1).le
    refine (annulus_membership lo hi r δ _).mpr ⟨?_,by rw [hp]; exact hr.1⟩
    apply (tube_membership lo hi r _).mpr
    refine ⟨?_,by rw [hp]; exact hr.2⟩
    change (![polarEmbedding x 0,polarEmbedding x 1] : Z2) ∈ Icc lo hi
    rw [(polar_tangent_reads x).1,(polar_tangent_reads x).2]
    exact ht
  · intro hy
    obtain ⟨hy',hd⟩ := (annulus_membership lo hi r δ y).mp hy
    obtain ⟨hyT,hyR⟩ := (tube_membership lo hi r y).mp hy'
    let ρ := ‖ASDGeometry.normalProjection y‖
    let w := ρ⁻¹ • ASDGeometry.normalProjection y
    have hp : 0 < ρ := hδ.trans hd
    have hunit : ‖w‖ = 1 := by
      change ‖ρ⁻¹ • ASDGeometry.normalProjection y‖ = 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
      exact inv_mul_cancel₀ hp.ne'
    obtain ⟨θ,hθ,hw⟩ := normal_unit_on_half_open_original_branch w hunit
    let x : N4 := bulkCoord₄.symm ![y 0,y 1,ρ,θ]
    have hr : x 2 = ρ := rfl
    have ht : x 3 = θ := rfl
    refine ⟨x,(polar_cut_mem_iff lo hi δ r x).mpr ⟨hyT,⟨hd,hyR⟩,hθ⟩,?_⟩
    apply original_components_separate (polarEmbedding x) y
    · exact (polar_tangent_reads x).1
    · exact (polar_tangent_reads x).2
    · rw [polar_normal_read,hr,ht,hw]
      change ρ • (ρ⁻¹ • ASDGeometry.normalProjection y) = ASDGeometry.normalProjection y
      rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

open private face_coord_formula faceLinear normal_incl_eq tube_columns
  closed_tube_subset_box box4 from
  KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay

private abbrev nCoord (i : Fin 4) : N4 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 4 => ℝ) i

private def polarTangentLinear : N4 →L[ℝ] N4 :=
  (nCoord 0).smulRight (rbasis 0) + (nCoord 1).smulRight (rbasis 1)

private theorem polar_embedding_formula (x : N4) :
    polarEmbedding x = polarTangentLinear x + (x 2 * Real.cos (x 3)) • rbasis 2 +
      (x 2 * Real.sin (x 3)) • rbasis 3 := by
  unfold polarEmbedding
  rw [face_coord_formula]
  rfl

private theorem polar_map_contDiff : ContDiff ℝ ∞ polarEmbedding := by
  rw [show polarEmbedding = _ from funext polar_embedding_formula]
  have hC : ContDiff ℝ ∞ (fun x : N4 => Real.cos (x 3)) := Real.contDiff_cos.comp (nCoord 3).contDiff
  have hS : ContDiff ℝ ∞ (fun x : N4 => Real.sin (x 3)) := Real.contDiff_sin.comp (nCoord 3).contDiff
  have hR : ContDiff ℝ ∞ (fun x : N4 => x 2) := (nCoord 2).contDiff
  exact (polarTangentLinear.contDiff.add ((hR.mul hC).smul contDiff_const)).add
    ((hR.mul hS).smul contDiff_const)

private theorem original_polar_columns (x : N4) :
    fderiv ℝ polarEmbedding x (rbasis 0) = rbasis 0 ∧
    fderiv ℝ polarEmbedding x (rbasis 1) = rbasis 1 ∧
    fderiv ℝ polarEmbedding x (rbasis 2) = Real.cos (x 3) • rbasis 2 + Real.sin (x 3) • rbasis 3 ∧
    fderiv ℝ polarEmbedding x (rbasis 3) =
      (-(x 2 * Real.sin (x 3))) • rbasis 2 + (x 2 * Real.cos (x 3)) • rbasis 3 := by
  have hC := (Real.hasDerivAt_cos (x 3)).hasFDerivAt.comp x (nCoord 3).hasFDerivAt
  have hS := (Real.hasDerivAt_sin (x 3)).hasFDerivAt.comp x (nCoord 3).hasFDerivAt
  have hR := (nCoord 2).hasFDerivAt (x := x)
  have h := ((polarTangentLinear.hasFDerivAt.add ((hR.mul hC).smul_const (rbasis 2))).add
    ((hR.mul hS).smul_const (rbasis 3)))
  have h' := h.congr_of_eventuallyEq
    (show polarEmbedding =ᶠ[𝓝 x] _ from Eventually.of_forall polar_embedding_formula)
  rw [h'.fderiv]
  simp [polarTangentLinear,rbasis,mul_neg,mul_comm]

private theorem polar_exact_positive_angular (x : N4) :
    fderiv ℝ polarEmbedding x (rbasis 3) = normalPositiveAngular (x 2) (x 3) := by
  rw [(original_polar_columns x).2.2.2]
  simp [normalPositiveAngular,normal_incl_eq,EuclideanSpace.basisFun_apply,rbasis,smul_add,smul_smul]

private theorem polar_ordered_det (x : N4) :
    LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap = x 2 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let c := Real.cos (x 3)
  let s := Real.sin (x 3)
  let r := x 2
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1,0,0,0;0,1,0,0;0,0,c,-(r*s);0,0,s,r*c]
  have hcol := original_polar_columns x
  have hM : LinearMap.toMatrix b b (fderiv ℝ polarEmbedding x).toLinearMap = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (fderiv ℝ polarEmbedding x (rbasis j)) i = M i j
    fin_cases j
    · change (fderiv ℝ polarEmbedding x (rbasis 0)) i = M i 0
      rw [hcol.1]
      fin_cases i <;> simp [rbasis,M]
    · change (fderiv ℝ polarEmbedding x (rbasis 1)) i = M i 1
      rw [hcol.2.1]
      fin_cases i <;> simp [rbasis,M]
    · change (fderiv ℝ polarEmbedding x (rbasis 2)) i = M i 2
      rw [hcol.2.2.1]
      fin_cases i <;> simp [rbasis,M,c,s]
    · change (fderiv ℝ polarEmbedding x (rbasis 3)) i = M i 3
      rw [hcol.2.2.2]
      fin_cases i <;> simp [rbasis,M,c,s,r]
  rw [← LinearMap.det_toMatrix b,hM]
  have h00 : M.submatrix Fin.succ (0 : Fin 4).succAbove =
      (!![1,0,0;0,c,-(r*s);0,s,r*c] : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four,h00,Matrix.det_fin_three]
  simp [M,r,c,s]
  nlinarith only [Real.sin_sq_add_cos_sq (x 3),
    congrArg (fun z : ℝ => x 2 * z) (Real.sin_sq_add_cos_sq (x 3))]

open private native_bulk_coordinate_integral coordinate_tube_compact dyadic_positive
  dyadic_below dyadic_decreases dyadic_to_zero dyadic_below_positive from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

private theorem pi_box_fixed_axis_volume_zero {n : ℕ} (lo hi : Fin n → ℝ) (i : Fin n)
    (h : lo i = hi i) : (volume : Measure (Fin n → ℝ)) (Icc lo hi) = 0 := by
  rw [Real.volume_Icc_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h,sub_self,ENNReal.ofReal_zero])

private theorem plane_inside_box_has_zero_volume {n : ℕ} (lo hi : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (volume : Measure (Fin n → ℝ)) {z ∈ Icc lo hi | z i = t} = 0 := by
  let l := Function.update lo i t
  let u := Function.update hi i t
  have hs : {z ∈ Icc lo hi | z i = t} ⊆ Icc l u := by
    rintro z ⟨hz,he⟩
    constructor <;> intro j <;> by_cases hj : j = i
    · subst j
      simp [l,he]
    · simpa [l,Function.update_of_ne hj] using hz.1 j
    · subst j
      simp [u,he]
    · simpa [u,Function.update_of_ne hj] using hz.2 j
  exact measure_mono_null hs (pi_box_fixed_axis_volume_zero l u i (by simp [l,u]))

private theorem polar_axis_volume_zero (lo hi : Z2) :
    (volume : Measure Z4) (closedCoordinateTube lo hi 0) = 0 :=
  measure_mono_null (closed_tube_subset_box lo hi 0)
    (pi_box_fixed_axis_volume_zero _ _ 2 (by change -(0 : ℝ) = 0; exact neg_zero))

private theorem parameter_cut_measurable (lo hi : Z2) (δ r : ℝ) :
    MeasurableSet (polarSeamCut lo hi δ r) := by
  have hc2 : Continuous (fun z : Z4 => z 2) := continuous_apply _
  have hc3 : Continuous (fun z : Z4 => z 3) := continuous_apply _
  exact measurableSet_Icc.inter ((isOpen_lt continuous_const hc2).measurableSet.inter
    (isOpen_lt continuous_const hc3).measurableSet)

private theorem actual_parameter_cut_measurable (lo hi : Z2) (δ r : ℝ) :
    MeasurableSet (actualPolarSeamCut lo hi δ r) :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).measurableSet_image.mpr (parameter_cut_measurable lo hi δ r)

private theorem two_parameter_faces_null (lo hi : Z2) (δ r : ℝ) :
    (volume : Measure Z4) (polarClosedBox lo hi δ r \ polarSeamCut lo hi δ r) = 0 := by
  let U := polarClosedBox lo hi δ r
  have hsub : U \ polarSeamCut lo hi δ r ⊆
      {z ∈ U | z 2 = δ} ∪ {z ∈ U | z 3 = -Real.pi} := by
    rintro z ⟨hz,hnot⟩
    obtain ⟨_,⟨hδ,_⟩,⟨hπ,_⟩⟩ := (polar_box_mem_iff lo hi δ r z).mp hz
    by_cases hr : δ < z 2
    · exact Or.inr ⟨hz,le_antisymm (le_of_not_gt (fun ht => hnot ⟨hz,hr,ht⟩)) hπ⟩
    · exact Or.inl ⟨hz,le_antisymm (le_of_not_gt hr) hδ⟩
  exact measure_mono_null hsub (measure_union_null
    (plane_inside_box_has_zero_volume (polarLo lo δ) (polarHi hi r) 2 δ)
    (plane_inside_box_has_zero_volume (polarLo lo δ) (polarHi hi r) 3 (-Real.pi)))

private theorem polar_bulk_ignores_only_null_parameter_faces (lo hi : Z2) (δ r : ℝ) (f : Z4 → ℝ) :
    (∫ z in polarClosedBox lo hi δ r, f z) = ∫ z in polarSeamCut lo hi δ r, f z := by
  have h : ∀ᵐ z ∂(volume : Measure Z4), z ∉ polarClosedBox lo hi δ r \ polarSeamCut lo hi δ r :=
    ae_iff.mpr (by
       have eq : {z : Z4 | ¬(z ∉ polarClosedBox lo hi δ r \ polarSeamCut lo hi δ r)} =
           polarClosedBox lo hi δ r \ polarSeamCut lo hi δ r := by ext z; simp
       rw [eq]; exact two_parameter_faces_null lo hi δ r)
  apply setIntegral_congr_set
  filter_upwards [h] with z hz
  apply propext
  exact ⟨fun hB => Classical.byContradiction (fun hn => hz ⟨hB,hn⟩),fun hD => hD.1⟩
open private pull transform signed_calculus dir pullOne column b pulled_relative_at relative difference from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

private def originalPolarPulled (A : RankForm) : RankForm := pull polarEmbedding A

private theorem polar_pull_uses_exact_identity_gauge (A : RankForm) :
    transform (fun _ => 1) (fun _ => 1) (originalPolarPulled A) = originalPolarPulled A := by
  funext i x
  simp [transform,dir]

private theorem polar_pull_is_original_rank_pull (A : RankForm) :
    rank_pull_gauge polarEmbedding (fun _ => 1) (fun _ => 1) A = originalPolarPulled A := by
  funext i x
  simp [rank_pull_gauge,originalPolarPulled,pull,pullOne,column,rbasis,b]

private theorem polar_pull_smooth {V : Set N4} (hV : IsOpen V) (A : RankForm)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) V) (i : Fin 4) :
    ContDiffOn ℝ ∞ (originalPolarPulled A i) (polarEmbedding ⁻¹' V) := by
  let O := polarEmbedding ⁻¹' V
  have hO := hV.preimage polar_map_contDiff.continuous
  by_cases ne : O.Nonempty
  · obtain ⟨x,hx⟩ := ne
    exact ((pulled_relative_at (O := O) (V := V) (q := polarEmbedding) (A := A) (B := A)
      hO hV (fun _ hz => hz) polar_map_contDiff.contDiffOn (fun j => ⟨hA j,hA j⟩) x hx).1 i).1
  · change ContDiffOn ℝ ∞ (originalPolarPulled A i) O
    rw [Set.not_nonempty_iff_eq_empty.mp ne]
    exact contDiffOn_empty

private theorem polar_pull_exact_form {V : Set N4} (hV : IsOpen V) {A B : RankForm}
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (x : N4) (hx : polarEmbedding x ∈ V) (v : Fin 3 → N4) :
    form (originalPolarPulled A) (originalPolarPulled B) x v =
      form A B (polarEmbedding x) (fun i => fderiv ℝ polarEmbedding x (v i)) := by
  have hO := hV.preimage polar_map_contDiff.continuous
  have h := natural_form (polarEmbedding ⁻¹' V) V polarEmbedding A B (fun _ => 1) (fun _ => 1)
    hO hV (fun _ hz => hz) polar_map_contDiff.contDiffOn hAB
    contDiffOn_const contDiffOn_const (fun _ _ => by simp) x hx v
  change form (transform (fun _ => 1) (fun _ => 1) (originalPolarPulled A))
    (transform (fun _ => 1) (fun _ => 1) (originalPolarPulled B)) x v = _ at h
  simpa only [polar_pull_uses_exact_identity_gauge] using h

private theorem signed_polar_form_is_omitted_slot (t : N4 [⋀^Fin 3]→L[ℝ] ℂ) (i : Fin 4) :
    (signedForm t i).re / (8 * Real.pi^2) =
      (-1 : ℝ)^i.val * (t (fun j => rbasis (i.succAbove j))).re / (8 * Real.pi^2) := by
  fin_cases i
  · change (signedForm t 0).re / (8 * Real.pi^2) =
      (-1:ℝ)^0 * (t (fun j => rbasis ((0:Fin 4).succAbove j))).re / (8 * Real.pi^2)
    have h : (fun j : Fin 3 => rbasis ((0 : Fin 4).succAbove j)) = ![rbasis 1,rbasis 2,rbasis 3] := by
      funext j; fin_cases j <;> rfl
    rw [h]
    norm_num [signedForm,b,rbasis]
  · change (signedForm t 1).re / (8 * Real.pi^2) =
      (-1:ℝ)^1 * (t (fun j => rbasis ((1:Fin 4).succAbove j))).re / (8 * Real.pi^2)
    have h : (fun j : Fin 3 => rbasis ((1 : Fin 4).succAbove j)) = ![rbasis 0,rbasis 2,rbasis 3] := by
      funext j; fin_cases j <;> rfl
    rw [h]
    norm_num [signedForm,b,rbasis]
  · change (signedForm t 2).re / (8 * Real.pi^2) =
      (-1:ℝ)^2 * (t (fun j => rbasis ((2:Fin 4).succAbove j))).re / (8 * Real.pi^2)
    have h : (fun j : Fin 3 => rbasis ((2 : Fin 4).succAbove j)) = ![rbasis 0,rbasis 1,rbasis 3] := by
      funext j; fin_cases j <;> rfl
    rw [h]
    norm_num [signedForm,b,rbasis]
  · change (signedForm t 3).re / (8 * Real.pi^2) =
      (-1:ℝ)^3 * (t (fun j => rbasis ((3:Fin 4).succAbove j))).re / (8 * Real.pi^2)
    have h : (fun j : Fin 3 => rbasis ((3 : Fin 4).succAbove j)) = ![rbasis 0,rbasis 1,rbasis 2] := by
      funext j; fin_cases j <;> rfl
    rw [h]
    norm_num [signedForm,b,rbasis]

private theorem pulled_face_matches_actual_polar_read {V : Set N4} (hV : IsOpen V) {A B : RankForm}
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (i : Fin 4) (t : ℝ) (z : Z3) (hz : polarEmbedding (polarPhysicalSlot i t z) ∈ V) :
    (signedForm (form (originalPolarPulled A) (originalPolarPulled B) (polarPhysicalSlot i t z)) i).re /
      (8 * Real.pi^2) = polarOrientedIntegrand A B i t z := by
  rw [signed_polar_form_is_omitted_slot,polar_pull_exact_form hV hAB _ hz]
  rfl

private theorem polar_parameter_box_order (lo hi : Z2) (δ r : ℝ)
    (hle : lo ≤ hi) (hδr : δ ≤ r) : polarLo lo δ ≤ polarHi hi r := by
  intro i
  fin_cases i
  · exact hle 0
  · exact hle 1
  · exact hδr
  · change -Real.pi ≤ Real.pi
    linarith only [Real.pi_pos]

private theorem polar_box_maps_to_same_tube (lo hi : Z2) (δ r : ℝ)
    (hδ : 0 ≤ δ) :
    MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi δ r) (originalCoordinateTube lo hi r) := by
  rintro x ⟨z,hz,rfl⟩
  obtain ⟨ht,hr,hθ⟩ := (polar_box_mem_iff lo hi δ r z).mp hz
  have h := polar_normal_radius (bulkCoord₄.symm z) (hδ.trans hr.1)
  refine (tube_membership lo hi r _).mpr ⟨?_,by rw [h]; exact hr.2⟩
  change (![polarEmbedding (bulkCoord₄.symm z) 0,polarEmbedding (bulkCoord₄.symm z) 1] : Z2) ∈ Icc lo hi
  rw [(polar_tangent_reads _).1,(polar_tangent_reads _).2]
  exact ht

private theorem polar_original_box_face_in_box (lo hi : Z2) (δ r : ℝ)
    (hle : lo ≤ hi) (hδr : δ ≤ r) (i : Fin 4) (top : Bool) (z : Z3)
    (hz : z ∈ Icc (polarLo lo δ ∘ i.succAbove) (polarHi hi r ∘ i.succAbove)) :
    i.insertNth (if top then polarHi hi r i else polarLo lo δ i) z ∈ polarClosedBox lo hi δ r := by
  have hll := polar_parameter_box_order lo hi δ r hle hδr i
  have hT : (if top then polarHi hi r i else polarLo lo δ i) ∈
      Icc (polarLo lo δ i) (polarHi hi r i) := by
    cases top <;> simp [hll]
  exact ⟨Fin.le_insertNth_iff.mpr ⟨hT.1,hz.1⟩,Fin.insertNth_le_iff.mpr ⟨hT.2,hz.2⟩⟩


private def literalCartesianFlux (A B : RankForm) (i : Fin 4) (x : N4) : ℂ :=
  (![relative (difference A B) B 1 2 3 x, -relative (difference A B) B 0 2 3 x,
    relative (difference A B) B 0 1 3 x, -relative (difference A B) B 0 1 2 x] : Fin 4 → ℂ) i

private theorem signed_pulled_form_is_original_literally (A B : RankForm) (i : Fin 4) (x : N4) :
    signedForm (form A B x) i = literalCartesianFlux A B i x := by
  simp only [signedForm,form_basis,literalCartesianFlux]

private def cartesianPulledFace (A B : RankForm) (lo hi : Z2) (δ r : ℝ)
    (i : Fin 4) (top : Bool) : ℝ :=
  ∫ z in Icc (polarLo lo δ ∘ i.succAbove) (polarHi hi r ∘ i.succAbove),
    (signedForm (form (originalPolarPulled A) (originalPolarPulled B)
      (polarPhysicalSlot i (if top then polarHi hi r i else polarLo lo δ i) z)) i).re / (8 * Real.pi^2)

private theorem actual_cartesian_polar_balance (V : Set N4) (hV : IsOpen V) (A B : RankForm)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (lo hi : Z2) (δ r : ℝ) (hle : lo ≤ hi) (hδr : δ ≤ r)
    (hMap : MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi δ r) V) :
    (∫ z in polarClosedBox lo hi δ r, coarseChernDifference
      (originalPolarPulled A) (originalPolarPulled B) (bulkCoord₄.symm z)) =
      ∑ i : Fin 4, (polarOrientedFace A B lo hi δ r i true -
        polarOrientedFace A B lo hi δ r i false) := by
  let O := polarEmbedding ⁻¹' V
  have hO : IsOpen O := hV.preimage polar_map_contDiff.continuous
  have hp (i : Fin 4) : ContDiffOn ℝ ∞ (originalPolarPulled A i) O ∧
      ContDiffOn ℝ ∞ (originalPolarPulled B i) O :=
    ⟨polar_pull_smooth hV A (fun j => (hAB j).1) i,polar_pull_smooth hV B (fun j => (hAB j).2) i⟩
  have hs := (OriginalRelativeCurvatureSuppliesItsActualOrientedBoxStokes.the_same_relative_curvature_supplies_its_actual_oriented_box_stokes
    O (originalPolarPulled A) (originalPolarPulled B) hO hp (polarLo lo δ) (polarHi hi r)
    (polar_parameter_box_order lo hi δ r hle hδr) hMap).1
  have hCartesian : (∫ z in polarClosedBox lo hi δ r, coarseChernDifference
      (originalPolarPulled A) (originalPolarPulled B) (bulkCoord₄.symm z)) =
      ∑ i : Fin 4, (cartesianPulledFace A B lo hi δ r i true - cartesianPulledFace A B lo hi δ r i false) := by
    simp only [cartesianPulledFace,signed_pulled_form_is_original_literally]
    exact hs
  have hFace (i : Fin 4) (top : Bool) : cartesianPulledFace A B lo hi δ r i top =
      polarOrientedFace A B lo hi δ r i top := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    apply pulled_face_matches_actual_polar_read hV hAB
    exact hMap ⟨_,polar_original_box_face_in_box lo hi δ r hle hδr i top z hz,rfl⟩
  simpa only [hFace] using hCartesian

private theorem signed_polar_bulk_is_actual_coordinate_annulus
    (V : Set N4) (hV : IsOpen V) (A B : RankForm)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (lo hi : Z2) (δ r : ℝ) (hδ : 0 < δ)
    (hMap : MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi δ r) V) :
    (∫ z in polarClosedBox lo hi δ r, coarseChernDifference
      (originalPolarPulled A) (originalPolarPulled B) (bulkCoord₄.symm z)) =
      remainingCoarseBulk A B lo hi r δ := by
  let O := polarEmbedding ⁻¹' V
  have hO : IsOpen O := hV.preimage polar_map_contDiff.continuous
  let D := actualPolarSeamCut lo hi δ r
  have hD : D ⊆ O := by
    rintro x ⟨z,hz,rfl⟩
    exact hMap ⟨z,hz.1,rfl⟩
  have hPos (x : N4) (hx : x ∈ D) :
      0 ≤ LinearMap.det (fderiv ℝ polarEmbedding x).toLinearMap := by
    rw [polar_ordered_det]
    exact (hδ.trans ((polar_cut_mem_iff lo hi δ r x).mp hx).2.1.1).le
  have hTransport := actual_rank_rechart_bulk_positive O V polarEmbedding A B (fun _ => 1) (fun _ => 1)
    hO hV (fun _ x => x) polar_map_contDiff.contDiffOn hAB contDiffOn_const contDiffOn_const
    (fun _ _ => by simp) D (actual_parameter_cut_measurable lo hi δ r) hD
    (polar_cut_is_injective lo hi δ r hδ) hPos
  simp only [polar_pull_is_original_rank_pull] at hTransport
  have he := exact_polar_image_of_original_annulus lo hi δ r hδ
  rw [he] at hTransport
  let F := coarseChernDifference (originalPolarPulled A) (originalPolarPulled B)
  calc
    _ = ∫ z in polarSeamCut lo hi δ r, F (bulkCoord₄.symm z) :=
      polar_bulk_ignores_only_null_parameter_faces lo hi δ r _
    _ = ∫ z in D, F z := (native_bulk_coordinate_integral F _).symm
    _ = ∫ z in originalCoordinateAnnulus lo hi r δ, coarseChernDifference A B z := hTransport
    _ = _ := native_bulk_coordinate_integral (coarseChernDifference A B) _

private theorem rho_face_integrand_is_same_original (A B : RankForm) (s : ℝ) (z : Z3) :
    polarOrientedIntegrand A B 2 s z = tubeOutwardPullback A B s z := by
  let x := polarPhysicalSlot 2 s z
  have hq : polarEmbedding x = tubeFaceCoord s z := by
    change tubeFaceCoord _ _ = tubeFaceCoord s z
    have he : (![x 0,x 1,x 3] : Z3) = z := by funext j; fin_cases j <;> rfl
    have hr : x 2 = s := rfl
    rw [hr,he]
  have hLast : normalPositiveAngular (x 2) (x 3) = normalPositiveAngular s (z 2) := rfl
  have ha := original_polar_columns x
  have hb := tube_columns s z
  have hCols : (fun j : Fin 3 => fderiv ℝ polarEmbedding x (rbasis ((2 : Fin 4).succAbove j))) =
      fun j => fderiv ℝ (tubeFaceCoord s) z (Pi.single j (1:ℝ)) := by
    funext j
    fin_cases j
    · exact ha.1.trans hb.1.symm
    · exact ha.2.1.trans hb.2.1.symm
    · exact (polar_exact_positive_angular x).trans (hLast.trans hb.2.2.symm)
  unfold polarOrientedIntegrand tubeOutwardPullback
  change (-1:ℝ)^2 * ((form A B (polarEmbedding x))
    (fun j => fderiv ℝ polarEmbedding x (rbasis ((2 : Fin 4).succAbove j)))).re / _ = _
  rw [hq,hCols]
  norm_num

private theorem actual_rho_faces_are_original (A B : RankForm) (lo hi : Z2) (δ r : ℝ) :
    polarOrientedFace A B lo hi δ r 2 true = orientedCoarseTubeFace A B lo hi r ∧
    polarOrientedFace A B lo hi δ r 2 false = orientedCoarseTubeFace A B lo hi δ := by
  have ha : (polarLo lo δ ∘ (2 : Fin 4).succAbove) = ![lo 0,lo 1,-Real.pi] := by
    funext j; fin_cases j <;> rfl
  have hb : (polarHi hi r ∘ (2 : Fin 4).succAbove) = ![hi 0,hi 1,Real.pi] := by
    funext j; fin_cases j <;> rfl
  constructor <;> unfold polarOrientedFace orientedCoarseTubeFace <;>
    rw [ha,hb] <;> apply setIntegral_congr_fun measurableSet_Icc <;> intro z _ <;>
      exact rho_face_integrand_is_same_original _ _ _ _

private theorem theta_seam_pointwise_repeated (A B : RankForm) (z : Z3) :
    polarOrientedIntegrand A B 3 Real.pi z = polarOrientedIntegrand A B 3 (-Real.pi) z := by
  let x := polarPhysicalSlot 3 Real.pi z
  let y := polarPhysicalSlot 3 (-Real.pi) z
  have hθx : x 3 = Real.pi := rfl
  have hθy : y 3 = -Real.pi := rfl
  have he0 : x 0 = y 0 := rfl
  have he1 : x 1 = y 1 := rfl
  have her : x 2 = y 2 := rfl
  have hq : polarEmbedding x = polarEmbedding y := by
    rw [polar_as_axis_normal,polar_as_axis_normal,he0,he1,her,hθx,hθy,normal_unit_exact_signed_seam]
  have hCols : (fun j : Fin 3 => fderiv ℝ polarEmbedding x (rbasis ((3 : Fin 4).succAbove j))) =
      fun j => fderiv ℝ polarEmbedding y (rbasis ((3 : Fin 4).succAbove j)) := by
    have hx := original_polar_columns x
    have hy := original_polar_columns y
    funext j
    fin_cases j
    · exact hx.1.trans hy.1.symm
    · exact hx.2.1.trans hy.2.1.symm
    · change fderiv ℝ polarEmbedding x (rbasis 2) = fderiv ℝ polarEmbedding y (rbasis 2)
      rw [hx.2.2.1,hy.2.2.1,hθx,hθy]
      simp
  unfold polarOrientedIntegrand
  change (-1:ℝ)^3 * ((form A B (polarEmbedding x))
    (fun j => fderiv ℝ polarEmbedding x (rbasis ((3 : Fin 4).succAbove j)))).re / _ =
    (-1:ℝ)^3 * ((form A B (polarEmbedding y))
     (fun j => fderiv ℝ polarEmbedding y (rbasis ((3 : Fin 4).succAbove j)))).re / _
  rw [hq,hCols]

private theorem theta_seam_cancels (A B : RankForm) (lo hi : Z2) (δ r : ℝ) :
    polarOrientedFace A B lo hi δ r 3 true = polarOrientedFace A B lo hi δ r 3 false := by
  unfold polarOrientedFace
  apply setIntegral_congr_fun measurableSet_Icc
  intro z _
  exact theta_seam_pointwise_repeated A B z

private def sideSampleBox (a b δ r : ℝ) : Set Z3 :=
  Icc ![a,δ,-Real.pi] ![b,r,Real.pi]

private theorem side_sample_mem_iff (a b δ r : ℝ) (z : Z3) :
    z ∈ sideSampleBox a b δ r ↔ z 0 ∈ Icc a b ∧ z 1 ∈ Icc δ r ∧ z 2 ∈ Icc (-Real.pi) Real.pi := by
  change _ ∧ _ ↔ (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)
  simp only [Pi.le_def]
  simp [Fin.forall_fin_succ]
  tauto

private theorem side_integrals_limit_at_actual_radial_zero (a b r : ℝ) (hR : 0 < r) (f : Z3 → ℝ)
    (hInt : IntegrableOn f (sideSampleBox a b 0 r) (volume : Measure Z3)) :
    Tendsto (fun n => ∫ z in sideSampleBox a b (originalPhysicalDyadicRadius r n) r, f z)
      atTop (𝓝 (∫ z in sideSampleBox a b 0 r, f z)) := by
  let D (n : ℕ) := sideSampleBox a b (originalPhysicalDyadicRadius r n) r
  let E := sideSampleBox a b 0 r
  let P := {z ∈ E | 0 < z 1}
  have hU : (⋃ n, D n) = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      obtain ⟨ha,hρ,hθ⟩ := (side_sample_mem_iff a b _ r x).mp hn
      exact ⟨(side_sample_mem_iff a b 0 r x).mpr ⟨ha,⟨(dyadic_positive r hR n).le.trans hρ.1,hρ.2⟩,hθ⟩,
        (dyadic_positive r hR n).trans_le hρ.1⟩
    · rintro ⟨hx,hρ⟩
      obtain ⟨n,hn⟩ := dyadic_below_positive r _ hρ
      obtain ⟨ha,hr,hθ⟩ := (side_sample_mem_iff a b 0 r x).mp hx
      exact mem_iUnion.mpr ⟨n,(side_sample_mem_iff a b _ r x).mpr ⟨ha,⟨hn.le,hr.2⟩,hθ⟩⟩
  have hm : Monotone D := by
    intro n m h x hx
    obtain ⟨ha,hρ,hθ⟩ := (side_sample_mem_iff a b _ r x).mp hx
    exact (side_sample_mem_iff a b _ r x).mpr
      ⟨ha,⟨(dyadic_decreases r hR.le h).trans hρ.1,hρ.2⟩,hθ⟩
  have hin : IntegrableOn f (⋃ n, D n) := by rw [hU]; exact hInt.mono_set (fun _ hx => hx.1)
  have h := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Icc) hm hin
  have hNull : (volume : Measure Z3) (E \ P) = 0 := by
    apply measure_mono_null _ (plane_inside_box_has_zero_volume (![a,0,-Real.pi] : Z3) ![b,r,Real.pi] 1 0)
    rintro z ⟨hz,hn⟩
    have hz0 := ((side_sample_mem_iff a b 0 r z).mp hz).2.1.1
    exact ⟨hz,le_antisymm (le_of_not_gt (fun hh => hn ⟨hz,hh⟩)) hz0⟩
  have he : (∫ z in P, f z) = ∫ z in E, f z := by
    symm
    apply setIntegral_congr_set
    have hnot : ∀ᵐ z ∂(volume : Measure Z3), z ∉ E \ P :=
      ae_iff.mpr (by
        have eq : {z : Z3 | ¬(z ∉ E \ P)} = E \ P := by ext z; simp
        rw [eq]; exact hNull)
    filter_upwards [hnot] with z hz
    exact propext ⟨fun he => Classical.byContradiction (fun hn => hz ⟨he,hn⟩),fun hp => hp.1⟩
  change Tendsto (fun n => ∫ z in D n, f z) atTop (𝓝 (∫ z in ⋃ n, D n, f z)) at h
  rw [hU,he] at h
  exact h

private def otherSurfaceSlot (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem lateral_face_exact_sample_box (A B : RankForm) (lo hi : Z2)
    (δ r : ℝ) (i : Fin 2) (top : Bool) :
    polarOrientedFace A B lo hi δ r (tangentSlot i) top =
      ∫ z in sideSampleBox (lo (otherSurfaceSlot i)) (hi (otherSurfaceSlot i)) δ r,
        polarOrientedIntegrand A B (tangentSlot i) (if top then hi i else lo i) z := by
  have hl : (polarLo lo δ ∘ (tangentSlot i).succAbove) = ![lo (otherSurfaceSlot i),δ,-Real.pi] := by
    fin_cases i <;> funext j <;> fin_cases j <;> rfl
  have hu : (polarHi hi r ∘ (tangentSlot i).succAbove) = ![hi (otherSurfaceSlot i),r,Real.pi] := by
    fin_cases i <;> funext j <;> fin_cases j <;> rfl
  unfold polarOrientedFace sideSampleBox
  rw [hl,hu]
  fin_cases i <;> cases top <;> rfl

private theorem physical_slot_continuous (i : Fin 4) (t : ℝ) :
    Continuous (polarPhysicalSlot i t) := by
  apply bulkCoord₄.symm.continuous.comp
  apply continuous_pi
  intro j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simpa only [Fin.insertNth_apply_same] using (continuous_const : Continuous fun _ : Z3 => t)
  · simpa only [Fin.insertNth_apply_succAbove] using (continuous_apply k : Continuous fun z : Z3 => z k)

private theorem actual_lateral_face_limits (V : Set N4) (hV : IsOpen V) (A B : RankForm)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) V ∧ ContDiffOn ℝ ∞ (B i) V)
    (lo hi : Z2) (r : ℝ) (hle : lo ≤ hi) (hr : 0 < r)
    (hMap : MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi 0 r) V)
    (i : Fin 2) (top : Bool) :
    Tendsto (fun n => polarOrientedFace A B lo hi (originalPhysicalDyadicRadius r n) r (tangentSlot i) top)
      atTop (𝓝 (polarOrientedFace A B lo hi 0 r (tangentSlot i) top)) := by
  let T := if top then hi i else lo i
  let E := sideSampleBox (lo (otherSurfaceSlot i)) (hi (otherSurfaceSlot i)) 0 r
  let O := polarEmbedding ⁻¹' V
  let U := polarPhysicalSlot (tangentSlot i) T
  let F := polarOrientedIntegrand A B (tangentSlot i) T
  have hO := hV.preimage polar_map_contDiff.continuous
  have hPull (j : Fin 4) : ContDiffOn ℝ ∞ (originalPolarPulled A j) O ∧
      ContDiffOn ℝ ∞ (originalPolarPulled B j) O :=
    ⟨polar_pull_smooth hV A (fun k => (hAB k).1) j,polar_pull_smooth hV B (fun k => (hAB k).2) j⟩
  have hSmooth := (signed_calculus O (originalPolarPulled A) (originalPolarPulled B) hO hPull).1 (tangentSlot i)
  have hMapU : MapsTo U E O := by
    intro z hz
    have hl : (polarLo lo 0 ∘ (tangentSlot i).succAbove) = ![lo (otherSurfaceSlot i),0,-Real.pi] := by
      fin_cases i <;> funext j <;> fin_cases j <;> rfl
    have hu : (polarHi hi r ∘ (tangentSlot i).succAbove) = ![hi (otherSurfaceSlot i),r,Real.pi] := by
      fin_cases i <;> funext j <;> fin_cases j <;> rfl
    have hz' : z ∈ Icc (polarLo lo 0 ∘ (tangentSlot i).succAbove) (polarHi hi r ∘ (tangentSlot i).succAbove) := by
      rw [hl,hu]; exact hz
    have hT : (if top then polarHi hi r (tangentSlot i) else polarLo lo 0 (tangentSlot i)) = T := by
      fin_cases i <;> cases top <;> rfl
    exact hMap ⟨_,hT ▸ polar_original_box_face_in_box lo hi 0 r hle hr.le (tangentSlot i) top z hz',rfl⟩
  have hg : ContinuousOn (fun z => (signedForm
      (form (originalPolarPulled A) (originalPolarPulled B) (U z)) (tangentSlot i)).re / (8*Real.pi^2)) E :=
    ((Complex.continuous_re.comp_continuousOn hSmooth.continuousOn).div_const _).comp
      (physical_slot_continuous _ _).continuousOn hMapU
  have hf : ContinuousOn F E := hg.congr
    (fun z hz => (pulled_face_matches_actual_polar_read hV hAB (tangentSlot i) T z (hMapU hz)).symm)
  have hInt : IntegrableOn F E (volume : Measure Z3) := hf.integrableOn_compact (show IsCompact E from isCompact_Icc)
  simp_rw [lateral_face_exact_sample_box]
  exact side_integrals_limit_at_actual_radial_zero (lo (otherSurfaceSlot i)) (hi (otherSurfaceSlot i)) r hr F hInt

open private punctured_annulus_is_diff punctured_tubes_mono punctured_annuli_exhaust_true_tube from
  KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoarseAnnuliKeepTheirActualNativeChernBulk

/-- On the original coarse rank-two pair and its same native positive reads,
the true annular boundary consists of the outward tube, the negative inner
tube and four lateral faces. Only the two copies of the angular seam cancel. -/
theorem the_same_polar_adapted_shell_has_its_actual_native_signed_stokes :
    ExpectedWholeB2781.{u} := by
  unfold ExpectedWholeB2781
  intro knot disk ν omega S hS C Ωb Ωr Fb Fr hFb hFr lo hi R A B
  let P := ASDGeometry.Complement S.completion
  let : MeasurableSpace P := borel P
  let f := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωb
  let r₀ := ASDConfiguration.kappaDensity S.bundle S.metricData.metric Ωr
  dsimp only
  intro hle hR hSource hAB hA hB hCover hf hr
  obtain ⟨hNative,_,_,hLine,hLineStokes⟩ :=
    the_same_physical_coarse_annuli_keep_their_actual_native_chern_bulk
      knot disk ν omega S hS C Ωb Ωr Fb Fr hFb hFr lo hi R A B
      hle hR hSource hAB hA hB hCover hf hr
  obtain ⟨_,_,_,_,hRates,_,_,_⟩ :=
    the_same_original_coarse_adapted_tube_has_its_actual_relative_boundary_decay
      knot disk S.completion C lo hi R A B hle hR hSource hAB hA hB
  obtain ⟨L,_,_,_,hInnerRate⟩ := hRates
  have hMap (r δ : ℝ) (hδ : 0 ≤ δ) (hrR : r ≤ R) :
      MapsTo polarEmbedding (bulkCoord₄.symm '' polarClosedBox lo hi δ r) C.chart.source :=
    (polar_box_maps_to_same_tube lo hi δ r hδ).mono_right
      ((coordinate_tubes_mono lo hi hrR).trans hSource)
  have hSigned (r δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ r) (hrR : r ≤ R) :
      (∫ x in actualPuncturedAnnulus C lo hi r δ, f x - r₀ x ∂S.measure) =
        orientedCoarseTubeFace A B lo hi r - orientedCoarseTubeFace A B lo hi δ +
          polarLateralSum A B lo hi δ r := by
    rw [(hNative r δ hδ hδr hrR).2,
      ← signed_polar_bulk_is_actual_coordinate_annulus _ C.chart.open_source A B hAB lo hi δ r
        hδ (hMap r δ hδ.le hrR),
      actual_cartesian_polar_balance _ C.chart.open_source A B hAB lo hi δ r hle hδr
        (hMap r δ hδ.le hrR)]
    obtain ⟨hOuter,hInner⟩ := actual_rho_faces_are_original A B lo hi δ r
    rw [Fin.sum_univ_four]
    simp only [hOuter,hInner,theta_seam_cancels A B lo hi δ r,sub_self,add_zero]
    unfold polarLateralSum
    rw [Fin.sum_univ_two]
    change _ = _ + ((polarOrientedFace A B lo hi δ r 0 true - polarOrientedFace A B lo hi δ r 0 false) +
      (polarOrientedFace A B lo hi δ r 1 true - polarOrientedFace A B lo hi δ r 1 false))
    ring
  refine ⟨polar_ordered_det,polar_axis_volume_zero lo hi,?_,?_,hLine,hLineStokes⟩
  · intro r δ hδ hδr hrR
    obtain ⟨hOut,hIn⟩ := actual_rho_faces_are_original A B lo hi δ r
    exact ⟨actual_parameter_cut_measurable lo hi δ r,two_parameter_faces_null lo hi δ r,
      polar_cut_is_injective lo hi δ r hδ,exact_polar_image_of_original_annulus lo hi δ r hδ,
      theta_seam_cancels A B lo hi δ r,hOut,hIn,hSigned r δ hδ hδr hrR⟩
  · intro r hrpos hrR
    have hSource_r := (coordinate_tubes_mono lo hi hrR).trans hSource
    have hLateral := actual_lateral_face_limits _ C.chart.open_source A B hAB lo hi r
      hle hrpos (hMap r 0 le_rfl hrR)
    refine ⟨hLateral,?_⟩
    let d := originalPhysicalDyadicRadius r
    let D : ℕ → Set P := fun n => actualPuncturedAnnulus C lo hi r (d n)
    have hd (n : ℕ) : 0 < d n := dyadic_positive r hrpos n
    have hdR (n : ℕ) : d n ≤ r := dyadic_below r hrpos.le n
    have hm : Monotone D := by
      intro n m hnm
      change actualPuncturedAnnulus C lo hi r (d n) ⊆ actualPuncturedAnnulus C lo hi r (d m)
      rw [punctured_annulus_is_diff C lo hi r _ (hdR n) hSource_r,
        punctured_annulus_is_diff C lo hi r _ (hdR m) hSource_r]
      exact fun x hx => ⟨hx.1,fun hx' =>
        hx.2 (punctured_tubes_mono C lo hi (dyadic_decreases r hrpos.le hnm) hx')⟩
    have hUnion : (⋃ n, D n) = actualPuncturedTube C lo hi r :=
      punctured_annuli_exhaust_true_tube C lo hi r hSource_r
    have hNativeLimit := tendsto_setIntegral_of_monotone
      (fun n => (hNative r (d n) (hd n) (hdR n) hrR).1) hm
      ((hf.sub hr).integrableOn (s := ⋃ n, D n))
    rw [hUnion] at hNativeLimit
    have hIN : Tendsto (fun n => orientedCoarseTubeFace A B lo hi (d n)) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n => L * d n) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (dyadic_to_zero r) (a := L)
      have ha (n : ℕ) : |orientedCoarseTubeFace A B lo hi (d n)| ≤ L * d n :=
        (hInnerRate (d n) (hd n) ((hdR n).trans hrR)).2.1
      apply tendsto_iff_norm_sub_tendsto_zero.2
      simp only [sub_zero,Real.norm_eq_abs]
      exact squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _))
        (Eventually.of_forall ha) hlim
    have hLat : Tendsto (fun n => polarLateralSum A B lo hi (d n) r) atTop
        (𝓝 (polarLateralSum A B lo hi 0 r)) := by
      unfold polarLateralSum
      simp only [Fin.sum_univ_two]
      exact ((hLateral 0 true).sub (hLateral 0 false)).add ((hLateral 1 true).sub (hLateral 1 false))
    have hBoundary : Tendsto (fun n => orientedCoarseTubeFace A B lo hi r -
        orientedCoarseTubeFace A B lo hi (d n) + polarLateralSum A B lo hi (d n) r)
        atTop (𝓝 (orientedCoarseTubeFace A B lo hi r + polarLateralSum A B lo hi 0 r)) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hIN
        (a := orientedCoarseTubeFace A B lo hi r)).add hLat
    have hSame : (fun n => ∫ x in D n, f x - r₀ x ∂S.measure) =
        (fun n => orientedCoarseTubeFace A B lo hi r -
          orientedCoarseTubeFace A B lo hi (d n) + polarLateralSum A B lo hi (d n) r) := by
      funext n
      exact hSigned r (d n) (hd n) (hdR n) hrR
    change Tendsto (fun n => ∫ x in D n, f x - r₀ x ∂S.measure) atTop
      (𝓝 (∫ x in actualPuncturedTube C lo hi r, f x - r₀ x ∂S.measure)) at hNativeLimit
    rw [hSame] at hNativeLimit
    exact tendsto_nhds_unique hNativeLimit hBoundary


end KnotHolonomy.ProofExecution20261113.OriginalPolarAdaptedShellHasItsActualNativeSignedStokes
