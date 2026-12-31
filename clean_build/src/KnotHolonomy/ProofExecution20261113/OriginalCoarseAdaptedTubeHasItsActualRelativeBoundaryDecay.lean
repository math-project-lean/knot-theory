import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
import KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression
import KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes
import KnotHolonomy.ProofExecution20261113.OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes

noncomputable section
open Set Filter MeasureTheory Matrix Manifold
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped ContDiff BigOperators InnerProductSpace Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev Z2 := Fin 2 → ℝ
abbrev Z3 := Fin 3 → ℝ
abbrev Z4 := Fin 4 → ℝ
abbrev K := Matrix (Fin 2) (Fin 2) ℂ
abbrev RankOneForm := Fin 4 → E4 → K

def sourceCoord₂ : E2 ≃L[ℝ] Z2 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

def bulkCoord₄ : E4 ≃L[ℝ] Z4 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def tangentSlot (i : Fin 2) : Fin 4 := ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩

/-- Literal ASDNormalConventions.axisCoordinates in the actual adapted chart.
ASDGeometry supplies the actual chart and ordered normal inclusion. -/
def originalAxisCoordinates (x : E2) : E4 :=
  x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 + x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1

def normalUnit (θ : ℝ) : E2 :=
  Real.cos θ • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
    Real.sin θ • EuclideanSpace.basisFun (Fin 2) ℝ 1

def normalPositiveAngular (r θ : ℝ) : E4 :=
  r • ASDGeometry.normalInclusion
    (-(Real.sin θ) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
       Real.cos θ • EuclideanSpace.basisFun (Fin 2) ℝ 1)

def faceBase (z : Z3) : E2 :=
  sourceCoord₂.symm ![z 0,z 1]

/-- The exact original normalDisk coordinate expression at its unit-circle
boundary, not the singular angle-multiplying chart at the center. -/
def tubeFaceCoord (r : ℝ) (z : Z3) : E4 :=
  originalAxisCoordinates (faceBase z) + r • ASDGeometry.normalInclusion (normalUnit (z 2))

def physicalTubeFace {K₀ : Representative} {d : ImmersedDisk K₀}
    (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G) (r : ℝ) (z : Z3) :
    Completion.Ambient d := C.chart (tubeFaceCoord r z)

def angularRectangle (lo hi : Z2) : Set Z3 :=
  Icc ![lo 0,lo 1,-Real.pi] ![hi 0,hi 1,Real.pi]

def tangentPart (z : Z4) : Z2 := ![z 0,z 1]

def closedCoordinateTube (lo hi : Z2) (r : ℝ) : Set Z4 :=
  {z | tangentPart z ∈ Icc lo hi ∧ ‖ASDGeometry.normalProjection (bulkCoord₄.symm z)‖ ≤ r}

def positiveNormalColumns (r θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -(r*Real.sin θ); Real.sin θ, r*Real.cos θ]

open private form form_basis form_value signed_calculus from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges
open private curvatureSquare curvature smoothSkew smoothMatrixProduct from
  KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression

def coarseChernDifference (A B : RankOneForm) (x : E4) : ℝ :=
  (curvatureSquare A x).re / (8*Real.pi^2) - (curvatureSquare B x).re / (8*Real.pi^2)

def tubeOutwardPullback (A B : RankOneForm) (r : ℝ) (z : Z3) : ℝ :=
  (form A B (tubeFaceCoord r z)
    (fun i => fderiv ℝ (tubeFaceCoord r) z (Pi.single i (1:ℝ)))).re / (8*Real.pi^2)

def orientedCoarseTubeFace (A B : RankOneForm) (lo hi : Z2) (r : ℝ) : ℝ :=
  ∫ z in angularRectangle lo hi, tubeOutwardPullback A B r z ∂(volume : Measure Z3)

def removedCoarseBulk (A B : RankOneForm) (lo hi : Z2) (r : ℝ) : ℝ :=
  ∫ z in closedCoordinateTube lo hi r, coarseChernDifference A B (bulkCoord₄.symm z)

def remainingCoarseBulk (A B : RankOneForm) (lo hi : Z2) (R r : ℝ) : ℝ :=
  ∫ z in closedCoordinateTube lo hi R \ closedCoordinateTube lo hi r,
    coarseChernDifference A B (bulkCoord₄.symm z)

/-- The two tangential entries only, in the chosen ordered first-line frame. -/
def actualOrderedTangentLine (A : RankOneForm) (i : Fin 2) (x : E2) : ℂ :=
  A (tangentSlot i) (originalAxisCoordinates x) 0 0

def ActualTangentDiagonal (A : RankOneForm) (O : Set E4) : Prop :=
  ∀ x : E2, originalAxisCoordinates x ∈ O → ∀ i : Fin 2,
    A (tangentSlot i) (originalAxisCoordinates x) 0 1 = 0 ∧
    A (tangentSlot i) (originalAxisCoordinates x) 1 0 = 0

open private firstChern from
  KnotHolonomy.ProofExecution20261113.OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes

def actualLineCurvature (a : Fin 2 → E2 → ℂ) (x : E2) : ℂ :=
  fderiv ℝ (a 1) x (EuclideanSpace.single 0 1) -
    fderiv ℝ (a 0) x (EuclideanSpace.single 1 1)

def actualLineOutwardFlux (a b : Fin 2 → E2 → ℂ) (i : Fin 2) (x : E2) : ℝ :=
  (![firstChern (a 1 x - b 1 x), -firstChern (a 0 x - b 0 x)] : Fin 2 → ℝ) i

def actualLineBulk (A B : RankOneForm) (lo hi : Z2) : ℝ :=
  ∫ z in Icc lo hi,
    firstChern (actualLineCurvature (actualOrderedTangentLine A) (sourceCoord₂.symm z)) -
      firstChern (actualLineCurvature (actualOrderedTangentLine B) (sourceCoord₂.symm z))

def actualLineFace (A B : RankOneForm) (lo hi : Z2) (i : Fin 2) (t : Bool) : ℝ :=
  ∫ z in Icc (lo ∘ i.succAbove) (hi ∘ i.succAbove),
    actualLineOutwardFlux (actualOrderedTangentLine A) (actualOrderedTangentLine B) i
      (sourceCoord₂.symm (i.insertNth (if t then hi i else lo i) z))

def ExpectedWholeB2774 : Prop :=
  ∀ (K₀ : Representative) (d : ImmersedDisk K₀) (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2) (R : ℝ) (A B : RankOneForm),
    lo ≤ hi → 0 < R →
    bulkCoord₄.symm '' closedCoordinateTube lo hi R ⊆ C.chart.source →
    (∀ i : Fin 4, ContDiffOn ℝ ∞ (A i) C.chart.source ∧ ContDiffOn ℝ ∞ (B i) C.chart.source) →
    ActualTangentDiagonal A C.chart.source → ActualTangentDiagonal B C.chart.source →
    let Oaxis : Set E2 := originalAxisCoordinates ⁻¹' C.chart.source
    (∀ u ∈ Icc lo hi, C.chart (originalAxisCoordinates (sourceCoord₂.symm u)) ∈ range (Completion.surfaceMap d)) ∧
    (∀ r : ℝ, 0 < r → r ≤ R →
      (∀ z ∈ angularRectangle lo hi,
        tubeFaceCoord r z ∈ C.chart.source ∧
        physicalTubeFace G C r z ∉ range (Completion.surfaceMap d)) ∧
      physicalTubeFace G C r '' angularRectangle lo hi =
        {p | ∃ u ∈ Icc lo hi, ∃ w : E2, ‖w‖ = 1 ∧
          p = C.chart (originalAxisCoordinates (sourceCoord₂.symm u) + r • ASDGeometry.normalInclusion w)}) ∧
    (∀ r θ, (positiveNormalColumns r θ).det = r) ∧
    (∀ r z, fderiv ℝ (tubeFaceCoord r) z (Pi.single 0 (1:ℝ)) = EuclideanSpace.single 0 1 ∧
      fderiv ℝ (tubeFaceCoord r) z (Pi.single 1 (1:ℝ)) = EuclideanSpace.single 1 1 ∧
      fderiv ℝ (tubeFaceCoord r) z (Pi.single 2 (1:ℝ)) = normalPositiveAngular r (z 2)) ∧
    (∃ C₃ C₄ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      IntegrableOn (tubeOutwardPullback A B r) (angularRectangle lo hi) (volume : Measure Z3) ∧
      |orientedCoarseTubeFace A B lo hi r| ≤ C₃*r ∧
      |(-orientedCoarseTubeFace A B lo hi r)| ≤ C₃*r ∧
      IntegrableOn (fun z => coarseChernDifference A B (bulkCoord₄.symm z))
        (closedCoordinateTube lo hi r) (volume : Measure Z4) ∧
      removedCoarseBulk A B lo hi R = remainingCoarseBulk A B lo hi R r + removedCoarseBulk A B lo hi r ∧
      |removedCoarseBulk A B lo hi r| ≤ C₄*r^2 ∧
      |remainingCoarseBulk A B lo hi R r - removedCoarseBulk A B lo hi R| ≤ C₄*r^2) ∧
    (∀ x ∈ Oaxis,
      actualLineCurvature (actualOrderedTangentLine A) x = curvature A 0 1 (originalAxisCoordinates x) 0 0 ∧
      actualLineCurvature (actualOrderedTangentLine B) x = curvature B 0 1 (originalAxisCoordinates x) 0 0) ∧
    OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes.ActualOrderedLineBoxRead Oaxis
      (actualLineBulk A B lo hi) (actualLineFace A B lo hi) ∧
    actualLineBulk A B lo hi = ∑ i : Fin 2, (actualLineFace A B lo hi i true - actualLineFace A B lo hi i false)

private theorem positive_normal_columns_det (r θ : ℝ) :
    (positiveNormalColumns r θ).det = r := by
  rw [positiveNormalColumns, Matrix.det_fin_two]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  nlinarith only [Real.sin_sq_add_cos_sq θ,
    congrArg (fun z : ℝ => r*z) (Real.sin_sq_add_cos_sq θ)]

private abbrev b4 (i : Fin 4) : E4 := EuclideanSpace.single i 1
private abbrev b2 (i : Fin 2) : E2 := EuclideanSpace.single i 1
private abbrev q₂ (i : Fin 2) : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private abbrev q₄ (i : Fin 4) : E4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
private abbrev q₃ (i : Fin 3) : Z3 →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def axisLinear : E2 →L[ℝ] E4 :=
  (q₂ 0).smulRight (b4 0) + (q₂ 1).smulRight (b4 1)

private def faceLinear : Z3 →L[ℝ] E4 :=
  (q₃ 0).smulRight (b4 0) + (q₃ 1).smulRight (b4 1)

private theorem axis_eq (x : E2) : originalAxisCoordinates x = axisLinear x := by
  simp [originalAxisCoordinates, axisLinear, EuclideanSpace.basisFun_apply]

private theorem normal_proj_eq (x : E4) :
    ASDGeometry.normalProjection x = x 2 • b2 0 + x 3 • b2 1 := by
  simp [ASDGeometry.normalProjection, innerSL_apply_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem normal_incl_eq (x : E2) :
    ASDGeometry.normalInclusion x = x 0 • b4 2 + x 1 • b4 3 := by
  simp [ASDGeometry.normalInclusion, innerSL_apply_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem model2_expand (x : E2) : x 0 • b2 0 + x 1 • b2 1 = x := by
  ext j
  fin_cases j <;> simp

private theorem norm_model2 (x : E2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem normal_unit_slots (θ : ℝ) :
    normalUnit θ 0 = Real.cos θ ∧ normalUnit θ 1 = Real.sin θ := by
  constructor <;> simp [normalUnit, EuclideanSpace.basisFun_apply]

private theorem norm_normal_unit (θ : ℝ) : ‖normalUnit θ‖ = 1 := by
  have h := norm_model2 (normalUnit θ)
  rw [(normal_unit_slots θ).1,(normal_unit_slots θ).2,add_comm,Real.sin_sq_add_cos_sq] at h
  nlinarith [norm_nonneg (normalUnit θ)]

private theorem unit_model2_actual_angle (w : E2) (hw : ‖w‖ = 1) :
    ∃ θ ∈ Icc (-Real.pi) Real.pi, normalUnit θ = w := by
  let z : ℂ := (w 0 : ℂ) + (w 1 : ℂ) * Complex.I
  have hr : z.re = w 0 := by simp [z,Complex.add_re,Complex.mul_re]
  have hi : z.im = w 1 := by simp [z,Complex.add_im,Complex.mul_im]
  have hn2 : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply,hr,hi]
    have h := norm_model2 w
    rw [hw] at h
    nlinarith
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  rw [hn, Complex.ofReal_one,one_mul,Complex.exp_mul_I] at hpolar
  ext j
  fin_cases j
  · have h := congrArg Complex.re hpolar
    simpa [← Complex.ofReal_cos,hr,Complex.add_re,Complex.mul_re,(normal_unit_slots _).1] using h
  · have h := congrArg Complex.im hpolar
    simpa [← Complex.ofReal_sin,hi,Complex.add_im,Complex.mul_im,(normal_unit_slots _).2] using h

private theorem actual_slot_coord (x : E2) (n : E2) :
    let y := originalAxisCoordinates x + ASDGeometry.normalInclusion n
    y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = n 0 ∧ y 3 = n 1 := by
  simp [axis_eq,axisLinear,normal_incl_eq]

private theorem actual_proj_axis_plus_normal (x n : E2) :
    ASDGeometry.normalProjection (originalAxisCoordinates x + ASDGeometry.normalInclusion n) = n := by
  rw [normal_proj_eq,(actual_slot_coord x n).2.2.1,(actual_slot_coord x n).2.2.2, model2_expand]

private theorem face_coord_formula (r : ℝ) (z : Z3) :
    tubeFaceCoord r z = faceLinear z +
      (r*Real.cos (z 2)) • b4 2 + (r*Real.sin (z 2)) • b4 3 := by
  rw [tubeFaceCoord, axis_eq, normal_incl_eq, (normal_unit_slots _).1, (normal_unit_slots _).2]
  have h : axisLinear (faceBase z) = faceLinear z := by
    simp [axisLinear,faceBase,faceLinear,sourceCoord₂]
  rw [h,smul_add,smul_smul,smul_smul]
  abel

private theorem tube_columns (r : ℝ) (z : Z3) :
    fderiv ℝ (tubeFaceCoord r) z (Pi.single 0 (1:ℝ)) = b4 0 ∧
    fderiv ℝ (tubeFaceCoord r) z (Pi.single 1 (1:ℝ)) = b4 1 ∧
    fderiv ℝ (tubeFaceCoord r) z (Pi.single 2 (1:ℝ)) = normalPositiveAngular r (z 2) := by
  have hC := ((Real.hasDerivAt_cos (z 2)).hasFDerivAt.comp z (q₃ 2).hasFDerivAt).const_mul r
  have hS := ((Real.hasDerivAt_sin (z 2)).hasFDerivAt.comp z (q₃ 2).hasFDerivAt).const_mul r
  have h := ((faceLinear.hasFDerivAt.add (hC.smul_const (b4 2))).add
    (hS.smul_const (b4 3)))
  have h' := h.congr_of_eventuallyEq
    (show tubeFaceCoord r =ᶠ[𝓝 z] _ from Filter.Eventually.of_forall (face_coord_formula r))
  rw [h'.fderiv]
  simp [faceLinear,normalPositiveAngular,normal_incl_eq,
    EuclideanSpace.basisFun_apply,smul_add,smul_smul]

private theorem actual_points_in_closed_tube (lo hi : Z2) (R : ℝ) {u : Z2}
    (hu : u ∈ Icc lo hi) (n : E2) (hn : ‖n‖ ≤ R) :
    bulkCoord₄ (originalAxisCoordinates (sourceCoord₂.symm u) + ASDGeometry.normalInclusion n) ∈
      closedCoordinateTube lo hi R := by
  change _ ∈ Icc lo hi ∧ _
  rw [ContinuousLinearEquiv.symm_apply_apply, actual_proj_axis_plus_normal]
  refine ⟨?_,hn⟩
  have hh := actual_slot_coord (sourceCoord₂.symm u) n
  have he : tangentPart (bulkCoord₄ (originalAxisCoordinates (sourceCoord₂.symm u) + ASDGeometry.normalInclusion n)) = u := by
    funext j
    fin_cases j
    · exact hh.1
    · exact hh.2.1
  rwa [he]

private theorem face_rectangle_coord_iff (lo hi : Z2) (z : Z3) :
    z ∈ angularRectangle lo hi ↔
      (![z 0,z 1] : Z2) ∈ Icc lo hi ∧ z 2 ∈ Icc (-Real.pi) Real.pi := by
  change _ ∧ _ ↔ (_ ∧ _) ∧ (_ ∧ _)
  simp only [Pi.le_def]
  simp [Fin.forall_fin_succ, and_assoc, and_left_comm, and_comm]
  tauto

private theorem actual_physical_geometry {K₀ : Representative} {d : ImmersedDisk K₀}
    (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G) (lo hi : Z2)
    (R : ℝ) (hR : 0 < R)
    (hsource : bulkCoord₄.symm '' closedCoordinateTube lo hi R ⊆ C.chart.source) :
    (∀ u ∈ Icc lo hi, C.chart (originalAxisCoordinates (sourceCoord₂.symm u)) ∈ range (Completion.surfaceMap d)) ∧
    (∀ r : ℝ, 0 < r → r ≤ R →
      (∀ z ∈ angularRectangle lo hi, tubeFaceCoord r z ∈ C.chart.source ∧
        physicalTubeFace G C r z ∉ range (Completion.surfaceMap d)) ∧
      physicalTubeFace G C r '' angularRectangle lo hi =
        {p | ∃ u ∈ Icc lo hi, ∃ w : E2, ‖w‖ = 1 ∧
          p = C.chart (originalAxisCoordinates (sourceCoord₂.symm u) + r • ASDGeometry.normalInclusion w)}) := by
  have hpt (u : Z2) (hu : u ∈ Icc lo hi) (n : E2) (hn : ‖n‖ ≤ R) :
      originalAxisCoordinates (sourceCoord₂.symm u) + ASDGeometry.normalInclusion n ∈ C.chart.source :=
    hsource ⟨_,actual_points_in_closed_tube lo hi R hu n hn,bulkCoord₄.symm_apply_apply _⟩
  refine ⟨?_,?_⟩
  · intro u hu
    have hx := hpt u hu 0 (by simpa using hR.le)
    simp only [map_zero,add_zero] at hx
    have hh := actual_slot_coord (sourceCoord₂.symm u) 0
    simp only [map_zero,add_zero] at hh
    exact (C.surface_iff _ hx).2 ⟨hh.2.2.1,hh.2.2.2⟩
  · intro r hr hrr
    have hn (z : Z3) : ‖r • normalUnit (z 2)‖ = r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_normal_unit,mul_one]
    refine ⟨?_,?_⟩
    · intro z hz
      have hz2 := ((face_rectangle_coord_iff lo hi z).1 hz).1
      have hx := hpt _ hz2 (r • normalUnit (z 2)) ((hn z).le.trans hrr)
      rw [map_smul] at hx
      change tubeFaceCoord r z ∈ C.chart.source at hx
      refine ⟨hx,fun hmem => ?_⟩
      have hh := (C.surface_iff _ hx).1 hmem
      have hval : ASDGeometry.normalProjection (tubeFaceCoord r z) = r • normalUnit (z 2) := by
        rw [tubeFaceCoord,← map_smul,actual_proj_axis_plus_normal]
      have hz0 : ASDGeometry.normalProjection (tubeFaceCoord r z) = 0 := by
        rw [normal_proj_eq,hh.1,hh.2,zero_smul,zero_smul,add_zero]
      have hzero : ‖r • normalUnit (z 2)‖ = 0 := by rw [← hval,hz0,norm_zero]
      exact (ne_of_gt hr) ((hn z).symm.trans hzero)
    · ext p
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨![z 0,z 1],((face_rectangle_coord_iff lo hi z).1 hz).1,normalUnit (z 2),norm_normal_unit _,rfl⟩
      · rintro ⟨u,hu,w,hw,rfl⟩
        obtain ⟨θ,hθ,rfl⟩ := unit_model2_actual_angle w hw
        refine ⟨![u 0,u 1,θ],(face_rectangle_coord_iff lo hi _).2 ⟨?_,?_⟩,?_⟩
        · simpa [show ![u 0,u 1] = u by funext j; fin_cases j <;> rfl] using hu
        · exact hθ
        · simp [physicalTubeFace,tubeFaceCoord,faceBase,
            show ![u 0,u 1] = u by funext j; fin_cases j <;> rfl]

open private skewDerivative dir basisVec matrixTraceCLM from
  KnotHolonomy.ProofExecution20261113.OriginalTwoConnectionsHaveTheirRelativeCurvatureTransgression

private def firstLineLinear : K →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) 0)

private theorem axisLinear_basis (i : Fin 2) : axisLinear (b2 i) = b4 (tangentSlot i) := by
  fin_cases i <;> simp [axisLinear,tangentSlot]

private theorem ordered_axis_line_smooth {O : Set E4} {A : RankOneForm}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (i : Fin 2) :
    ContDiffOn ℝ ∞ (actualOrderedTangentLine A i) (originalAxisCoordinates ⁻¹' O) := by
  change ContDiffOn ℝ ∞ (firstLineLinear ∘ A (tangentSlot i) ∘ originalAxisCoordinates)
    (originalAxisCoordinates ⁻¹' O)
  have he : originalAxisCoordinates = axisLinear := funext axis_eq
  rw [he]
  apply firstLineLinear.contDiff.comp_contDiffOn
  exact (hA (tangentSlot i)).comp axisLinear.contDiff.contDiffOn (fun x hx => hx)

private theorem ordered_axis_line_direction {O : Set E4} (hO : IsOpen O) {A : RankOneForm}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (x : E2) (hx : originalAxisCoordinates x ∈ O)
    (i j : Fin 2) :
    fderiv ℝ (actualOrderedTangentLine A j) x (b2 i) =
      fderiv ℝ (A (tangentSlot j)) (originalAxisCoordinates x) (b4 (tangentSlot i)) 0 0 := by
  have he : originalAxisCoordinates = axisLinear := funext axis_eq
  have hdiff := ((hA (tangentSlot j) _ hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have haxis : HasFDerivAt originalAxisCoordinates axisLinear x := by
    rw [he]
    exact axisLinear.hasFDerivAt
  have h := (firstLineLinear.hasFDerivAt.comp x
    (hdiff.hasFDerivAt.comp x haxis)).fderiv
  change fderiv ℝ (actualOrderedTangentLine A j) x = _ at h
  rw [h]
  change firstLineLinear ((fderiv ℝ (A (tangentSlot j)) (originalAxisCoordinates x)) (axisLinear (b2 i))) = _
  rw [axisLinear_basis]
  rfl

private theorem axis_curvature_is_original_firstLine {O : Set E4} (hO : IsOpen O)
    {A : RankOneForm} (hA : ∀ i, ContDiffOn ℝ ∞ (A i) O) (hDiag : ActualTangentDiagonal A O)
    (x : E2) (hx : originalAxisCoordinates x ∈ O) :
    actualLineCurvature (actualOrderedTangentLine A) x = curvature A 0 1 (originalAxisCoordinates x) 0 0 := by
  unfold actualLineCurvature
  rw [ordered_axis_line_direction hO hA x hx 0 1,ordered_axis_line_direction hO hA x hx 1 0]
  let z := originalAxisCoordinates x
  have hA0 := hDiag x hx 0
  have hA1 := hDiag x hx 1
  change A 0 z 0 1 = 0 ∧ A 0 z 1 0 = 0 at hA0
  change A 1 z 0 1 = 0 ∧ A 1 z 1 0 = 0 at hA1
  change _ - _ = firstLineLinear
    (fderiv ℝ (A 1) z (b4 0) - fderiv ℝ (A 0) z (b4 1) + A 0 z * A 1 z - A 1 z * A 0 z)
  simp only [map_sub,map_add]
  change _ - _ = _ - _ + (A 0 z * A 1 z) 0 0 - (A 1 z * A 0 z) 0 0
  rw [Matrix.mul_apply,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_two,hA0.1,hA1.1,zero_mul,zero_mul,
    add_zero,add_zero,mul_comm (A 0 z 0 0) (A 1 z 0 0),add_sub_cancel_right]
  rfl

private theorem same_ordered_axis_box {O : Set E4} (hO : IsOpen O) (lo hi : Z2)
    (hle : lo ≤ hi) {A B : RankOneForm}
    (h : ∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O)
    (hbox : ∀ u ∈ Icc lo hi, originalAxisCoordinates (sourceCoord₂.symm u) ∈ O) :
    let Oaxis := originalAxisCoordinates ⁻¹' O
    OriginalPhysicalAtlasCutBoxesSupplyTheirActualRelativeStokes.ActualOrderedLineBoxRead Oaxis
      (actualLineBulk A B lo hi) (actualLineFace A B lo hi) ∧
    actualLineBulk A B lo hi = ∑ i : Fin 2, (actualLineFace A B lo hi i true - actualLineFace A B lo hi i false) := by
  let Oaxis := originalAxisCoordinates ⁻¹' O
  have hOpen : IsOpen Oaxis := by
    have hc : Continuous originalAxisCoordinates := by rw [show originalAxisCoordinates = axisLinear from funext axis_eq]; exact axisLinear.continuous
    exact hO.preimage hc
  have hs : ∀ i, ContDiffOn ℝ ∞ (actualOrderedTangentLine A i) Oaxis ∧
      ContDiffOn ℝ ∞ (actualOrderedTangentLine B i) Oaxis := fun i =>
    ⟨ordered_axis_line_smooth (fun j => (h j).1) i,ordered_axis_line_smooth (fun j => (h j).2) i⟩
  have hb : sourceCoord₂.symm '' Icc lo hi ⊆ Oaxis := by
    rintro _ ⟨u,hu,rfl⟩
    exact hbox u hu
  refine ⟨⟨actualOrderedTangentLine A,actualOrderedTangentLine B,lo,hi,hs,hle,hb,rfl,?_⟩,?_⟩
  · intro i t
    rfl
  · exact (OriginalOrderedAxisLineSuppliesItsActualOrientedBoxStokes.the_same_ordered_axis_line_supplies_its_actual_oriented_box_stokes
      Oaxis (actualOrderedTangentLine A) (actualOrderedTangentLine B) hOpen hs).2 lo hi hle hb |>.1

open private signedForm from
  KnotHolonomy.ProofExecution20261113.OriginalRelativeThreeFormIsNaturalForActualChartChanges

private def box4 (lo hi : Z2) (r : ℝ) : Set Z4 :=
  Icc ![lo 0,lo 1,-r,-r] ![hi 0,hi 1,r,r]

private theorem closed_tube_isClosed (lo hi : Z2) (r : ℝ) :
    IsClosed (closedCoordinateTube lo hi r) := by
  have ht : Continuous tangentPart := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  exact (isClosed_Icc.preimage ht).inter
    (isClosed_le (ASDGeometry.normalProjection.continuous.comp bulkCoord₄.symm.continuous).norm continuous_const)

private theorem norm_coord_bound (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have h : ⟪b2 i,x⟫_ℝ = x i := by simp [EuclideanSpace.inner_single_left]
  rw [← h]
  exact (abs_real_inner_le_norm _ _).trans (by simp)

private theorem closed_tube_subset_box (lo hi : Z2) (r : ℝ) :
    closedCoordinateTube lo hi r ⊆ box4 lo hi r := by
  intro z hz
  obtain ⟨ht,hn⟩ := hz
  let x := ASDGeometry.normalProjection (bulkCoord₄.symm z)
  have x0 : x 0 = z 2 := by
    simp [x,normal_proj_eq,bulkCoord₄]
  have x1 : x 1 = z 3 := by
    simp [x,normal_proj_eq,bulkCoord₄]
  have h2 : |z 2| ≤ r := by rw [← x0]; exact (norm_coord_bound x 0).trans hn
  have h3 : |z 3| ≤ r := by rw [← x1]; exact (norm_coord_bound x 1).trans hn
  refine ⟨?_,?_⟩ <;> intro j <;> fin_cases j
  · exact ht.1 0
  · exact ht.1 1
  · exact (abs_le.mp h2).1
  · exact (abs_le.mp h3).1
  · exact ht.2 0
  · exact ht.2 1
  · exact (abs_le.mp h2).2
  · exact (abs_le.mp h3).2

private theorem closed_tube_isCompact (lo hi : Z2) (r : ℝ) :
    IsCompact (closedCoordinateTube lo hi r) :=
  (isCompact_Icc : IsCompact (box4 lo hi r)).of_isClosed_subset
    (closed_tube_isClosed lo hi r) (closed_tube_subset_box lo hi r)

private theorem tube_volume_bound (lo hi : Z2) (hle : lo ≤ hi) (r : ℝ) (hr : 0 ≤ r) :
    (volume : Measure Z4).real (closedCoordinateTube lo hi r) ≤
      4*(hi 0-lo 0)*(hi 1-lo 1)*r^2 := by
  let l : Z4 := ![lo 0,lo 1,-r,-r]
  let u : Z4 := ![hi 0,hi 1,r,r]
  have hlu : l ≤ u := by
    intro i
    fin_cases i
    · exact hle 0
    · exact hle 1
    · exact neg_le_self hr
    · exact neg_le_self hr
  have hM := ENNReal.toReal_mono
    ((isCompact_Icc : IsCompact (Icc l u)).measure_lt_top (μ := (volume : Measure Z4))).ne
    (measure_mono (closed_tube_subset_box lo hi r))
  change (volume : Measure Z4).real _ ≤ (volume (Icc l u)).toReal at hM
  rw [Real.volume_Icc_pi_toReal hlu] at hM
  refine hM.trans_eq ?_
  simp [l,u,Fin.prod_univ_succ]
  ring

private theorem coordinate_integral_bound {X : Type} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ]
    {U : Set X} (hU : IsCompact U) {f : X → ℝ} {a : ℝ} (ha : ∀ x ∈ U, |f x| ≤ a) :
    |∫ x in U, f x ∂μ| ≤ a * μ.real U := by
  let : IsFiniteMeasure (μ.restrict U) := ⟨by simpa [Measure.restrict_apply_univ] using hU.measure_lt_top (μ := μ)⟩
  have h : ∀ᵐ x ∂μ.restrict U, ‖f x‖ ≤ a :=
    (ae_restrict_mem hU.measurableSet).mono (fun x hx => by simpa only [Real.norm_eq_abs] using ha x hx)
  simpa only [Real.norm_eq_abs, measureReal_restrict_apply_univ] using norm_integral_le_of_norm_le_const h

private theorem coarse_difference_continuous {O : Set E4} (hO : IsOpen O) {A B : RankOneForm}
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) :
    ContinuousOn (coarseChernDifference A B) O := by
  have hc (T : RankOneForm) (hT : ∀ i, ContDiffOn ℝ ∞ (T i) O) (i j : Fin 4) :
      ContDiffOn ℝ ∞ (curvature T i j) O :=
    ((smoothSkew hO hT i j).add (smoothMatrixProduct (hT i) (hT j))).sub
      (smoothMatrixProduct (hT j) (hT i))
  have hs (T : RankOneForm) (hT : ∀ i, ContDiffOn ℝ ∞ (T i) O) :
      ContDiffOn ℝ ∞ (curvatureSquare T) O := by
    have hb := ((smoothMatrixProduct (hc T hT 0 1) (hc T hT 2 3)).sub
      (smoothMatrixProduct (hc T hT 0 2) (hc T hT 1 3))).add
      (smoothMatrixProduct (hc T hT 0 3) (hc T hT 1 2))
    exact contDiffOn_const.mul (matrixTraceCLM.contDiff.comp_contDiffOn hb)
  exact ((Complex.continuous_re.comp_continuousOn (hs A (fun i => (hAB i).1)).continuousOn).div_const _).sub
    ((Complex.continuous_re.comp_continuousOn (hs B (fun i => (hAB i).2)).continuousOn).div_const _)

private def normalizedT (A B : RankOneForm) (j : Fin 4) (x : E4) : ℝ :=
  (form A B x ![b4 0,b4 1,b4 j]).re / (8*Real.pi^2)

private theorem normalizedT_continuous {O : Set E4} (hO : IsOpen O) {A B : RankOneForm}
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O) :
    ContinuousOn (normalizedT A B 2) O ∧ ContinuousOn (normalizedT A B 3) O := by
  have hs := (signed_calculus O A B hO hAB).1
  have h2 : ContDiffOn ℝ ∞ (fun x => form A B x ![b4 0,b4 1,b4 2]) O := by
    simpa [signedForm] using (hs 3).neg
  have h3 : ContDiffOn ℝ ∞ (fun x => form A B x ![b4 0,b4 1,b4 3]) O := by
    simpa [signedForm] using hs 2
  exact ⟨(Complex.continuous_re.comp_continuousOn h2.continuousOn).div_const _,
    (Complex.continuous_re.comp_continuousOn h3.continuousOn).div_const _⟩

private theorem tube_actual_pullback_formula (A B : RankOneForm) (r : ℝ) (z : Z3) :
    tubeOutwardPullback A B r z =
      (-(r * Real.sin (z 2))) * normalizedT A B 2 (tubeFaceCoord r z) +
      (r * Real.cos (z 2)) * normalizedT A B 3 (tubeFaceCoord r z) := by
  let x := tubeFaceCoord r z
  let T := (form A B x).toAlternatingMap
  have ha := tube_columns r z
  have hc : (fun i : Fin 3 => fderiv ℝ (tubeFaceCoord r) z (Pi.single i (1:ℝ))) =
      ![b4 0,b4 1,normalPositiveAngular r (z 2)] := by
    funext j
    fin_cases j
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2
  have hn : normalPositiveAngular r (z 2) =
      (-(r*Real.sin (z 2))) • b4 2 + (r*Real.cos (z 2)) • b4 3 := by
    simp [normalPositiveAngular,normal_incl_eq,EuclideanSpace.basisFun_apply,
      smul_add,smul_smul]
  let v : Fin 3 → E4 := ![b4 0,b4 1,0]
  have hu (w : E4) : ![b4 0,b4 1,w] = Function.update v 2 w := by
    funext i
    fin_cases i <;> simp [v,Function.update]
  unfold tubeOutwardPullback normalizedT
  rw [hc,hn,hu _,hu (b4 2),hu (b4 3)]
  change (T (Function.update v 2 (_ • b4 2 + _ • b4 3))).re / _ = _
  rw [AlternatingMap.map_update_add,AlternatingMap.map_update_smul,AlternatingMap.map_update_smul]
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,mul_div_assoc,add_div]
  rfl

private theorem tube_coord_continuous (r : ℝ) : Continuous (tubeFaceCoord r) := by
  rw [show tubeFaceCoord r = _ from funext (face_coord_formula r)]
  exact (faceLinear.continuous.add ((continuous_const.mul (Real.continuous_cos.comp (continuous_apply 2))).smul
    continuous_const)).add ((continuous_const.mul (Real.continuous_sin.comp (continuous_apply 2))).smul continuous_const)

private theorem original_coarse_rates {O : Set E4} (hO : IsOpen O) (A B : RankOneForm)
    (hAB : ∀ i, ContDiffOn ℝ ∞ (A i) O ∧ ContDiffOn ℝ ∞ (B i) O)
    (lo hi : Z2) (hle : lo ≤ hi) (R : ℝ)
    (hsource : bulkCoord₄.symm '' closedCoordinateTube lo hi R ⊆ O) :
    ∃ C₃ C₄ : ℝ, 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ ∀ r : ℝ, 0 < r → r ≤ R →
      IntegrableOn (tubeOutwardPullback A B r) (angularRectangle lo hi) (volume : Measure Z3) ∧
      |orientedCoarseTubeFace A B lo hi r| ≤ C₃*r ∧
      |(-orientedCoarseTubeFace A B lo hi r)| ≤ C₃*r ∧
      IntegrableOn (fun z => coarseChernDifference A B (bulkCoord₄.symm z))
        (closedCoordinateTube lo hi r) (volume : Measure Z4) ∧
      removedCoarseBulk A B lo hi R = remainingCoarseBulk A B lo hi R r + removedCoarseBulk A B lo hi r ∧
      |removedCoarseBulk A B lo hi r| ≤ C₄*r^2 ∧
      |remainingCoarseBulk A B lo hi R r - removedCoarseBulk A B lo hi R| ≤ C₄*r^2 := by
  let W := bulkCoord₄.symm '' closedCoordinateTube lo hi R
  let a := normalizedT A B 2
  let b := normalizedT A B 3
  let c := coarseChernDifference A B
  have hW : IsCompact W := (closed_tube_isCompact lo hi R).image bulkCoord₄.symm.continuous
  have hc := (coarse_difference_continuous hO hAB).mono hsource
  have hT := normalizedT_continuous hO hAB
  have ha := hT.1.mono hsource
  have hb := hT.2.mono hsource
  obtain ⟨M,hM⟩ := hW.bddAbove_image ((ha.abs.add hb.abs).add hc.abs)
  let K := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound (x : E4) (hx : x ∈ W) : |a x|+|b x| ≤ K ∧ |c x| ≤ K := by
    have hh : |a x|+|b x|+|c x| ≤ K := (hM ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    constructor <;> linarith only [hh,abs_nonneg (a x),abs_nonneg (b x),abs_nonneg (c x)]
  let U := angularRectangle lo hi
  have hU : IsCompact U := isCompact_Icc
  let L := (volume : Measure Z3).real U
  let R₀ := 4*(hi 0-lo 0)*(hi 1-lo 1)
  have hR₀ : 0 ≤ R₀ := by
    have h0 : 0 ≤ hi 0-lo 0 := sub_nonneg.mpr (hle 0)
    have h1 : 0 ≤ hi 1-lo 1 := sub_nonneg.mpr (hle 1)
    positivity
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  refine ⟨K*L,K*R₀,mul_nonneg hK hL,mul_nonneg hK hR₀,?_⟩
  intro r hr hrr
  have hmaps : MapsTo (tubeFaceCoord r) U W := by
    intro z hz
    let n : E2 := r • normalUnit (z 2)
    have hn : ‖n‖ ≤ R := by
      change ‖r • normalUnit (z 2)‖ ≤ R
      rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_normal_unit,mul_one]
    have hp : tubeFaceCoord r z =
        originalAxisCoordinates (sourceCoord₂.symm ![z 0,z 1]) + ASDGeometry.normalInclusion n := by
      simp [tubeFaceCoord,faceBase,n,map_smul]
    rw [hp]
    exact ⟨_,actual_points_in_closed_tube lo hi R ((face_rectangle_coord_iff lo hi z).1 hz).1 n hn,
      bulkCoord₄.symm_apply_apply _⟩
  have hpt : ContinuousOn (tubeOutwardPullback A B r) U := by
    rw [show tubeOutwardPullback A B r = _ from funext (tube_actual_pullback_formula A B r)]
    have hθ : Continuous (fun z : Z3 => z 2) := continuous_apply _
    have hsin := Real.continuous_sin.comp hθ
    have hcos := Real.continuous_cos.comp hθ
    exact (((continuous_const.mul hsin).neg.continuousOn).mul (ha.comp (tube_coord_continuous r).continuousOn hmaps)).add
      (((continuous_const.mul hcos).continuousOn).mul (hb.comp (tube_coord_continuous r).continuousOn hmaps))
  have ht (z : Z3) (hz : z ∈ U) : |tubeOutwardPullback A B r z| ≤ K*r := by
    rw [tube_actual_pullback_formula]
    let x := tubeFaceCoord r z
    calc
      _ ≤ |-(r*Real.sin (z 2)) * a x| + |(r*Real.cos (z 2)) * b x| := abs_add_le _ _
      _ = r * (|Real.sin (z 2)| * |a x| + |Real.cos (z 2)| * |b x|) := by
        rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_pos hr]
        ring
      _ ≤ r*(|a x| + |b x|) := mul_le_mul_of_nonneg_left
        (add_le_add ((mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq (one_mul _))
          ((mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (one_mul _))) hr.le
      _ ≤ K*r := (mul_le_mul_of_nonneg_left (hbound x (hmaps (show z ∈ U from hz))).1 hr.le).trans_eq (mul_comm _ _)
  have ht' : |orientedCoarseTubeFace A B lo hi r| ≤ K*L*r :=
    (coordinate_integral_bound volume hU ht).trans_eq (by dsimp [L]; ring)
  let D := closedCoordinateTube lo hi r
  let E := closedCoordinateTube lo hi R
  have htube : D ⊆ E := fun z hz => ⟨hz.1,hz.2.trans hrr⟩
  have hD : IsCompact D := closed_tube_isCompact lo hi r
  have hE : IsCompact E := closed_tube_isCompact lo hi R
  have hf : ContinuousOn (fun z => c (bulkCoord₄.symm z)) E :=
    hc.comp bulkCoord₄.symm.continuous.continuousOn (fun z hz => mem_image_of_mem _ hz)
  have hfi : IntegrableOn (fun z => c (bulkCoord₄.symm z)) E (volume : Measure Z4) :=
    hf.integrableOn_compact hE
  have hiD := hfi.mono_set htube
  have hsplit : removedCoarseBulk A B lo hi R =
      remainingCoarseBulk A B lo hi R r + removedCoarseBulk A B lo hi r := by
    change (∫ z in E, _) = (∫ z in E \ D, _) + (∫ z in D, _)
    have hUnion : (E \ D) ∪ D = E := by
      ext z
      constructor
      · rintro (hh | hh)
        · exact hh.1
        · exact htube hh
      · intro hz
        by_cases hz' : z ∈ D
        · exact Or.inr hz'
        · exact Or.inl ⟨hz,hz'⟩
    calc
      (∫ z in E, _) = ∫ z in (E \ D) ∪ D, _ := by rw [hUnion]
      _ = _ := setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => hx.2 hy) hD.measurableSet (hfi.mono_set sdiff_subset) hiD
  have hsmall : |removedCoarseBulk A B lo hi r| ≤ K*R₀*r^2 := calc
    _ ≤ K * (volume : Measure Z4).real D := coordinate_integral_bound volume hD
      (fun z hz => (hbound _ (mem_image_of_mem _ (htube hz))).2)
    _ ≤ K * (R₀*r^2) := mul_le_mul_of_nonneg_left (tube_volume_bound lo hi hle r hr.le) hK
    _ = _ := by ring
  refine ⟨hpt.integrableOn_compact hU,ht',by simpa only [abs_neg] using ht',hiD,hsplit,hsmall,?_⟩
  rw [show remainingCoarseBulk A B lo hi R r - removedCoarseBulk A B lo hi R =
    -removedCoarseBulk A B lo hi r by linarith only [hsplit],abs_neg]
  exact hsmall

/-- On this original smooth coarse chart only, the shrinking physical tube loses
its rank-two relative boundary and removed coordinate bulk, while the ordered
first line keeps its literal (iF/(2\pi)) Stokes read on the actual surface. -/
theorem the_same_original_coarse_adapted_tube_has_its_actual_relative_boundary_decay :
    ExpectedWholeB2774 := by
  unfold ExpectedWholeB2774
  intro K₀ d G C lo hi R A B hle hR hsource hAB hA hB
  dsimp only
  have hop : IsOpen C.chart.source := C.chart.open_source
  have hg := actual_physical_geometry G C lo hi R hR hsource
  have hAxis : ∀ u ∈ Icc lo hi, originalAxisCoordinates (sourceCoord₂.symm u) ∈ C.chart.source := by
    intro u hu
    have h := actual_points_in_closed_tube lo hi R hu (0:E2) (by simpa using hR.le)
    simpa only [map_zero,add_zero] using hsource ⟨_,h,bulkCoord₄.symm_apply_apply _⟩
  exact ⟨hg.1,hg.2,positive_normal_columns_det,tube_columns,
    original_coarse_rates hop A B hAB lo hi hle R hsource,
    fun x hx => ⟨axis_curvature_is_original_firstLine hop (fun i => (hAB i).1) hA x hx,
      axis_curvature_is_original_firstLine hop (fun i => (hAB i).2) hB x hx⟩,
    same_ordered_axis_box hop lo hi hle hAB hAxis⟩
end KnotHolonomy.ProofExecution20261113.OriginalCoarseAdaptedTubeHasItsActualRelativeBoundaryDecay
