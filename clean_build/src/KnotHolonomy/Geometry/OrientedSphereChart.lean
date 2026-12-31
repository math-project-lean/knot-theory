import KnotHolonomy.Unknotting.SphereChart
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# An explicit outward-orientation-controlled chart into the actual three-sphere

The old arbitrary-complement-basis chart and all existing representatives remain
unchanged. A literal signed coordinate inclusion fixes the new chart. Its
manifold embedding is inherited from the existing stereographic chart by a
proved continuous linear change of coordinates, and its ambient coordinates and
orientation are computed from the actual map.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff InnerProductSpace
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Geometry.OrientedSphereChart
open KnotHolonomy.Unknotting

abbrev R3 := SphereChart.R3
abbrev E3 := SphereChart.E3
abbrev E4 := SphereChart.E4
abbrev S3 := SphereChart.S3
abbrev NorthComplement := (ℝ ∙ (SphereChart.northPole : E4))ᗮ

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The fixed signed inclusion whose final coordinate is reversed. -/
def fixedInclusion (x : R3) : E4 := WithLp.toLp 2 ![0, x 0, x 1, -x 2]

theorem fixedInclusion_mem_complement (x : R3) : fixedInclusion x ∈ NorthComplement := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  simp [SphereChart.northPole, EuclideanSpace.inner_single_right, fixedInclusion]

theorem complement_zero_coordinate (w : NorthComplement) : (w : E4) 0 = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.property
  simpa [SphereChart.northPole, EuclideanSpace.inner_single_right] using h

/-- Actual inverse-coordinate linear equivalence, with no chosen basis in its formula. -/
def fixedComplementLinearEquiv : R3 ≃ₗ[ℝ] NorthComplement where
  toFun x := ⟨fixedInclusion x, fixedInclusion_mem_complement x⟩
  invFun w := ![(w : E4) 1, (w : E4) 2, -(w : E4) 3]
  left_inv x := by ext i; fin_cases i <;> simp [fixedInclusion]
  right_inv w := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simpa [fixedInclusion] using (complement_zero_coordinate w).symm
    all_goals simp [fixedInclusion]
  map_add' x y := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [fixedInclusion, add_comm]
  map_smul' c x := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [fixedInclusion]

/-- Finite dimensionality turns the literal linear equivalence into a continuous one. -/
def fixedComplementCoordinates : R3 ≃L[ℝ] NorthComplement :=
  fixedComplementLinearEquiv.toContinuousLinearEquiv

@[simp] theorem fixedComplementCoordinates_coe (x : R3) :
    (fixedComplementCoordinates x : E4) = fixedInclusion x := rfl

/-- Precisely the complement coordinates used by the frozen Mathlib chart. -/
def chosenComplementCoordinates : NorthComplement ≃ₗᵢ[ℝ] E3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3
    (ne_zero_of_mem_unit_sphere SphereChart.northPole)).repr

/-- Explicit signed coordinates, then the actual chosen chart coordinates. -/
def targetCoordinates : R3 ≃L[ℝ] E3 :=
  fixedComplementCoordinates.trans chosenComplementCoordinates.toContinuousLinearEquiv

/-- The concrete domain correction applied to the frozen chart. -/
def coordinateChange : R3 ≃L[ℝ] R3 :=
  targetCoordinates.trans SphereChart.euclideanCoordinates.symm

@[simp] theorem coordinateChange_target (x : R3) :
    SphereChart.euclideanCoordinates (coordinateChange x) = targetCoordinates x := by
  simp [coordinateChange]

/-- The new actual sphere map is the existing chart with its actual coordinate correction. -/
def chartMap (x : R3) : S3 := SphereChart.chartMap SphereChart.northPole (coordinateChange x)

theorem chartMap_stereographic (x : R3) :
    chartMap x = (stereographic' 3 SphereChart.northPole).symm (targetCoordinates x) := by
  simp [chartMap, SphereChart.chartMap]

private theorem chartMap_mem_source (x : R3) :
    chartMap x ∈ (stereographic' 3 SphereChart.northPole).source := by
  rw [chartMap_stereographic]
  exact (stereographic' 3 SphereChart.northPole).map_target (by simp)

private theorem chart_mem_maximalAtlas :
    stereographic' 3 SphereChart.northPole ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨SphereChart.northPole, rfl⟩

/-- In the genuine stereographic chart the actual map is the proved linear equivalence. -/
theorem chartMap_isImmersion : Manifold.IsImmersion 𝓘(ℝ, R3) (𝓡 3) ∞ chartMap := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1})
  intro x
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts
    ((ContinuousLinearEquiv.prodUnique ℝ R3 PUnit.{1}).trans targetCoordinates)
    (chartAt R3 x) (stereographic' 3 SphereChart.northPole)
    (mem_chart_source R3 x) (chartMap_mem_source x)
    (IsManifold.chart_mem_maximalAtlas x) chart_mem_maximalAtlas
  · intro y _
    exact chartMap_mem_source y
  · intro y _
    simp [chartMap, SphereChart.chartMap, chartAt_self_eq, mfld_simps,
      (stereographic' 3 SphereChart.northPole).right_inv (by simp : targetCoordinates y ∈ _)]

/-- The actual signed sphere map is a topological embedding on the whole domain. -/
theorem chartMap_isEmbedding : IsEmbedding chartMap := by
  exact (SphereChart.chartMap_isEmbedding SphereChart.northPole).comp
    coordinateChange.toHomeomorph.isEmbedding

theorem chartMap_isSmoothEmbedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, R3) (𝓡 3) ∞ chartMap :=
  ⟨chartMap_isImmersion, chartMap_isEmbedding⟩

theorem chartMap_contMDiff : ContMDiff 𝓘(ℝ, R3) (𝓡 3) ∞ chartMap :=
  chartMap_isSmoothEmbedding.contMDiff

theorem chartMap_injective : Injective chartMap := chartMap_isEmbedding.injective

/-- Genuine bundled smooth embedding; no orientation assertion is an input field. -/
def embedding : TauCeti.SmoothEmbedding 𝓘(ℝ, R3) (𝓡 3) ∞ R3 S3 :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding chartMap ⟨chartMap_isImmersion, chartMap_isEmbedding⟩

@[simp] theorem embedding_apply (x : R3) : embedding x = chartMap x := rfl

def ambientMap (x : R3) : E4 := embedding x

theorem ambientMap_contDiff : ContDiff ℝ ∞ ambientMap := by
  exact (contMDiff_coe_sphere.comp embedding.contMDiff).contDiff

/-- The new map is an exact versioned coordinate correction of the frozen ambient chart. -/
theorem ambientMap_eq_frozen (x : R3) :
    ambientMap x = SphereChart.ambientMap SphereChart.northPole (coordinateChange x) := rfl

theorem ambientMap_injective : Injective ambientMap := by
  intro x y h
  apply chartMap_injective
  apply Subtype.ext
  exact h

/-- Ordinary ambient derivatives are injective, by the genuine frozen-chart differential. -/
theorem ambientMap_fderiv_injective (x : R3) : Injective (fderiv ℝ ambientMap x) := by
  change Injective (fderiv ℝ ((SphereChart.ambientMap SphereChart.northPole) ∘ coordinateChange) x)
  rw [fderiv_comp x
    ((SphereChart.ambientMap_contDiff SphereChart.northPole).differentiable (by simp) (coordinateChange x))
    coordinateChange.differentiableAt, coordinateChange.fderiv]
  exact (SphereChart.ambientMap_fderiv_injective SphereChart.northPole (coordinateChange x)).comp
    coordinateChange.injective

/-- The arbitrary basis cancels literally, leaving the actual inverse stereographic formula. -/
theorem ambientMap_stereoInvFunAux (x : R3) :
    ambientMap x = stereoInvFunAux (SphereChart.northPole : E4) (fixedInclusion x) := by
  change (chartMap x : E4) = _
  rw [chartMap_stereographic, stereographic'_symm_apply]
  change (‖(chosenComplementCoordinates.symm (targetCoordinates x) : E4)‖ ^ 2 + 4)⁻¹ •
      (4 : ℝ) • (chosenComplementCoordinates.symm (targetCoordinates x) : E4) +
      (‖(chosenComplementCoordinates.symm (targetCoordinates x) : E4)‖ ^ 2 + 4)⁻¹ •
      (‖(chosenComplementCoordinates.symm (targetCoordinates x) : E4)‖ ^ 2 - 4) •
      (SphereChart.northPole : E4) = _
  simp only [targetCoordinates, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.symm_apply_apply,
    fixedComplementCoordinates_coe]
  simp [stereoInvFunAux, smul_add]

/-- The exact squared radius in the fixed ordinary coordinates. -/
def squaredRadius (x : R3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem squaredRadius_nonneg (x : R3) : 0 ≤ squaredRadius x := by
  dsimp [squaredRadius]
  positivity

theorem denominator_pos (x : R3) : 0 < squaredRadius x + 4 := by
  linarith [squaredRadius_nonneg x]

theorem fixedInclusion_norm_sq (x : R3) : ‖fixedInclusion x‖ ^ 2 = squaredRadius x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [fixedInclusion, squaredRadius, Fin.sum_univ_succ]
  ring

/-- The fixed complement identification is a genuine Euclidean linear isometry. -/
def fixedComplementEuclideanIsometry : E3 ≃ₗᵢ[ℝ] NorthComplement :=
  { (SphereChart.euclideanCoordinates.symm.trans fixedComplementCoordinates).toLinearEquiv with
    norm_map' := by
      intro y
      change ‖fixedInclusion (SphereChart.euclideanCoordinates.symm y)‖ = ‖y‖
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [fixedInclusion_norm_sq, EuclideanSpace.real_norm_sq_eq]
      simp [squaredRadius, SphereChart.euclideanCoordinates, Fin.sum_univ_succ]
      ring }

@[simp] theorem fixedComplementEuclideanIsometry_coe (y : E3) :
    (fixedComplementEuclideanIsometry y : E4) =
      fixedInclusion (SphereChart.euclideanCoordinates.symm y) := rfl

/-- The chart's Euclidean coordinate correction is an actual orthogonal isomorphism. -/
def euclideanCoordinateCorrection : E3 ≃ₗᵢ[ℝ] E3 :=
  fixedComplementEuclideanIsometry.trans chosenComplementCoordinates

theorem targetCoordinates_eq_isometry (x : R3) :
    targetCoordinates x = euclideanCoordinateCorrection (SphereChart.euclideanCoordinates x) := by
  simp [euclideanCoordinateCorrection, fixedComplementEuclideanIsometry, targetCoordinates]

/-- Actual ambient coordinates, in the standard Euclidean four-coordinate system. -/
theorem ambientMap_formula (x : R3) :
    ambientMap x = WithLp.toLp 2
      ![(squaredRadius x - 4) / (squaredRadius x + 4),
        4 * x 0 / (squaredRadius x + 4),
        4 * x 1 / (squaredRadius x + 4),
        -4 * x 2 / (squaredRadius x + 4)] := by
  rw [ambientMap_stereoInvFunAux]
  simp only [stereoInvFunAux, fixedInclusion_norm_sq]
  ext i
  fin_cases i <;>
    simp [fixedInclusion, SphereChart.northPole, EuclideanSpace.single, div_eq_mul_inv] <;> ring

/-- The actual fixed signed inclusion, bundled as a continuous linear map. -/
def inclusionLinearMap : R3 →L[ℝ] E4 :=
  NorthComplement.subtypeL.comp fixedComplementCoordinates.toContinuousLinearMap

@[simp] theorem inclusionLinearMap_apply (x : R3) : inclusionLinearMap x = fixedInclusion x := rfl

@[simp] theorem ambientMap_zero : ambientMap 0 = -EuclideanSpace.single 0 1 := by
  rw [ambientMap_formula]
  ext i
  fin_cases i <;> norm_num [squaredRadius, EuclideanSpace.single]

/-- The actual derivative at the chart centre has signed standard coordinate columns. -/
theorem hasFDerivAt_ambientMap_zero : HasFDerivAt ambientMap inclusionLinearMap 0 := by
  have hs := hasFDerivAt_stereoInvFunAux (SphereChart.northPole : E4)
  have hj : HasFDerivAt inclusionLinearMap inclusionLinearMap (0 : R3) :=
    inclusionLinearMap.hasFDerivAt
  have hs' : HasFDerivAt (stereoInvFunAux (SphereChart.northPole : E4))
      (ContinuousLinearMap.id ℝ E4) (inclusionLinearMap (0 : R3)) := by
    rw [map_zero]
    exact hs
  have hc := hs'.comp (0 : R3) hj
  convert hc using 1
  · funext x
    exact ambientMap_stereoInvFunAux x
  · simp

@[simp] theorem fderiv_ambientMap_zero : fderiv ℝ ambientMap 0 = inclusionLinearMap :=
  hasFDerivAt_ambientMap_zero.fderiv

/-- Rows are outward position followed by the actual three standard-coordinate derivatives. -/
def outwardFirstFrame (x : R3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ![ambientMap x j, fderiv ℝ ambientMap x (Pi.single 0 1) j,
    fderiv ℝ ambientMap x (Pi.single 1 1) j,
    fderiv ℝ ambientMap x (Pi.single 2 1) j] i

theorem outwardFirstFrame_zero : outwardFirstFrame 0 = Matrix.diagonal ![-1, 1, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [outwardFirstFrame, fixedInclusion, Matrix.diagonal, EuclideanSpace.single, Pi.single_apply]

/-- At the chart centre the actual outward-first coordinate determinant is +1. -/
theorem outwardFirstFrame_det_zero : (outwardFirstFrame 0).det = 1 := by
  rw [outwardFirstFrame_zero, Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

/-- The exact differential of the polynomial squared radius. -/
def radiusDerivative (x : R3) : R3 →L[ℝ] ℝ :=
  (2 * x 0) • ContinuousLinearMap.proj 0 +
    (2 * x 1) • ContinuousLinearMap.proj 1 + (2 * x 2) • ContinuousLinearMap.proj 2

theorem hasFDerivAt_squaredRadius (x : R3) : HasFDerivAt squaredRadius (radiusDerivative x) x := by
  have h0 : HasFDerivAt (fun y : R3 => y 0) (ContinuousLinearMap.proj 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R3 => y 1) (ContinuousLinearMap.proj 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : R3 => y 2) (ContinuousLinearMap.proj 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)).hasFDerivAt
  convert! ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2) using 1
  simp [radiusDerivative, two_smul, two_mul]

/-- The actual differential obtained by differentiating the actual rational map. -/
def ambientDerivative (x : R3) : R3 →L[ℝ] E4 :=
  (squaredRadius x + 4)⁻¹ •
      ((4 : ℝ) • inclusionLinearMap + (radiusDerivative x).smulRight (SphereChart.northPole : E4)) +
    (-((squaredRadius x + 4) ^ 2)⁻¹ • radiusDerivative x).smulRight
      ((4 : ℝ) • fixedInclusion x + (squaredRadius x - 4) • (SphereChart.northPole : E4))

/-- The derivative formula is proved from the map, rather than supplied as data. -/
theorem hasFDerivAt_ambientMap (x : R3) : HasFDerivAt ambientMap (ambientDerivative x) x := by
  have hq := hasFDerivAt_squaredRadius x
  have hi : HasFDerivAt (fun y : R3 => (squaredRadius y + 4)⁻¹)
      (-((squaredRadius x + 4) ^ 2)⁻¹ • radiusDerivative x) x := by
    have ht : HasFDerivAt (fun y : R3 => (squaredRadius y + 4)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-((squaredRadius x + 4) ^ 2)⁻¹)).comp
          (radiusDerivative x)) x :=
      (hasFDerivAt_inv (𝕜 := ℝ) (denominator_pos x).ne').comp x (hq.add_const 4)
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (-((squaredRadius x + 4) ^ 2)⁻¹)).comp
        (radiusDerivative x) = -((squaredRadius x + 4) ^ 2)⁻¹ • radiusDerivative x := by
      ext v
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      ring
    rw [he] at ht
    exact ht
  have hj : HasFDerivAt inclusionLinearMap inclusionLinearMap x := inclusionLinearMap.hasFDerivAt
  have hn := (hj.const_smul (4 : ℝ)).add
    ((hq.sub_const 4).smul_const (SphereChart.northPole : E4))
  convert hi.smul hn using 1
  · funext y
    rw [ambientMap_stereoInvFunAux]
    simp [stereoInvFunAux, fixedInclusion_norm_sq]
  · rfl

@[simp] theorem fderiv_ambientMap (x : R3) : fderiv ℝ ambientMap x = ambientDerivative x :=
  (hasFDerivAt_ambientMap x).fderiv

/-- Fully explicit actual derivative in standard ambient coordinates. -/
theorem ambientDerivative_apply (x v : R3) :
    ambientDerivative x v = WithLp.toLp 2
      ![8 * radiusDerivative x v / (squaredRadius x + 4) ^ 2,
        4 * v 0 / (squaredRadius x + 4) -
          4 * x 0 * radiusDerivative x v / (squaredRadius x + 4) ^ 2,
        4 * v 1 / (squaredRadius x + 4) -
          4 * x 1 * radiusDerivative x v / (squaredRadius x + 4) ^ 2,
        -4 * v 2 / (squaredRadius x + 4) +
          4 * x 2 * radiusDerivative x v / (squaredRadius x + 4) ^ 2] := by
  have hd := (denominator_pos x).ne'
  ext i
  fin_cases i <;>
    simp [ambientDerivative, fixedInclusion, SphereChart.northPole, EuclideanSpace.single,
      ContinuousLinearMap.smulRight_apply, div_eq_mul_inv] <;>
    field_simp <;> ring

/-- The outward-first determinant has its exact positive conformal scaling everywhere. -/
theorem outwardFirstFrame_det (x : R3) :
    (outwardFirstFrame x).det = (4 / (squaredRadius x + 4)) ^ 3 := by
  have hd := (denominator_pos x).ne'
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    outwardFirstFrame, ambientMap_formula, ambientDerivative_apply, radiusDerivative,
    ]
  field_simp
  dsimp [squaredRadius]
  ring

/-- The orientation sign is actually positive at every domain point. -/
theorem outwardFirstFrame_det_pos (x : R3) : 0 < (outwardFirstFrame x).det := by
  rw [outwardFirstFrame_det]
  exact pow_pos (div_pos (by norm_num) (denominator_pos x)) 3

end KnotHolonomy.Geometry.OrientedSphereChart






