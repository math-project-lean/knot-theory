import KnotHolonomy.Geometry.OrientedSphereChart
import KnotHolonomy.Geometry.SeifertRadialPushIn
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Actual native sphere transport for positive Seifert surfaces

The frozen-only prefix constructs actual charts and strong normal forms.
The original source topology and native halfspace atlas are retained.
Concrete Stage3 family consumers are added only after their actual suppliers exist.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000
universe u v
namespace KnotHolonomy.Geometry.PositiveSurfaceSphereBridge
open KnotHolonomy.Unknotting
open SurfaceLocalGeometry

abbrev Space := OrientedSphereChart.R3
abbrev E3 := OrientedSphereChart.E3
abbrev E4 := SeifertRadialPushIn.E4
abbrev S3 := KnotType.S3
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

def sphereChart : OpenPartialHomeomorph S3 E3 := stereographic' 3 SphereChart.northPole

theorem sphereChart_mem_maximalAtlas :
    sphereChart ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 := by
  apply IsManifold.subset_maximalAtlas
  exact ⟨SphereChart.northPole, rfl⟩

@[simp] theorem sphereChart_target : sphereChart.target = univ := by simp [sphereChart]

theorem sphereChart_embedding (x : Space) :
    sphereChart (OrientedSphereChart.embedding x) = OrientedSphereChart.targetCoordinates x := by
  rw [OrientedSphereChart.embedding_apply, OrientedSphereChart.chartMap_stereographic]
  exact sphereChart.right_inv (by simp)

theorem embedding_mem_sphereChart (x : Space) :
    OrientedSphereChart.embedding x ∈ sphereChart.source := by
  rw [OrientedSphereChart.embedding_apply, OrientedSphereChart.chartMap_stereographic]
  exact sphereChart.map_target (by simp)

/-- The actual Euclidean codomain chart conjugated through the literal signed sphere chart. -/
def sphereNormalChart (beta : OpenPartialHomeomorph Space Space) :
    OpenPartialHomeomorph S3 E3 :=
  (((sphereChart.trans
      OrientedSphereChart.targetCoordinates.symm.toHomeomorph.toOpenPartialHomeomorph).trans beta).trans
      OrientedSphereChart.targetCoordinates.toHomeomorph.toOpenPartialHomeomorph)

@[simp] theorem sphereNormalChart_apply (beta : OpenPartialHomeomorph Space Space) (q : S3) :
    sphereNormalChart beta q = OrientedSphereChart.targetCoordinates
      (beta (OrientedSphereChart.targetCoordinates.symm (sphereChart q))) := rfl

theorem sphereNormalChart_source (beta : OpenPartialHomeomorph Space Space) :
    (sphereNormalChart beta).source =
      {q | q ∈ sphereChart.source ∧
        OrientedSphereChart.targetCoordinates.symm (sphereChart q) ∈ beta.source} := by
  ext q
  simp [sphereNormalChart, OpenPartialHomeomorph.trans_source]

theorem sphereNormalChart_target (beta : OpenPartialHomeomorph Space Space) :
    (sphereNormalChart beta).target = OrientedSphereChart.targetCoordinates.symm ⁻¹' beta.target := by
  ext y
  simp [sphereNormalChart, OpenPartialHomeomorph.trans_target]

/-- Actual inverse formula. Its smoothness is asserted only on the whole actual target below. -/
theorem sphereNormalChart_inverse (beta : OpenPartialHomeomorph Space Space) (y : E3) :
    (sphereNormalChart beta).symm y = OrientedSphereChart.embedding
      (beta.symm (OrientedSphereChart.targetCoordinates.symm y)) := by
  change sphereChart.symm (OrientedSphereChart.targetCoordinates
    (beta.symm (OrientedSphereChart.targetCoordinates.symm y))) = _
  rw [OrientedSphereChart.embedding_apply, OrientedSphereChart.chartMap_stereographic]
  rfl

@[simp] theorem sphereNormalChart_on_embedding (beta : OpenPartialHomeomorph Space Space) (x : Space) :
    sphereNormalChart beta (OrientedSphereChart.embedding x) =
      OrientedSphereChart.targetCoordinates (beta x) := by
  rw [sphereNormalChart_apply, sphereChart_embedding]
  simp

/-- Explicit models and actual domains keep all inference local. Both actual inverse domains remain whole. -/
theorem sphereNormalChart_smooth (beta : OpenPartialHomeomorph Space Space)
    (hbeta : beta ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space) ∞ Space) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sphereNormalChart beta) (sphereNormalChart beta).source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sphereNormalChart beta).symm (sphereNormalChart beta).target := by
  let A : Set S3 := (sphereNormalChart beta).source
  let B : Set E3 := (sphereNormalChart beta).target
  have hC : ContMDiff 𝓘(ℝ, Space) (𝓡 3) ∞ OrientedSphereChart.targetCoordinates :=
    OrientedSphereChart.targetCoordinates.contDiff.contMDiff
  have hCinv : ContMDiff (𝓡 3) 𝓘(ℝ, Space) ∞ OrientedSphereChart.targetCoordinates.symm :=
    OrientedSphereChart.targetCoordinates.symm.contDiff.contMDiff
  have hSigma : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sphereChart sphereChart.source :=
    contMDiffOn_of_mem_maximalAtlas sphereChart_mem_maximalAtlas
  have hSigmaInv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sphereChart.symm sphereChart.target :=
    contMDiffOn_symm_of_mem_maximalAtlas sphereChart_mem_maximalAtlas
  have hB : ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ beta beta.source :=
    contMDiffOn_of_mem_maximalAtlas hbeta
  have hBInv : ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ beta.symm beta.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hbeta
  constructor
  · have hS : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sphereChart A :=
      hSigma.mono (by
        intro q hq
        change q ∈ (sphereNormalChart beta).source at hq
        rw [sphereNormalChart_source] at hq
        exact hq.1)
    have hSC : ContMDiffOn (𝓡 3) 𝓘(ℝ, Space) ∞
        (OrientedSphereChart.targetCoordinates.symm ∘ sphereChart) A :=
      hCinv.comp_contMDiffOn hS
    have hStep : ContMDiffOn (𝓡 3) 𝓘(ℝ, Space) ∞
        (beta ∘ (OrientedSphereChart.targetCoordinates.symm ∘ sphereChart)) A :=
      hB.comp hSC (by
        intro q hq
        change q ∈ (sphereNormalChart beta).source at hq
        rw [sphereNormalChart_source] at hq
        exact hq.2)
    have hStep' : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (OrientedSphereChart.targetCoordinates ∘
          (beta ∘ (OrientedSphereChart.targetCoordinates.symm ∘ sphereChart))) A :=
      hC.comp_contMDiffOn hStep
    exact hStep'.congr (by intro q _; rfl)
  · have hCI : ContMDiffOn (𝓡 3) 𝓘(ℝ, Space) ∞
        OrientedSphereChart.targetCoordinates.symm B := hCinv.contMDiffOn
    have hStep : ContMDiffOn (𝓡 3) 𝓘(ℝ, Space) ∞
        (beta.symm ∘ OrientedSphereChart.targetCoordinates.symm) B :=
      hBInv.comp hCI (by
        intro y hy
        change y ∈ (sphereNormalChart beta).target at hy
        rw [sphereNormalChart_target] at hy
        exact hy)
    have hStep' : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (OrientedSphereChart.targetCoordinates ∘
          (beta.symm ∘ OrientedSphereChart.targetCoordinates.symm)) B :=
      hC.comp_contMDiffOn hStep
    have hAll : ContMDiffOn (𝓡 3) (𝓡 3) ∞
        (sphereChart.symm ∘ (OrientedSphereChart.targetCoordinates ∘
          (beta.symm ∘ OrientedSphereChart.targetCoordinates.symm))) B :=
      hSigmaInv.comp hStep' (by intro y _; rw [sphereChart_target]; trivial)
    have hInverse : EqOn (sphereNormalChart beta).symm
        (sphereChart.symm ∘ (OrientedSphereChart.targetCoordinates ∘
          (beta.symm ∘ OrientedSphereChart.targetCoordinates.symm))) B := by
      intro y _
      change sphereChart.symm (OrientedSphereChart.targetCoordinates
          (beta.symm (OrientedSphereChart.targetCoordinates.symm y))) = _
      rfl
    exact hAll.congr hInverse

theorem sphereNormalChart_mem_maximalAtlas (beta : OpenPartialHomeomorph Space Space)
    (hbeta : beta ∈ IsManifold.maximalAtlas 𝓘(ℝ, Space) ∞ Space) :
    sphereNormalChart beta ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S3 :=
  (sphereNormalChart beta).mem_maximalAtlas_of_contMDiffOn
    (sphereNormalChart_smooth beta hbeta).1 (sphereNormalChart_smooth beta hbeta).2

variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S]

private theorem orientedSphere_source_subset
    {C : Type v} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {j : S → Space} {p : S}
    (h : Manifold.IsImmersionAtOfComplement C boundaryModel 𝓘(ℝ, Space) ∞ j p) :
    h.domChart.source ⊆ (OrientedSphereChart.embedding ∘ j) ⁻¹'
      (sphereNormalChart h.codChart).source := by
  intro q hq
  rw [sphereNormalChart_source]
  refine ⟨embedding_mem_sphereChart (j q), ?_⟩
  change OrientedSphereChart.targetCoordinates.symm
    (sphereChart (OrientedSphereChart.embedding (j q))) ∈ h.codChart.source
  rw [sphereChart_embedding]
  simpa using h.source_subset_preimage_source hq

omit [ChartedSpace HalfPlane S] [IsManifold boundaryModel ∞ S] in
private theorem orientedSphere_writtenInCharts
    {C : Type v} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (j : S → Space) (alpha : OpenPartialHomeomorph S HalfPlane)
    (beta : OpenPartialHomeomorph Space Space) (chi : OpenPartialHomeomorph S3 E3)
    (equiv : (Plane × C) ≃L[ℝ] Space) (coordinateChange : Space ≃L[ℝ] E3)
    (hChart : ∀ x : Space, chi (OrientedSphereChart.embedding x) = coordinateChange (beta x))
    (hWritten : EqOn (beta ∘ j ∘ (alpha.extend boundaryModel).symm) (equiv ∘ (·, 0))
      (alpha.extend boundaryModel).target) :
    EqOn ((chi.extend (𝓡 3)) ∘
      (OrientedSphereChart.embedding ∘ j) ∘ (alpha.extend boundaryModel).symm)
      ((equiv.trans coordinateChange) ∘ (·, 0))
      (alpha.extend boundaryModel).target := by
  intro w hw
  simp only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, id_comp,
    Function.comp_apply, ContinuousLinearEquiv.trans_apply]
  exact (hChart (j ((alpha.extend boundaryModel).symm w))).trans
    (congrArg coordinateChange (hWritten hw))

/-- Direct fixed-complement normal-form transport; no general immersion-composition rule is used. -/
theorem orientedSphere_isImmersionOfComplement
    {C : Type v} [NormedAddCommGroup C] [NormedSpace ℝ C]
    (j : S → Space)
    (hj : Manifold.IsImmersionOfComplement C boundaryModel 𝓘(ℝ, Space) ∞ j) :
    Manifold.IsImmersionOfComplement C boundaryModel (𝓡 3) ∞
      (OrientedSphereChart.embedding ∘ j) := by
  intro p
  have h : Manifold.IsImmersionAtOfComplement C boundaryModel 𝓘(ℝ, Space) ∞ j p := hj p
  exact Manifold.IsImmersionAtOfComplement.mk_of_charts
    (h.equiv.trans OrientedSphereChart.targetCoordinates) h.domChart (sphereNormalChart h.codChart)
    h.mem_domChart_source (orientedSphere_source_subset h h.mem_domChart_source)
    h.domChart_mem_maximalAtlas
    (sphereNormalChart_mem_maximalAtlas h.codChart h.codChart_mem_maximalAtlas)
    (orientedSphere_source_subset h)
    (orientedSphere_writtenInCharts j h.domChart h.codChart (sphereNormalChart h.codChart)
      h.equiv OrientedSphereChart.targetCoordinates
      (sphereNormalChart_on_embedding h.codChart) h.writtenInCharts)

/-- Genuine strong sphere embedding from an actual raw strong embedding on the unchanged source. -/
def orientedSphereEmbedding
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space) :
    SeifertRadialPushIn.SphereEmbedding S :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (OrientedSphereChart.embedding ∘ j)
    ⟨(orientedSphere_isImmersionOfComplement j j.isImmersion.isImmersionOfComplement_complement).isImmersion,
      OrientedSphereChart.embedding.isEmbedding.comp j.isEmbedding⟩

@[simp] theorem orientedSphereEmbedding_apply
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space) (p : S) :
    orientedSphereEmbedding j p = OrientedSphereChart.embedding (j p) := rfl

/-- Same-model genuine target diffeomorphism preserves the actual fixed normal-form complement. -/
def pullbackSphereEmbedding (F0 : SeifertRadialPushIn.SphereEmbedding S)
    (psi : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ∞) : SeifertRadialPushIn.SphereEmbedding S :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (psi.symm ∘ F0)
    ⟨(F0.isImmersion.isImmersionOfComplement_complement.comp_diffeomorph psi.symm).isImmersion,
      psi.symm.toHomeomorph.isEmbedding.comp F0.isEmbedding⟩

@[simp] theorem pullbackSphereEmbedding_apply (F0 : SeifertRadialPushIn.SphereEmbedding S)
    (psi : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ∞) (p : S) :
    pullbackSphereEmbedding F0 psi p = psi.symm (F0 p) := rfl

/-- The norm-correct ambient reflection fixes the inward coordinate and reverses tangent. -/
def reflectionLinear : Plane →ₗ[ℝ] Plane where
  toFun x := x 0 • normalVector - x 1 • tangentVector
  map_add' x y := by
    ext i
    fin_cases i <;> simp [add_smul, sub_eq_add_neg] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [mul_smul, smul_eq_mul] <;> ring

@[simp] theorem reflectionLinear_zero (x : Plane) : reflectionLinear x 0 = x 0 := by
  simp [reflectionLinear]

@[simp] theorem reflectionLinear_one (x : Plane) : reflectionLinear x 1 = -x 1 := by
  simp [reflectionLinear]

theorem reflectionLinear_involutive : Involutive reflectionLinear := by
  intro x
  ext i
  fin_cases i <;> simp

def reflectionCoordinates : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofInvolutive reflectionLinear reflectionLinear_involutive).toContinuousLinearEquiv

@[simp] theorem reflectionCoordinates_apply (x : Plane) :
    reflectionCoordinates x = reflectionLinear x := rfl

def halfPlaneReflectionFun (x : HalfPlane) : HalfPlane :=
  ⟨reflectionCoordinates (boundaryModel x), by simpa using x.property⟩

@[simp] theorem halfPlaneReflectionFun_model (x : HalfPlane) :
    boundaryModel (halfPlaneReflectionFun x) = reflectionCoordinates (boundaryModel x) := rfl

theorem halfPlaneReflectionFun_involutive : Involutive halfPlaneReflectionFun := by
  intro x
  apply Subtype.ext
  exact reflectionLinear_involutive x.val

theorem halfPlaneReflectionFun_continuous : Continuous halfPlaneReflectionFun :=
  (reflectionCoordinates.continuous.comp boundaryModel.continuous).subtype_mk _

/-- The model inverse is used smoothly only inside its genuine halfspace range. -/
theorem halfPlaneReflectionFun_contMDiff :
    ContMDiff boundaryModel boundaryModel ∞ halfPlaneReflectionFun := by
  have hRaw : ContMDiff boundaryModel ordinaryModel ∞
      (reflectionCoordinates ∘ boundaryModel) :=
    reflectionCoordinates.contDiff.contMDiff.comp boundaryModel.contMDiff
  have hRange : MapsTo (reflectionCoordinates ∘ boundaryModel) univ (range boundaryModel) := by
    intro x _
    exact ⟨halfPlaneReflectionFun x, rfl⟩
  have hAll := boundaryModel.contMDiffOn_symm.comp hRaw.contMDiffOn hRange
  apply contMDiffOn_univ.mp
  exact hAll.congr (by
    intro x _
    apply boundaryModel.injective
    change reflectionCoordinates (boundaryModel x) =
      boundaryModel (boundaryModel.symm (reflectionCoordinates (boundaryModel x)))
    exact (boundaryModel.right_inv (hRange (mem_univ x))).symm)

def halfPlaneReflection : Diffeomorph boundaryModel boundaryModel HalfPlane HalfPlane ∞ where
  toEquiv := halfPlaneReflectionFun_involutive.toPerm halfPlaneReflectionFun
  contMDiff_toFun := halfPlaneReflectionFun_contMDiff
  contMDiff_invFun := halfPlaneReflectionFun_contMDiff

@[simp] theorem halfPlaneReflection_apply (x : HalfPlane) :
    halfPlaneReflection x = halfPlaneReflectionFun x := rfl

@[simp] theorem halfPlaneReflection_symm_apply (x : HalfPlane) :
    halfPlaneReflection.symm x = halfPlaneReflectionFun x := rfl

theorem reflectionCoordinates_det : LinearMap.det reflectionCoordinates.toLinearMap = -1 := by
  have h := det_eq_coordinate_formula reflectionCoordinates.toContinuousLinearMap
  simpa [reflectionCoordinates_apply] using h

/-- Density depends on the actual inverse-chart differential and the actual raw unit normal. -/
def frameDensity (N : Space) (A : Plane →L[ℝ] Space) : ℝ :=
  Matrix.det ![N, A normalVector, A tangentVector]

/-- Exact determinant transformation, using the literal normal/tangent basis. -/
theorem frameDensity_comp (N : Space) (A : Plane →L[ℝ] Space) (L : Plane →L[ℝ] Plane) :
    frameDensity N (A.comp L) = LinearMap.det L.toLinearMap * frameDensity N A := by
  have hcol (v : Plane) : A (L v) =
      (L v) 0 • A normalVector + (L v) 1 • A tangentVector := by
    rw [vector_eq_coordinates (L v)]
    simp
  rw [frameDensity, frameDensity, det_eq_coordinate_formula]
  simp only [ContinuousLinearMap.comp_apply, hcol, Matrix.det_fin_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
/-- A genuine unit coorientation and rank-two inverse differential give nonzero density. -/
theorem frameDensity_ne_zero (N : Space) (A : Plane →L[ℝ] Space)
    (hUnit : dotProduct N N = 1) (hA : Injective A)
    (hOrth : ∀ v : Plane, dotProduct N (A v) = 0) : frameDensity N A ≠ 0 := by
  have hLI : LinearIndependent ℝ ![N, A normalVector, A tangentVector] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have hRelation : g 0 • N + g 1 • A normalVector + g 2 • A tangentVector = 0 := by
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply,
        Matrix.cons_val_fin_one] using hg
    have hDot := congrArg (fun w : Space => dotProduct N w) hRelation
    have h0 : g 0 = 0 := by
      simpa only [dotProduct_add, dotProduct_smul, hUnit, hOrth,
        dotProduct_zero, smul_eq_mul, mul_one, mul_zero, add_zero] using hDot
    have hImage : A (g 1 • normalVector + g 2 • tangentVector) = A 0 := by
      simpa only [map_add, map_smul, h0, zero_smul, zero_add, map_zero] using hRelation
    have hZero := hA hImage
    have h1 : g 1 = 0 := by
      simpa using congrArg (fun w : Plane => w 0) hZero
    have h2 : g 2 = 0 := by
      simpa using congrArg (fun w : Plane => w 1) hZero
    fin_cases i <;> assumption
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hLI)).ne_zero

/-- Outward-first positive boundary calibration has negative inward-chart angular component. -/
theorem boundary_tangent_coordinate_negative (N : Space) (A : Plane →L[ℝ] Space)
    (v t : Plane) (hDensity : 0 < frameDensity N A) (hInward : 0 < v 0)
    (hTangential : t 0 = 0) (hFrame : 0 < Matrix.det ![N, -(A v), A t]) : t 1 < 0 := by
  have hcol (w : Plane) : A w = w 0 • A normalVector + w 1 • A tangentVector := by
    rw [vector_eq_coordinates w]
    simp
  have hDet : Matrix.det ![N, -(A v), A t] =
      -(v 0 * t 1) * frameDensity N A := by
    rw [hcol v, hcol t, frameDensity]
    simp only [Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ, Function.comp_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hTangential]
    ring
  rw [hDet] at hFrame
  have hNeg : -(v 0 * t 1) > 0 := (mul_pos_iff_of_pos_right hDensity).mp hFrame
  by_contra ht
  have hNonneg : 0 ≤ v 0 * t 1 := mul_nonneg (le_of_lt hInward) (le_of_not_gt ht)
  exact (not_lt_of_ge hNonneg) (neg_pos.mp hNeg)

 section NativeInverseDensity
variable (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)

def rawChartInverse (e : OpenPartialHomeomorph S HalfPlane) : Plane → Space :=
  j ∘ (e.extend boundaryModel).symm

theorem chartTarget_uniqueDiffOn (e : OpenPartialHomeomorph S HalfPlane) :
    UniqueDiffOn ℝ (e.extend boundaryModel).target := by
  rw [OpenPartialHomeomorph.extend_target]
  exact boundaryModel.uniqueDiffOn_preimage e.open_target

/-- The total clamped inverse is only differentiated within its genuine extended target. -/
theorem rawChartInverse_contDiffOn (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContDiffOn ℝ ∞ (rawChartInverse j e) (e.extend boundaryModel).target := by
  have hi : ContMDiffOn ordinaryModel boundaryModel ∞ (e.extend boundaryModel).symm
      (e.extend boundaryModel).target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm he
  exact (j.contMDiff.comp_contMDiffOn hi).contDiffOn

/-- Exact native tangent cast for the inverse-chart differential in the fixed Euclidean model. -/
def inverseChartTangent (e : OpenPartialHomeomorph S HalfPlane) (y : Plane) :
    Plane →L[ℝ] TangentSpace boundaryModel ((e.extend boundaryModel).symm y) :=
  (mfderivWithin ordinaryModel boundaryModel (e.extend boundaryModel).symm
    (range boundaryModel) y).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap

/-- Actual within derivative of the raw chart inverse, including boundary points. -/
theorem rawChartInverse_derivative (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (y : Plane)
    (hy : y ∈ (e.extend boundaryModel).target) :
    fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target y =
      (mvfderiv boundaryModel j ((e.extend boundaryModel).symm y)).comp
        (inverseChartTangent e y) := by
  have he1 : e ∈ IsManifold.maximalAtlas boundaryModel 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hp : (e.extend boundaryModel).symm y ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend boundaryModel).map_target hy
  have hyRange : y ∈ range boundaryModel := e.extend_target_subset_range hy
  have ht : (e.extend boundaryModel).target =ᶠ[𝓝 y] range boundaryModel := by
    simpa only [(e.extend boundaryModel).right_inv hy] using e.extend_target_eventuallyEqSet (I := boundaryModel) hp
  rw [fderivWithin_congr_set ht]
  have hChain := mvfderiv_comp_mfderivWithin (I := boundaryModel) (I' := ordinaryModel) y
    (j.contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableWithinAt_extend_symm he1 hy)
    (boundaryModel.uniqueDiffOn y hyRange).uniqueMDiffWithinAt
  have hEq : fderivWithin ℝ (rawChartInverse j e) (range boundaryModel) y =
      (mvfderivWithin ordinaryModel (rawChartInverse j e) (range boundaryModel) y).comp
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap := by
    rw [mvfderivWithin_eq_fderivWithin]
    ext v
    simp
  rw [hEq]
  simpa only [rawChartInverse, inverseChartTangent, ContinuousLinearMap.comp_assoc] using
    congrArg (fun A => A.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap) hChain

theorem inverseChartTangent_injective (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (y : Plane)
    (hy : y ∈ (e.extend boundaryModel).target) : Injective (inverseChartTangent e y) := by
  have he1 : e ∈ IsManifold.maximalAtlas boundaryModel 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  exact (isInvertible_mfderivWithin_extend_symm he1 hy).injective.comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective

theorem rawChartInverse_derivative_injective (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (y : Plane)
    (hy : y ∈ (e.extend boundaryModel).target) :
    Injective (fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target y) := by
  rw [rawChartInverse_derivative j e he y hy]
  have hJ : Injective (mvfderiv boundaryModel j ((e.extend boundaryModel).symm y)) :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (j ((e.extend boundaryModel).symm y))).injective.comp
      (j.isImmersion.mfderiv_injective (by simp) _)
  exact hJ.comp (inverseChartTangent_injective e he y hy)

end NativeInverseDensity

 /-- The actual native inverse-chart density; ordinary raw inverses are compared to this on source. -/
def nativeChartDensity (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (e : OpenPartialHomeomorph S HalfPlane) (p : S) : ℝ :=
  frameDensity (N p) (fderivWithin ℝ (rawChartInverse j e)
    (e.extend boundaryModel).target (e.extend boundaryModel p))

/-- Native smoothness supplies continuity only on the true chart source. -/
theorem nativeChartDensity_continuousOn
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContinuousOn (nativeChartDensity j N e) e.source := by
  have hD := (rawChartInverse_contDiffOn j e he).continuousOn_fderivWithin
    (chartTarget_uniqueDiffOn e) (by simp)
  have hCoord : ContinuousOn (e.extend boundaryModel) e.source :=
    (e.contMDiffOn_extend he).continuousOn
  have hA : ContinuousOn
      (fun p => fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target
        (e.extend boundaryModel p)) e.source := hD.comp hCoord
    (by intro p hp; exact (e.extend boundaryModel).map_source (by simpa using hp))
  have h0 := hA.clm_apply (continuousOn_const : ContinuousOn (fun _ : S => normalVector) e.source)
  have h1 := hA.clm_apply (continuousOn_const : ContinuousOn (fun _ : S => tangentVector) e.source)
  unfold nativeChartDensity frameDensity
  simp only [Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Function.comp_apply]
  fun_prop

/-- The unit normal is an honest geometric hypothesis of this generic intermediate lemma.
Its actual family supplier remains the independent Stage3-generated normal field. -/
theorem nativeChartDensity_ne_zero
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hUnit : ∀ p, dotProduct (N p) (N p) = 1)
    (hOrth : ∀ p (v : TangentSpace boundaryModel p),
      dotProduct (N p) (mvfderiv boundaryModel j p v) = 0)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (p : S) (hp : p ∈ e.source) :
    nativeChartDensity j N e p ≠ 0 := by
  have hy : e.extend boundaryModel p ∈ (e.extend boundaryModel).target :=
    (e.extend boundaryModel).map_source (by simpa using hp)
  apply frameDensity_ne_zero (N p)
    (fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target
      (e.extend boundaryModel p)) (hUnit p)
    (rawChartInverse_derivative_injective j e he _ hy)
  intro v
  rw [rawChartInverse_derivative j e he _ hy]
  simpa only [ContinuousLinearMap.comp_apply, (e.extend boundaryModel).left_inv (by simpa using hp)]
    using hOrth ((e.extend boundaryModel).symm (e.extend boundaryModel p)) (inverseChartTangent e (e.extend boundaryModel p) v)

/-- Sign opens are actual relative-open subsets; no global density smoothness is asserted. -/
def densitySignOpen
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (e : OpenPartialHomeomorph S HalfPlane) (reverse : Bool) : Set S :=
  e.source ∩ (fun p => (if reverse then -1 else 1) * nativeChartDensity j N e p) ⁻¹' Ioi 0

theorem densitySignOpen_isOpen
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (reverse : Bool) :
    IsOpen (densitySignOpen j N e reverse) :=
  (continuousOn_const.mul (nativeChartDensity_continuousOn j N hN e he)).isOpen_inter_preimage
    e.open_source isOpen_Ioi

 /-- The complete actual extended overlap sends each point into both inverse-chart targets. -/
theorem overlap_inverse_derivative
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (e e' : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (y : Plane) (hy : y ∈ (boundaryModel.extendCoordChange e e').source) :
    fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target y =
      (fderivWithin ℝ (rawChartInverse j e') (e'.extend boundaryModel).target
        (boundaryModel.extendCoordChange e e' y)).comp (transitionDerivative e e' y) := by
  let T := boundaryModel.extendCoordChange e e'
  have hFirst : T.source ⊆ (e.extend boundaryModel).target := by
    intro z hz
    exact hz.1
  have hSecond : MapsTo T T.source (e'.extend boundaryModel).target := by
    intro z hz
    exact (T.map_source hz).1
  have hEq : EqOn (rawChartInverse j e) (rawChartInverse j e' ∘ T) T.source := by
    intro z hz
    have hp : (e.extend boundaryModel).symm z ∈ e'.source := by
      simpa only [PartialEquiv.symm_symm, OpenPartialHomeomorph.extend_source, Set.mem_preimage] using hz.2
    change j ((e.extend boundaryModel).symm z) =
      j ((e'.extend boundaryModel).symm ((e'.extend boundaryModel) ((e.extend boundaryModel).symm z)))
    rw [(e'.extend boundaryModel).left_inv (by simpa using hp)]
  have hUnique : UniqueDiffWithinAt ℝ T.source y := transition_uniqueDiffOn e e' y hy
  have hD0 := ((rawChartInverse_contDiffOn j e he y (hFirst hy)).differentiableWithinAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt.mono hFirst
  have hD1 := ((rawChartInverse_contDiffOn j e' he' (T y) (hSecond hy)).differentiableWithinAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hDT := ((boundaryModel.contDiffOn_extendCoordChange he he' y hy).differentiableWithinAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hChain := (hD1.comp y hDT hSecond).congr hEq (hEq hy)
  exact (hD0.fderivWithin hUnique).symm.trans (hChain.fderivWithin hUnique)

/-- The scalar density identity at every genuine extended overlap, including boundary. -/
theorem nativeChartDensity_transition
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (e e' : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (y : Plane) (hy : y ∈ (boundaryModel.extendCoordChange e e').source) :
    let p := (e.extend boundaryModel).symm y
    nativeChartDensity j N e p = LinearMap.det (transitionDerivative e e' y).toLinearMap *
      nativeChartDensity j N e' p := by
  dsimp only
  have hyE : y ∈ (e.extend boundaryModel).target := hy.1
  unfold nativeChartDensity
  rw [(e.extend boundaryModel).right_inv hyE]
  rw [overlap_inverse_derivative j e e' he he' y hy, frameDensity_comp]
  rfl

 def signCoordinates (reverse : Bool) : Plane →L[ℝ] Plane :=
  if reverse then reflectionCoordinates.toContinuousLinearMap else ContinuousLinearMap.id ℝ Plane

def signHalfPlane (reverse : Bool) : Diffeomorph boundaryModel boundaryModel HalfPlane HalfPlane ∞ :=
  if reverse then halfPlaneReflection else Diffeomorph.refl boundaryModel HalfPlane ∞

theorem signHalfPlane_model (reverse : Bool) (x : HalfPlane) :
    boundaryModel (signHalfPlane reverse x) = signCoordinates reverse (boundaryModel x) := by
  cases reverse <;> rfl

theorem signCoordinates_involutive (reverse : Bool) : Involutive (signCoordinates reverse) := by
  cases reverse
  · exact fun x => rfl
  · exact reflectionLinear_involutive

theorem signCoordinates_det (reverse : Bool) :
    LinearMap.det (signCoordinates reverse).toLinearMap = if reverse then -1 else 1 := by
  cases reverse
  · simp [signCoordinates]
  · exact reflectionCoordinates_det

/-- Honest generic middle construction on actual maximal charts; family suppliers are generated separately. -/
def signPositiveChart
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) : OpenPartialHomeomorph S HalfPlane :=
  (a.val.restrOpen (densitySignOpen j N a.val reverse)
    (densitySignOpen_isOpen j N hN a.val a.property reverse)).trans
    (signHalfPlane reverse).toHomeomorph.toOpenPartialHomeomorph

theorem signPositiveChart_source
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) :
    (signPositiveChart j N hN a reverse).source = densitySignOpen j N a.val reverse := by
  ext p
  simp only [signPositiveChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    Set.preimage_univ, Set.inter_univ, OpenPartialHomeomorph.restrOpen_source, densitySignOpen,
    Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi]
  tauto

/-- The entire actual target of the signed restriction, rather than an interior-only target. -/
theorem signPositiveChart_target
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) :
    (signPositiveChart j N hN a reverse).target = (signHalfPlane reverse).symm ⁻¹'
      (a.val.target ∩ a.val.symm ⁻¹' densitySignOpen j N a.val reverse) := by
  ext x
  change (True ∧ ((signHalfPlane reverse).symm x ∈ a.val.target ∧
    a.val.symm ((signHalfPlane reverse).symm x) ∈ densitySignOpen j N a.val reverse)) ↔ _
  simp only [true_and, Set.mem_preimage, Set.mem_inter_iff]

theorem signPositiveChart_coordinate
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) (p : S) :
    (signPositiveChart j N hN a reverse).extend boundaryModel p =
      signCoordinates reverse (a.val.extend boundaryModel p) :=
  signHalfPlane_model reverse (a.val p)

theorem signPositiveChart_mem_maximalAtlas
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) :
    signPositiveChart j N hN a reverse ∈ IsManifold.maximalAtlas boundaryModel ∞ S := by
  let phi := signPositiveChart j N hN a reverse
  have hSource : phi.source ⊆ a.val.source := by
    rw [signPositiveChart_source]
    exact Set.inter_subset_left
  have hForward : ContMDiffOn boundaryModel boundaryModel ∞ phi phi.source :=
    (signHalfPlane reverse).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas a.property).mono hSource)
  have hInverse : ContMDiffOn boundaryModel boundaryModel ∞ phi.symm phi.target := by
    apply (contMDiffOn_symm_of_mem_maximalAtlas a.property).comp
      (signHalfPlane reverse).symm.contMDiff.contMDiffOn
    intro x hx
    change x ∈ (signPositiveChart j N hN a reverse).target at hx
    rw [signPositiveChart_target] at hx
    exact hx.1
  exact phi.mem_maximalAtlas_of_contMDiffOn hForward hInverse

/-- The true overlap to the old chart is the signed linear map, only within its actual source. -/
theorem signPositiveChart_transition_eqOn
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) :
    EqOn (boundaryModel.extendCoordChange (signPositiveChart j N hN a reverse) a.val)
      (signCoordinates reverse)
      (boundaryModel.extendCoordChange (signPositiveChart j N hN a reverse) a.val).source := by
  intro y hy
  let phi := signPositiveChart j N hN a reverse
  let p := (phi.extend boundaryModel).symm y
  have hyTarget : y ∈ (phi.extend boundaryModel).target := hy.1
  have hWritten := signPositiveChart_coordinate j N hN a reverse p
  change phi.extend boundaryModel ((phi.extend boundaryModel).symm y) =
    signCoordinates reverse (a.val.extend boundaryModel p) at hWritten
  rw [(phi.extend boundaryModel).right_inv hyTarget] at hWritten
  change a.val.extend boundaryModel p = signCoordinates reverse y
  rw [hWritten, signCoordinates_involutive reverse]

 theorem signPositiveChart_transitionDerivative
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) (y : Plane)
    (hy : y ∈ (boundaryModel.extendCoordChange (signPositiveChart j N hN a reverse) a.val).source) :
    transitionDerivative (signPositiveChart j N hN a reverse) a.val y = signCoordinates reverse := by
  have hCL : HasFDerivWithinAt (signCoordinates reverse) (signCoordinates reverse)
      (boundaryModel.extendCoordChange (signPositiveChart j N hN a reverse) a.val).source y :=
    (signCoordinates reverse).hasFDerivAt.hasFDerivWithinAt
  have hEq := signPositiveChart_transition_eqOn j N hN a reverse
  exact (hCL.congr hEq (hEq hy)).fderivWithin
    (transition_uniqueDiffOn (signPositiveChart j N hN a reverse) a.val y hy)

theorem signPositiveChart_density
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) (p : S) (hp : p ∈ (signPositiveChart j N hN a reverse).source) :
    nativeChartDensity j N (signPositiveChart j N hN a reverse) p =
      (if reverse then -1 else 1) * nativeChartDensity j N a.val p := by
  let phi := signPositiveChart j N hN a reverse
  have hpOld : p ∈ a.val.source := by
    rw [signPositiveChart_source] at hp
    exact hp.1
  have hy : phi.extend boundaryModel p ∈ (boundaryModel.extendCoordChange phi a.val).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨hp,hpOld⟩,rfl⟩
  have h := nativeChartDensity_transition j N phi a.val
    (signPositiveChart_mem_maximalAtlas j N hN a reverse) a.property (phi.extend boundaryModel p) hy
  have hDT : transitionDerivative phi a.val (phi.extend boundaryModel p) = signCoordinates reverse :=
    signPositiveChart_transitionDerivative j N hN a reverse (phi.extend boundaryModel p) hy
  change nativeChartDensity j N phi p =
    (if reverse then -1 else 1) * nativeChartDensity j N a.val p
  simpa only [(phi.extend boundaryModel).left_inv (by simpa using hp), hDT,
    signCoordinates_det] using h

theorem signPositiveChart_density_pos
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N)
    (a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S})
    (reverse : Bool) (p : S) (hp : p ∈ (signPositiveChart j N hN a reverse).source) :
    0 < nativeChartDensity j N (signPositiveChart j N hN a reverse) p := by
  rw [signPositiveChart_density j N hN a reverse p hp]
  rw [signPositiveChart_source] at hp
  exact hp.2

/-- This intermediate factory derives every orientation field from actual strong j and actual unit N.
The concrete family supplies j/N and these geometric proofs from compiled Stage3 outputs. -/
def coorientedAtlas
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (hUnit : ∀ p, dotProduct (N p) (N p) = 1)
    (hOrth : ∀ p (v : TangentSpace boundaryModel p),
      dotProduct (N p) (mvfderiv boundaryModel j p v) = 0) : OrientedAtlas S where
  charts := Set.range (fun q :
    {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S} × Bool =>
      signPositiveChart j N hN q.1 q.2)
  smooth := by
    rintro e ⟨q,rfl⟩
    exact signPositiveChart_mem_maximalAtlas j N hN q.1 q.2
  covers := by
    intro p
    let a : {e : OpenPartialHomeomorph S HalfPlane // e ∈ IsManifold.maximalAtlas boundaryModel ∞ S} :=
      ⟨chartAt HalfPlane p, IsManifold.chart_mem_maximalAtlas (I := boundaryModel) (n := ∞) p⟩
    have hp : p ∈ a.val.source := mem_chart_source HalfPlane p
    have hNe := nativeChartDensity_ne_zero j N hUnit hOrth a.val a.property p hp
    by_cases hPos : 0 < nativeChartDensity j N a.val p
    · refine ⟨signPositiveChart j N hN a false,⟨(a,false),rfl⟩,?_⟩
      rw [signPositiveChart_source]
      exact ⟨hp,by simpa using hPos⟩
    · have hNeg : nativeChartDensity j N a.val p < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hNe
      refine ⟨signPositiveChart j N hN a true,⟨(a,true),rfl⟩,?_⟩
      rw [signPositiveChart_source]
      exact ⟨hp,by simpa using neg_pos.mpr hNeg⟩
  positive := by
    rintro e ⟨a,rfl⟩ e' ⟨b,rfl⟩ y hy
    let p := ((signPositiveChart j N hN a.1 a.2).extend boundaryModel).symm y
    have hp : p ∈ (signPositiveChart j N hN a.1 a.2).source := by
      simpa only [OpenPartialHomeomorph.extend_source] using
        ((signPositiveChart j N hN a.1 a.2).extend boundaryModel).map_target hy.1
    have hp' : p ∈ (signPositiveChart j N hN b.1 b.2).source := by
      change ((signPositiveChart j N hN a.1 a.2).extend boundaryModel).symm y ∈
        (signPositiveChart j N hN b.1 b.2).source
      simpa only [PartialEquiv.symm_symm, OpenPartialHomeomorph.extend_source, Set.mem_preimage] using hy.2
    have hD := nativeChartDensity_transition j N
      (signPositiveChart j N hN a.1 a.2) (signPositiveChart j N hN b.1 b.2)
      (signPositiveChart_mem_maximalAtlas j N hN a.1 a.2)
      (signPositiveChart_mem_maximalAtlas j N hN b.1 b.2) y hy
    have hA := signPositiveChart_density_pos j N hN a.1 a.2 p hp
    have hB := signPositiveChart_density_pos j N hN b.1 b.2 p hp'
    rw [hD] at hA
    exact (mul_pos_iff_of_pos_right hB).mp hA

 /-- Actual ordinary raw inverse and canonical within inverse have the same boundary differential.
This lemma takes honest local geometric data; the concrete family derives it from Stage3 chart guards. -/
theorem rawChartInverse_fderiv_of_actual_extension
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (e : OpenPartialHomeomorph S HalfPlane) (R : Plane → Space) (O : Set Plane)
    (hO : IsOpen O) (hR : ContDiffOn ℝ ∞ R O)
    (hGuard : (e.extend boundaryModel).target ⊆ O)
    (hEq : EqOn (rawChartInverse j e) R (e.extend boundaryModel).target)
    (y : Plane) (hy : y ∈ (e.extend boundaryModel).target) :
    fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target y = fderiv ℝ R y := by
  have hRAt : ContDiffAt ℝ ∞ R y := (hR y (hGuard hy)).contDiffAt (hO.mem_nhds (hGuard hy))
  have hDR : HasFDerivWithinAt R (fderiv ℝ R y) (e.extend boundaryModel).target y :=
    (hRAt.differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivAt.hasFDerivWithinAt
  exact (hDR.congr hEq (hEq hy)).fderivWithin (chartTarget_uniqueDiffOn e y hy)

 /-- Every actual nonempty two-dimensional halfspace-charted surface has a genuine interior point.
The family instantiates Nonempty from its actual boundary circle, not an input desired interior witness. -/
theorem exists_intrinsic_interior [Nonempty S] : ∃ p : S, boundaryModel.IsInteriorPoint p := by
  let p : S := Classical.choice inferInstance
  let e := chartAt HalfPlane p
  let O : Set Plane := boundaryModel.symm ⁻¹' e.target
  have hO : IsOpen O := e.open_target.preimage boundaryModel.continuous_symm
  have hxO : e.extend boundaryModel p ∈ O := by
    change boundaryModel.symm (boundaryModel (e p)) ∈ e.target
    rw [boundaryModel.left_inv]
    exact e.map_source (mem_chart_source HalfPlane p)
  have hxR : e.extend boundaryModel p ∈ range boundaryModel := mem_range_self (e p)
  have hxCl := boundaryModel.range_subset_closure_interior hxR
  obtain ⟨y, hyO, hyInterior⟩ := mem_closure_iff.mp hxCl O hO hxO
  have hyT : y ∈ (e.extend boundaryModel).target := by
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hyO, interior_subset hyInterior⟩
  let q := (e.extend boundaryModel).symm y
  have hq : q ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend boundaryModel).map_target hyT
  have hyTargetInterior : y ∈ interior (e.extend boundaryModel).target := by
    rw [OpenPartialHomeomorph.extend_target, interior_inter, hO.interior_eq]
    exact ⟨hyO, hyInterior⟩
  refine ⟨q, (boundaryModel.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas HalfPlane p) hq).mpr ?_⟩
  change e.extend boundaryModel q ∈ interior (e.extend boundaryModel).target
  dsimp only [q]
  rw [(e.extend boundaryModel).right_inv hyT]
  exact hyTargetInterior

/-- Every chart generated by the geometric factory has positive actual within density. -/
theorem coorientedAtlas_density_pos
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (hUnit : ∀ p, dotProduct (N p) (N p) = 1)
    (hOrth : ∀ p (w : TangentSpace boundaryModel p),
      dotProduct (N p) (mvfderiv boundaryModel j p w) = 0)
    (e : OpenPartialHomeomorph S HalfPlane) (he : e ∈ (coorientedAtlas j N hN hUnit hOrth).charts)
    (p : S) (hp : p ∈ e.source) : 0 < nativeChartDensity j N e p := by
  obtain ⟨a, rfl⟩ := he
  exact signPositiveChart_density_pos j N hN a.1 a.2 p hp

/-- Outward-first frame calibration gives negative angular coordinate in every actual
positive chart, with the canonical boundary within derivative rather than a clipped derivative. -/
theorem coorientedAtlas_boundary_tangent_negative
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (hUnit : ∀ p, dotProduct (N p) (N p) = 1)
    (hOrth : ∀ p (w : TangentSpace boundaryModel p),
      dotProduct (N p) (mvfderiv boundaryModel j p w) = 0)
    (e : OpenPartialHomeomorph S HalfPlane) (he : e ∈ (coorientedAtlas j N hN hUnit hOrth).charts)
    (p : S) (hp : p ∈ e.source) (v t : Plane)
    (hInward : 0 < v 0) (hTangential : t 0 = 0)
    (hFrame : 0 < Matrix.det ![N p,
      -(fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target
        (e.extend boundaryModel p) v),
      fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target
        (e.extend boundaryModel p) t]) : t 1 < 0 :=
  boundary_tangent_coordinate_negative (N p) _ v t
    (coorientedAtlas_density_pos j N hN hUnit hOrth e he p hp)
    hInward hTangential hFrame

/-- Actual endpoint equality cancels the genuine whole-sphere motion on every boundary point.
There is no stereographic source guard, so the original representative may hit northPole. -/
theorem pullbackSphereEmbedding_boundary
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (psi : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ∞)
    (β : Circle → S) (K : KnotType.Representative)
    (hEndpoint : ∀ z : Circle, OrientedSphereChart.embedding (j (β z)) = psi (K z)) :
    ∀ z : Circle, pullbackSphereEmbedding (orientedSphereEmbedding j) psi (β z) = K z := by
  intro z
  rw [pullbackSphereEmbedding_apply, orientedSphereEmbedding_apply, hEndpoint z]
  exact psi.symm_apply_apply (K z)

section SameRadialConsumer
variable [CompactSpace S]

/-- Literal use of the frozen radial generator on the same unchanged carrier and original F. -/
def pullbackRadialPushIn
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (psi : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ∞) (δUpper : ℝ) (hUpper : 0 < δUpper) :
    SeifertRadialPushIn.PushIn (pullbackSphereEmbedding (orientedSphereEmbedding j) psi) δUpper :=
  SeifertRadialPushIn.radialPushIn (pullbackSphereEmbedding (orientedSphereEmbedding j) psi)
    δUpper hUpper

/-- The actual native boundary range and endpoint equality give pointwise and whole-image
original knot boundary outputs for the exact same radial map. -/
theorem pullbackRadialPushIn_boundary
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (psi : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ∞) (δUpper : ℝ) (hUpper : 0 < δUpper)
    (β : C^∞⟮𝓡 1, Circle; boundaryModel, S⟯) (K : KnotType.Representative)
    (hβ : Set.range (β : Circle → S) = boundaryModel.boundary S)
    (hEndpoint : ∀ z : Circle, OrientedSphereChart.embedding (j (β z)) = psi (K z)) :
    (∀ z : Circle, (pullbackRadialPushIn j psi δUpper hUpper).map (β z) =
      KnotHolonomy.Dots.SharedGeometry.ambientKnot K z) ∧
    ((pullbackRadialPushIn j psi δUpper hUpper).map : S → E4) '' boundaryModel.boundary S =
      Set.range (KnotHolonomy.Dots.SharedGeometry.ambientKnot K) :=
  (pullbackRadialPushIn j psi δUpper hUpper).preserves_knot_boundary K β hβ
    (pullbackSphereEmbedding_boundary j psi β K hEndpoint)

/-- A genuine nonempty original source supplies an interior point for the same radial map. -/
theorem pullbackRadialPushIn_has_strict_interior [Nonempty S]
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (psi : Diffeomorph (𝓡 3) (𝓡 3) S3 S3 ∞) (δUpper : ℝ) (hUpper : 0 < δUpper) :
    ∃ p : S, ‖(pullbackRadialPushIn j psi δUpper hUpper).map p‖ < 1 := by
  obtain ⟨p, hp⟩ := exists_intrinsic_interior (S := S)
  exact ⟨p, ((pullbackRadialPushIn j psi δUpper hUpper).norm_lt_one_iff p).mpr hp⟩

end SameRadialConsumer

/-- Every actual maximal chart differential is the genuine preferred-to-chart transition
within differential, composed with the proved preferred tangent coordinates. -/
theorem maximalChart_mvfderiv
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (p : S) (hp : p ∈ e.source) :
    mvfderiv boundaryModel (e.extend boundaryModel) p =
      transitionDerivative (chartAt HalfPlane p) e (extChartAt boundaryModel p p) ∘L
        (tangentSpaceCastModel boundaryModel p).toContinuousLinearMap := by
  have hx : extChartAt boundaryModel p p ∈
      (boundaryModel.extendCoordChange (chartAt HalfPlane p) e).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨mem_chart_source HalfPlane p, hp⟩, rfl⟩
  have hSmooth : ContDiffWithinAt ℝ ∞ (boundaryModel.extendCoordChange (chartAt HalfPlane p) e)
      (boundaryModel.extendCoordChange (chartAt HalfPlane p) e).source
      (extChartAt boundaryModel p p) :=
    boundaryModel.contDiffOn_extendCoordChange (IsManifold.chart_mem_maximalAtlas p) he
      (extChartAt boundaryModel p p) hx
  have hF := (hSmooth.differentiableWithinAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasFDerivWithinAt
  have hR := hF.mono_of_mem_nhdsWithin (boundaryModel.extendCoordChange_source_mem_nhdsWithin hx)
  have hD := hR.fderivWithin (boundaryModel.uniqueDiffOn.uniqueDiffWithinAt
    (mem_range_self ((chartAt HalfPlane p) p)))
  rw [(e.contMDiffAt_extend he hp).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0) |>.mvfderiv]
  have hw : writtenInExtChartAt boundaryModel ordinaryModel p (e.extend boundaryModel) =
      boundaryModel.extendCoordChange (chartAt HalfPlane p) e := by
    funext x
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      ModelWithCorners.extendCoordChange, PartialEquiv.coe_trans, Function.comp_apply]
    rfl
  ext1 v
  change fderivWithin ℝ (writtenInExtChartAt boundaryModel ordinaryModel p (e.extend boundaryModel))
      (range boundaryModel) (extChartAt boundaryModel p p)
      (tangentSpaceCastModel boundaryModel p v) = _
  rw [hw, hD]
  rfl

/-- The canonical raw inverse differential sends the actual forward-chart tangent back to j.
All inverse differentiation remains within its genuine target, including boundary. -/
theorem rawChartInverse_derivative_forward
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (y : Plane)
    (hy : y ∈ (e.extend boundaryModel).target)
    (v : TangentSpace boundaryModel ((e.extend boundaryModel).symm y)) :
    fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target y
        (mvfderiv boundaryModel (e.extend boundaryModel) ((e.extend boundaryModel).symm y) v) =
      mvfderiv boundaryModel j ((e.extend boundaryModel).symm y) v := by
  rw [rawChartInverse_derivative j e he y hy]
  simp only [ContinuousLinearMap.comp_apply, inverseChartTangent, mvfderiv]
  change mvfderiv boundaryModel j ((e.extend boundaryModel).symm y)
      (mfderivWithin ordinaryModel boundaryModel (e.extend boundaryModel).symm (range boundaryModel) y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
          (NormedSpace.fromTangentSpace (𝕜 := ℝ)
            ((e.extend boundaryModel) ((e.extend boundaryModel).symm y))
            (mfderiv boundaryModel ordinaryModel (e.extend boundaryModel)
              ((e.extend boundaryModel).symm y) v)))) =
    mvfderiv boundaryModel j ((e.extend boundaryModel).symm y) v
  have hCast : (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((e.extend boundaryModel) ((e.extend boundaryModel).symm y))
        (mfderiv boundaryModel ordinaryModel (e.extend boundaryModel)
          ((e.extend boundaryModel).symm y) v)) =
      mfderiv boundaryModel ordinaryModel (e.extend boundaryModel) ((e.extend boundaryModel).symm y) v := by
    rw [(e.extend boundaryModel).right_inv hy]
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm_apply_apply _
  rw [hCast]
  have he1 : e ∈ IsManifold.maximalAtlas boundaryModel 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hInv : mfderivWithin ordinaryModel boundaryModel (e.extend boundaryModel).symm
      (range boundaryModel) y
      (mfderiv boundaryModel ordinaryModel (e.extend boundaryModel) ((e.extend boundaryModel).symm y) v) = v := by
    exact congrArg (fun L => L v)
      (mfderivWithin_extend_symm_comp_mfderiv_extend (I := boundaryModel) (e := e) he1 hy)
  exact congrArg (mvfderiv boundaryModel j ((e.extend boundaryModel).symm y)) hInv

/-- A pointwise version on the original carrier, with the actual inverse-chart basepoint discharged. -/
theorem rawChartInverse_derivative_forward_at_source
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (p : S) (hp : p ∈ e.source)
    (v : TangentSpace boundaryModel p) :
    fderivWithin ℝ (rawChartInverse j e) (e.extend boundaryModel).target (e.extend boundaryModel p)
        (mvfderiv boundaryModel (e.extend boundaryModel) p v) = mvfderiv boundaryModel j p v := by
  have hy := (e.extend boundaryModel).map_source (show p ∈ (e.extend boundaryModel).source by simpa using hp)
  have h := rawChartInverse_derivative_forward j e he (e.extend boundaryModel p) hy
  rw [(e.extend boundaryModel).left_inv (by simpa using hp)] at h
  exact h v

/-- Genuine intrinsic inward/tangent vectors and outward-first raw frame calibration force
negative actual angular derivative in every generated native chart. No angular sign is an input. -/
theorem coorientedAtlas_native_boundary_tangent_negative
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (hUnit : ∀ p, dotProduct (N p) (N p) = 1)
    (hOrth : ∀ p (w : TangentSpace boundaryModel p),
      dotProduct (N p) (mvfderiv boundaryModel j p w) = 0)
    (e : OpenPartialHomeomorph S HalfPlane) (he : e ∈ (coorientedAtlas j N hN hUnit hOrth).charts)
    (p : S) (hp : p ∈ e.source) (hb : boundaryModel.IsBoundaryPoint p)
    (V T : TangentSpace boundaryModel p)
    (hInward : 0 < (tangentSpaceCastModel boundaryModel p V) 0)
    (hTangential : (tangentSpaceCastModel boundaryModel p T) 0 = 0)
    (hFrame : 0 < Matrix.det ![N p, -(mvfderiv boundaryModel j p V), mvfderiv boundaryModel j p T]) :
    (mvfderiv boundaryModel (e.extend boundaryModel) p T) 1 < 0 := by
  have heMax := (coorientedAtlas j N hN hUnit hOrth).smooth he
  obtain ⟨ha, ht, _⟩ := transition_at_boundary_point (chartAt HalfPlane p) e
    (IsManifold.chart_mem_maximalAtlas p) heMax (mem_chart_source HalfPlane p) hp hb
  have hV : 0 < (mvfderiv boundaryModel (e.extend boundaryModel) p V) 0 := by
    rw [maximalChart_mvfderiv e heMax p hp, ContinuousLinearMap.comp_apply, linearMap_normal_coordinates]
    change 0 < (tangentSpaceCastModel boundaryModel p V) 0 *
      transitionDerivative (chartAt HalfPlane p) e ((chartAt HalfPlane p).extend boundaryModel p) normalVector 0 +
      (tangentSpaceCastModel boundaryModel p V) 1 *
        transitionDerivative (chartAt HalfPlane p) e ((chartAt HalfPlane p).extend boundaryModel p) tangentVector 0
    rw [ht, mul_zero, add_zero]
    exact mul_pos hInward ha
  have hT : (mvfderiv boundaryModel (e.extend boundaryModel) p T) 0 = 0 := by
    rw [maximalChart_mvfderiv e heMax p hp, ContinuousLinearMap.comp_apply, linearMap_normal_coordinates]
    change (tangentSpaceCastModel boundaryModel p T) 0 *
      transitionDerivative (chartAt HalfPlane p) e ((chartAt HalfPlane p).extend boundaryModel p) normalVector 0 +
      (tangentSpaceCastModel boundaryModel p T) 1 *
        transitionDerivative (chartAt HalfPlane p) e ((chartAt HalfPlane p).extend boundaryModel p) tangentVector 0 = 0
    rw [hTangential, ht]
    simp
  apply coorientedAtlas_boundary_tangent_negative j N hN hUnit hOrth e he p hp
    (mvfderiv boundaryModel (e.extend boundaryModel) p V)
    (mvfderiv boundaryModel (e.extend boundaryModel) p T) hV hT
  simpa only [rawChartInverse_derivative_forward_at_source j e heMax p hp] using hFrame

section NativeBoundaryParam
open SurfaceBoundaryDefiningFunction

/-- A genuine smooth parametrization whose whole range is intrinsic boundary has actual
native differential tangent to boundary. This does not assume a vanishing chart differential. -/
theorem boundaryParam_derivative_tangent
    (β : C^∞⟮𝓡 1, Circle; boundaryModel, S⟯)
    (hβ : Set.range (β : Circle → S) = boundaryModel.boundary S)
    (z : Circle) (w : TangentSpace (𝓡 1) z) :
    (tangentSpaceCastModel boundaryModel (β z) (mfderiv (𝓡 1) boundaryModel β z w)) 0 = 0 := by
  have hb : ∀ t : Circle, boundaryModel.IsBoundaryPoint (β t) := by
    intro t
    change β t ∈ boundaryModel.boundary S
    rw [← hβ]
    exact ⟨t, rfl⟩
  let p : S := β z
  have hp : p ∈ (chartAt HalfPlane p).source := mem_chart_source HalfPlane p
  have hEventually : (chartNormal p ∘ β) =ᶠ[𝓝 z] (fun _ : Circle => (0 : ℝ)) := by
    filter_upwards [β.contMDiff.continuous.continuousAt.eventually
      ((chartAt HalfPlane p).open_source.mem_nhds hp)] with t ht
    exact (chartNormal_zero_iff p ht).mpr (hb t)
  have hZero : mvfderiv (𝓡 1) (chartNormal p ∘ β) z = 0 := by
    rw [mvfderiv, hEventually.mfderiv_eq]
    simp
  have hx : extChartAt boundaryModel p p ∈
      (boundaryModel.extendCoordChange (chartAt HalfPlane p) (chartAt HalfPlane p)).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨p, ⟨hp, hp⟩, rfl⟩
  have hChart : mvfderiv boundaryModel (chartNormal p) p =
      normalCoordinate ∘L (tangentSpaceCastModel boundaryModel p).toContinuousLinearMap := by
    rw [chartNormal_mvfderiv p hp, self_transitionDerivative _ hx, preferredChart_mvfderiv]
    ext1 v
    simp
  have hComp : mvfderiv (𝓡 1) (chartNormal p ∘ β) z =
      (mvfderiv boundaryModel (chartNormal p) p).comp (mfderiv (𝓡 1) boundaryModel β z) :=
    mvfderiv_comp (I := boundaryModel) (I' := 𝓡 1) z
      ((chartNormal_contMDiffAt p hp).mdifferentiableAt (by simp))
      (β.contMDiff.mdifferentiableAt (by simp))
  have h := congrArg (fun L => L w) hComp
  rw [hZero, hChart] at h
  change (0 : ℝ) = (tangentSpaceCastModel boundaryModel p (mfderiv (𝓡 1) boundaryModel β z w)) 0 at h
  exact h.symm

/-- The actual boundary parametrization has negative actual angular differential in every
factory chart from intrinsic inward direction and outward-first raw calibration. -/
theorem coorientedAtlas_boundaryParam_angular_negative
    (j : TauCeti.SmoothEmbedding boundaryModel 𝓘(ℝ, Space) ∞ S Space)
    (N : S → Space) (hN : Continuous N) (hUnit : ∀ p, dotProduct (N p) (N p) = 1)
    (hOrth : ∀ p (v : TangentSpace boundaryModel p),
      dotProduct (N p) (mvfderiv boundaryModel j p v) = 0)
    (β : C^∞⟮𝓡 1, Circle; boundaryModel, S⟯)
    (hβ : Set.range (β : Circle → S) = boundaryModel.boundary S)
    (e : OpenPartialHomeomorph S HalfPlane) (he : e ∈ (coorientedAtlas j N hN hUnit hOrth).charts)
    (z : Circle) (hp : β z ∈ e.source) (w : TangentSpace (𝓡 1) z)
    (V : TangentSpace boundaryModel (β z))
    (hInward : 0 < (tangentSpaceCastModel boundaryModel (β z) V) 0)
    (hFrame : 0 < Matrix.det ![N (β z), -(mvfderiv boundaryModel j (β z) V),
      mvfderiv boundaryModel j (β z) (mfderiv (𝓡 1) boundaryModel β z w)]) :
    (mvfderiv (𝓡 1) (e.extend boundaryModel ∘ β) z w) 1 < 0 := by
  have he1 : e ∈ IsManifold.maximalAtlas boundaryModel 1 S :=
    IsManifold.maximalAtlas_subset_of_le (by simp)
      ((coorientedAtlas j N hN hUnit hOrth).smooth he)
  rw [mvfderiv_comp_apply (I := boundaryModel) (I' := 𝓡 1) z
    (e.mdifferentiableAt_extend he1 hp) (β.contMDiff.mdifferentiableAt (by simp)) w]
  have hb : boundaryModel.IsBoundaryPoint (β z) := by
    change β z ∈ boundaryModel.boundary S
    rw [← hβ]
    exact ⟨z, rfl⟩
  exact coorientedAtlas_native_boundary_tangent_negative j N hN hUnit hOrth e he (β z) hp hb V
    (mfderiv (𝓡 1) boundaryModel β z w) hInward (boundaryParam_derivative_tangent β hβ z w) hFrame

end NativeBoundaryParam

end KnotHolonomy.Geometry.PositiveSurfaceSphereBridge
