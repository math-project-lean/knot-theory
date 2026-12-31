import KnotHolonomy.Family.DoubleTwistComplementPushout
import KnotHolonomy.Family.KnotTubeInverseNormalDifferential
import KnotHolonomy.Family.DoubleTwistProjectionRegular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual full-source raw parallel data for the positive double-twist family.
The boundary homotopy and based comparison are developed from the existing
actual tube; no blackboard identification or desired word is supplied as an input. -/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff InnerProductSpace
set_option maxHeartbeats 150000
namespace KnotHolonomy.Family.DoubleTwistBoundaryLongitudeTrace
open SmoothTwistBox DoubleTwistCurve DoubleTwistProjection DoubleTwistComplementCover
open DoubleTwistCutOrientation DoubleTwistCutMeridians DoubleTwistCutMeridianLocalWinding
open DoubleTwistCutMeridianComparison
open KnotNormalFrame KnotNormalTwoFrame KnotNormalOrientation KnotTubeMap KnotTubularNeighborhood
open KnotTubeInverseNormalDifferential KnotExteriorPolarCoordinates KnotBoundaryTorus
open KnotExteriorPeripheralLoops KnotHolonomy.Geometry
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence

/-- The actual angular derivative of the literal existing spatial curve. -/
def rawAngularTangent (m : ℕ) (s : Circle) : Space :=
  deriv (fun t : ℝ => circleCurve m (s * Circle.exp t)) 0

set_option backward.isDefEq.respectTransparency false in
private theorem angularDerivative_contMDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Circle → E) (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ f) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (fun s => deriv (fun t : ℝ => f (s * Circle.exp t)) 0) := by
  let F : Circle → ℝ → E := fun s t => f (s * Circle.exp t)
  have hF : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (uncurry F) :=
    hf.comp (contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd))
  intro s
  have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
    (J := 𝓡 1) (m := ∞) (n := ∞) F (fun _ => (0 : ℝ))
    (hF (s, 0)) contMDiffAt_const (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, inCoordinates_tangent_bundle_core_model_space] at hd
  have he : (fun x => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (F x) 0) =
      (fun x => fderiv ℝ (F x) 0) := by
    funext x
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he] at hd
  convert hd.clm_apply (contMDiffAt_const (c := (1 : ℝ))) using 1
  rfl

theorem rawAngularTangent_contMDiff (m : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (rawAngularTangent m) :=
  angularDerivative_contMDiff (circleCurve m) (circleCurve_smooth m)

theorem rawAngularTangent_hasDerivAt (m : ℕ) (s : Circle) :
    HasDerivAt (fun t : ℝ => circleCurve m (s * Circle.exp t)) (rawAngularTangent m s) 0 := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞
      (fun t : ℝ => circleCurve m (s * Circle.exp t)) :=
    (circleCurve_smooth m).comp (contMDiff_const.mul contMDiff_circleExp)
  exact (h.contDiff.differentiable (by simp) 0).hasDerivAt

/-- The literal xy angular tangent is the projection of the actual three-coordinate tangent. -/
theorem rawAngularTangent_projection (m : ℕ) (s : Circle) :
    PlanarLift.projection (rawAngularTangent m s) =
      KnotHolonomy.Unknotting.DiagramEquivalence.angularTangent (projectedCurve m) s := by
  have hp := PlanarLift.projection.hasFDerivAt.comp_hasDerivAt 0 (rawAngularTangent_hasDerivAt m s)
  have hq := FiniteDiagramCrossings.angularTangent_hasDerivAt (projectedCurve_smooth m) s
  exact hp.unique hq

/-- Global literal xy nonvanishing comes from the frozen actual regular projection. -/
theorem rawProjectedAngularTangent_ne (m : ℕ) (s : Circle) :
    PlanarLift.projection (rawAngularTangent m s) ≠ 0 := by
  rw [rawAngularTangent_projection]
  exact (DoubleTwistProjectionRegular.actualRegular m).velocity_nonzero s

/-- Raw projected-perpendicular direction. No max-norm normalization is introduced. -/
def diagramDirection (m : ℕ) (s : Circle) : Space :=
  ![-rawAngularTangent m s 1, rawAngularTangent m s 0, 0]

theorem diagramDirection_contMDiff (m : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (diagramDirection m) := by
  apply contMDiff_pi_space.2
  intro i
  fin_cases i
  · exact ((ContinuousLinearMap.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contMDiff.comp (rawAngularTangent_contMDiff m)).neg
  · exact (ContinuousLinearMap.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contMDiff.comp (rawAngularTangent_contMDiff m)
  · exact contMDiff_const

theorem diagramDirection_ne (m : ℕ) (s : Circle) : diagramDirection m s ≠ 0 := by
  intro h
  have h1 : rawAngularTangent m s 1 = 0 := by
    have hh := congrArg (fun v : Space => v 0) h
    simpa [diagramDirection] using hh
  have h0 : rawAngularTangent m s 0 = 0 := by
    have hh := congrArg (fun v : Space => v 1) h
    simpa [diagramDirection] using hh
  apply rawProjectedAngularTangent_ne m s
  ext i
  fin_cases i <;> simp [PlanarLift.projection, h0, h1]

/-- Actual raw offset family, with δ remaining an explicit parameter. -/
def rawParallel (m : ℕ) (δ : ℝ) (s : Circle) : Space :=
  circleCurve m s + δ • diagramDirection m s

@[simp] theorem rawParallel_zero (m : ℕ) (s : Circle) : rawParallel m 0 s = circleCurve m s := by
  simp [rawParallel]

theorem rawParallel_contMDiff (m : ℕ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) ∞ (fun q : Circle × ℝ => rawParallel m q.2 q.1) :=
  ((circleCurve_smooth m).comp contMDiff_fst).add
    (contMDiff_snd.smul ((diagramDirection_contMDiff m).comp contMDiff_fst))

/-- Exact actual positive chart image of the raw parallel family. -/
def positiveParallel (m : ℕ) (δ : ℝ) (s : Circle) : SphereChart.S3 :=
  OrientedSphereChart.embedding (rawParallel m δ s)

@[simp] theorem positiveParallel_zero (m : ℕ) (s : Circle) :
    positiveParallel m 0 s = positiveRepresentative m s := by
  simp only [positiveParallel, rawParallel_zero]
  rfl

theorem positiveParallel_contMDiff (m : ℕ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (fun q : Circle × ℝ => positiveParallel m q.2 q.1) :=
  OrientedSphereChart.embedding.contMDiff.comp (rawParallel_contMDiff m)

/-- Concrete normal-plane candidate velocity, using the actual positive chart differential. -/
def diagramNormalVelocity (m : ℕ) (s : Circle) : E2 :=
  normalProjection (positiveRepresentative m) s
    (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s))

/-- Exact actual angular chain rule before projecting to the normal plane. -/
theorem positiveAngularTangent_eq (m : ℕ) (s : Circle) :
    KnotNormalFrame.angularTangent (positiveRepresentative m) s =
      fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (rawAngularTangent m s) := by
  have hd := (OrientedSphereChart.hasFDerivAt_ambientMap (circleCurve m s)).comp_hasDerivAt_of_eq
    (0 : ℝ) (rawAngularTangent_hasDerivAt m s) (by simp)
  change deriv (fun t : ℝ => OrientedSphereChart.ambientMap (circleCurve m (s * Circle.exp t))) 0 = _
  simpa only [Function.comp_def, OrientedSphereChart.fderiv_ambientMap] using hd.deriv

private theorem chartDerivative_decomposition (x v : Space) :
    fderiv ℝ OrientedSphereChart.ambientMap x v =
      v 0 • fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 0 1) +
      v 1 • fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 1 1) +
      v 2 • fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 2 1) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
    ext i
    fin_cases i <;> simp
  rw [hv]
  simp

private theorem horizontalChartFrame_det (x t : Space) :
    (rowFrame (OrientedSphereChart.ambientMap x)
      (fderiv ℝ OrientedSphereChart.ambientMap x t)
      (fderiv ℝ OrientedSphereChart.ambientMap x ![-t 1, t 0, 0])
      (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 2 1))).det =
      (t 0 ^ 2 + t 1 ^ 2) * (4 / (OrientedSphereChart.squaredRadius x + 4)) ^ 3 := by
  let A := OrientedSphereChart.outwardFirstFrame x
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, t 0, t 1, t 2;
       0, -t 1, t 0, 0;
       0, 0, 0, 1]
  have hm : rowFrame (OrientedSphereChart.ambientMap x)
      (fderiv ℝ OrientedSphereChart.ambientMap x t)
      (fderiv ℝ OrientedSphereChart.ambientMap x ![-t 1, t 0, 0])
      (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single 2 1)) = C * A := by
    ext i j
    fin_cases i
    · simp [C, A, rowFrame, Matrix.mul_apply, Fin.sum_univ_succ,
        OrientedSphereChart.outwardFirstFrame]
    · simpa [C, A, rowFrame, Matrix.mul_apply, Fin.sum_univ_succ,
        OrientedSphereChart.outwardFirstFrame, add_assoc] using
        congrArg (fun w : E4 => w j) (chartDerivative_decomposition x t)
    · simpa [C, A, rowFrame, Matrix.mul_apply, Fin.sum_univ_succ,
        OrientedSphereChart.outwardFirstFrame, add_assoc] using
        congrArg (fun w : E4 => w j) (chartDerivative_decomposition x ![-t 1, t 0, 0])
    · simp [C, A, rowFrame, Matrix.mul_apply, Fin.sum_univ_succ,
        OrientedSphereChart.outwardFirstFrame]
  have h0 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = (1 : Fin 4) := by decide
  have h1 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by decide
  have h2 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
  have hc : C.det = t 0 ^ 2 + t 1 ^ 2 := by
    rw [Matrix.det_succ_row C (0 : Fin 4)]
    simp [C, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, h0, h1, h2]
    ring
  rw [hm, Matrix.det_mul, hc]
  exact congrArg (fun d => (t 0 ^ 2 + t 1 ^ 2) * d) (OrientedSphereChart.outwardFirstFrame_det x)

theorem rawProjectedSpeed_sq_pos (m : ℕ) (s : Circle) :
    0 < rawAngularTangent m s 0 ^ 2 + rawAngularTangent m s 1 ^ 2 := by
  have hn := rawProjectedAngularTangent_ne m s
  have hle : 0 ≤ rawAngularTangent m s 0 ^ 2 + rawAngularTangent m s 1 ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply lt_of_le_of_ne hle
  intro h
  have h0sq : rawAngularTangent m s 0 ^ 2 = 0 := by nlinarith [sq_nonneg (rawAngularTangent m s 1)]
  have h1sq : rawAngularTangent m s 1 ^ 2 = 0 := by nlinarith [sq_nonneg (rawAngularTangent m s 0)]
  have h0 : rawAngularTangent m s 0 = 0 := sq_eq_zero_iff.mp h0sq
  have h1 : rawAngularTangent m s 1 = 0 := sq_eq_zero_iff.mp h1sq
  apply hn
  ext i
  fin_cases i <;> simp [PlanarLift.projection, h0, h1]

/-- The actual positive chart and actual tangent give the transverse diagram frame determinant. -/
theorem diagramFrame_det (m : ℕ) (s : Circle) :
    (rowFrame (ambientPosition (positiveRepresentative m) s)
      (KnotNormalFrame.angularTangent (positiveRepresentative m) s)
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s))
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (Pi.single 2 1))).det =
      (rawAngularTangent m s 0 ^ 2 + rawAngularTangent m s 1 ^ 2) *
        (4 / (OrientedSphereChart.squaredRadius (circleCurve m s) + 4)) ^ 3 := by
  have hp : ambientPosition (positiveRepresentative m) s = OrientedSphereChart.ambientMap (circleCurve m s) := rfl
  rw [hp, positiveAngularTangent_eq]
  exact horizontalChartFrame_det (circleCurve m s) (rawAngularTangent m s)

theorem diagramFrame_det_pos (m : ℕ) (s : Circle) :
    0 < (rowFrame (ambientPosition (positiveRepresentative m) s)
      (KnotNormalFrame.angularTangent (positiveRepresentative m) s)
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s))
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (Pi.single 2 1))).det := by
  rw [diagramFrame_det]
  exact mul_pos (rawProjectedSpeed_sq_pos m s)
    (pow_pos (div_pos (by norm_num) (OrientedSphereChart.denominator_pos _)) 3)

/-- Genuine nonzero actual normal projection, independently of the chosen frozen frame. -/
theorem diagramNormalVelocity_ne (m : ℕ) (s : Circle) : diagramNormalVelocity m s ≠ 0 := by
  intro h
  have hd := ambientFrame_normalMinor_det (positiveRepresentative m) s
    (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s))
    (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (Pi.single 2 1))
  have hz : (normalMinor (positiveRepresentative m) s
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s))
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (Pi.single 2 1))).det = 0 := by
    change normalProjection (positiveRepresentative m) s
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s)) = 0 at h
    rw [Matrix.det_fin_two]
    change normalProjection (positiveRepresentative m) s
      (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s)) 0 *
        normalProjection (positiveRepresentative m) s
          (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (Pi.single 2 1)) 1 -
      normalProjection (positiveRepresentative m) s
        (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (Pi.single 2 1)) 0 *
          normalProjection (positiveRepresentative m) s
            (fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s)) 1 = 0
    rw [h]
    simp
  rw [hz, mul_zero] at hd
  exact (ne_of_gt (diagramFrame_det_pos m s)) hd

private theorem actualNormalProjection_expand (K : KnotType.Representative) (s : Circle) (v : E4) :
    normalProjection K s v =
      ⟪unitNormal K s, v⟫_ℝ • KnotTubeOrientation.normalBasisZero +
      ⟪secondNormal K s, v⟫_ℝ • KnotTubeOrientation.normalBasisOne := by
  ext i
  fin_cases i <;>
    simp [KnotTubeOrientation.normalBasisZero, KnotTubeOrientation.normalBasisOne]

private theorem actualInner_contMDiff {f g : Circle → E4}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ f)
    (hg : ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ g) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun s => ⟪f s, g s⟫_ℝ) :=
  (contDiff_inner (𝕜 := ℝ) (E := E4)).comp_contMDiff (hf.prodMk_space hg)

theorem diagramChartVelocity_contMDiff (m : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞
      (fun s => fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s)) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ OrientedSphereChart.ambientMap) :=
    OrientedSphereChart.ambientMap_contDiff.fderiv_right (by simp)
  exact (hd.contMDiff.comp (circleCurve_smooth m)).clm_apply (diagramDirection_contMDiff m)

theorem diagramNormalVelocity_contMDiff (m : ℕ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (diagramNormalVelocity m) := by
  have hn := actualInner_contMDiff (unitNormal_contMDiff (positiveRepresentative m))
    (diagramChartVelocity_contMDiff m)
  have hs := actualInner_contMDiff (secondNormal_contMDiff (positiveRepresentative m))
    (diagramChartVelocity_contMDiff m)
  have h0 : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun s =>
      ⟪unitNormal (positiveRepresentative m) s,
        fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s)⟫_ℝ •
          KnotTubeOrientation.normalBasisZero) := hn.smul contMDiff_const
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, E2) ∞ (fun s =>
      ⟪secondNormal (positiveRepresentative m) s,
        fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s)⟫_ℝ •
          KnotTubeOrientation.normalBasisOne) := hs.smul contMDiff_const
  have h := h0.add h1
  convert h using 1
  funext s
  exact actualNormalProjection_expand (positiveRepresentative m) s _

/-- Actual nonzero normal velocity as a continuous map, with its proof discharged. -/
def diagramNormalVelocityMap (m : ℕ) : C(Circle, NonzeroPlane) :=
  ⟨fun s => ⟨diagramNormalVelocity m s, diagramNormalVelocity_ne m s⟩,
    (diagramNormalVelocity_contMDiff m).continuous.subtype_mk _⟩

/-- Literal actual boundary graph; source longitude remains exactly s. -/
def diagramBoundaryGraph (m : ℕ) : C(Circle, TorusSource) :=
  ⟨fun s => (s, polarAngle (diagramNormalVelocityMap m s)),
    continuous_id.prodMk (polarAngle_contMDiff.continuous.comp (diagramNormalVelocityMap m).continuous)⟩

@[simp] theorem diagramBoundaryGraph_first (m : ℕ) (s : Circle) :
    (diagramBoundaryGraph m s).1 = s := rfl

/-- Actual disk through the actual zero section; its real axis is the raw parallel family. -/
def diagramDisk (m : ℕ) (s : Circle) (z : ℂ) : SphereChart.S3 := positiveParallel m z.re s

private theorem actualRealSlice_contMDiff (f : Circle × ℝ → SphereChart.S3)
    (hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f) (s : Circle) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z : ℂ => f (s, z.re)) := by
  have hp : ContMDiff 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℂ => (s, z.re)) :=
    contMDiff_const.prodMk Complex.reCLM.contMDiff
  exact hf.comp hp

theorem diagramDisk_contMDiff (m : ℕ) (s : Circle) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (diagramDisk m s) :=
  actualRealSlice_contMDiff (fun q => positiveParallel m q.2 q.1) (positiveParallel_contMDiff m) s

@[simp] theorem diagramDisk_zero (m : ℕ) (s : Circle) :
    diagramDisk m s 0 = tubeMap (positiveRepresentative m) (s, (0 : E2)) := by
  simp [diagramDisk]

set_option backward.isDefEq.respectTransparency false in
theorem diagramDiskAmbient_fderiv_real (m : ℕ) (s : Circle) :
    fderiv ℝ ((Subtype.val : SphereChart.S3 → E4) ∘ diagramDisk m s) 0 (1 : ℂ) =
      fderiv ℝ OrientedSphereChart.ambientMap (circleCurve m s) (diagramDirection m s) := by
  let L : ℂ →L[ℝ] Space := Complex.reCLM.smulRight (diagramDirection m s)
  have hl : HasFDerivAt (fun z : ℂ => circleCurve m s + z.re • diagramDirection m s) L 0 := by
    convert (hasFDerivAt_const (circleCurve m s) (0 : ℂ)).add L.hasFDerivAt using 1
    · funext z
      rfl
    · simp
  have ho : HasFDerivAt OrientedSphereChart.ambientMap
      (OrientedSphereChart.ambientDerivative (circleCurve m s))
        ((fun z : ℂ => circleCurve m s + z.re • diagramDirection m s) 0) := by
    simpa using OrientedSphereChart.hasFDerivAt_ambientMap (circleCurve m s)
  have hd := ho.comp 0 hl
  have he := congrArg (fun A : ℂ →L[ℝ] E4 => A 1) hd.fderiv
  simpa [L, diagramDisk, positiveParallel, rawParallel, Function.comp_def,
    OrientedSphereChart.fderiv_ambientMap, OrientedSphereChart.ambientMap] using he

/-- The candidate velocity is proved to be the actual existing inverse-normal derivative. -/
theorem diagramNormalVelocity_fderiv (m : ℕ) (s : Circle) :
    fderiv ℝ (normalInverse (positiveRepresentative m) ∘ diagramDisk m s) 0 (1 : ℂ) =
      diagramNormalVelocity m s := by
  have h := normalInverse_comp_fderiv (positiveRepresentative m) s (diagramDisk m s)
    (diagramDisk_contMDiff m s 0) (diagramDisk_zero m s)
  have hh := congrArg (fun L : ℂ →L[ℝ] E2 => L 1) h
  change fderiv ℝ (normalInverse (positiveRepresentative m) ∘ diagramDisk m s) 0 (1 : ℂ) =
    normalProjection (positiveRepresentative m) s
      (fderiv ℝ ((Subtype.val : SphereChart.S3 → E4) ∘ diagramDisk m s) 0 (1 : ℂ)) at hh
  rw [diagramDiskAmbient_fderiv_real] at hh
  exact hh

/-- Actual parameter domain on which the existing inverse tube is smooth. -/
def normalParameterDomain (m : ℕ) : Set (Circle × ℝ) :=
  {q | positiveParallel m q.2 q.1 ∈ (tubularHomeomorph (positiveRepresentative m)).target}

theorem normalParameterDomain_isOpen (m : ℕ) : IsOpen (normalParameterDomain m) :=
  (tubularHomeomorph (positiveRepresentative m)).open_target.preimage
    (positiveParallel_contMDiff m).continuous

theorem normalParameterDomain_zero (m : ℕ) (s : Circle) :
    (s, (0 : ℝ)) ∈ normalParameterDomain m := by
  let K := positiveRepresentative m
  have hx : (s, (0 : E2)) ∈ (tubularHomeomorph K).source := by
    change ‖(0 : E2)‖ < tubeRadius K
    simpa using tubeRadius_pos K
  have hy := (tubularHomeomorph K).map_source hx
  change tubeMap K (s, (0 : E2)) ∈ (tubularHomeomorph K).target at hy
  change positiveParallel m 0 s ∈ (tubularHomeomorph K).target
  rw [positiveParallel_zero]
  simpa only [tubeMap_zero] using hy

private theorem compactCircle_parameter_strip (U : Set (Circle × ℝ)) (hU : IsOpen U)
    (h0 : ∀ s : Circle, (s, (0 : ℝ)) ∈ U) :
    ∃ ε > 0, ∀ (s : Circle) (t : ℝ), |t| ≤ ε → (s, t) ∈ U := by
  have hc : IsCompact ((univ : Set Circle).prod ({0} : Set ℝ)) :=
    isCompact_univ.prod isCompact_singleton
  have hs : (univ : Set Circle).prod ({0} : Set ℝ) ⊆ U := by
    rintro ⟨s, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact h0 s
  obtain ⟨r, hr, hsub⟩ := hc.exists_thickening_subset_open hU hs
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro s t ht
  apply hsub
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(s, (0 : ℝ)), ⟨mem_univ s, by simp⟩, ?_⟩
  simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt ht (half_lt_self hr)

/-- A proved uniform tube strip; every sufficiently small δ remains available. -/
theorem exists_normalParameterRadius (m : ℕ) :
    ∃ ε > 0, ∀ (s : Circle) (t : ℝ), |t| ≤ ε → (s, t) ∈ normalParameterDomain m :=
  compactCircle_parameter_strip (normalParameterDomain m) (normalParameterDomain_isOpen m)
    (normalParameterDomain_zero m)

def normalCoordinatesFamily (m : ℕ) (q : Circle × ℝ) : E2 :=
  normalInverse (positiveRepresentative m) (positiveParallel m q.2 q.1)

@[simp] theorem normalCoordinatesFamily_zero (m : ℕ) (s : Circle) :
    normalCoordinatesFamily m (s, 0) = 0 := by
  rw [normalCoordinatesFamily, positiveParallel_zero]
  rw [← tubeMap_zero (positiveRepresentative m) s]
  exact normalInverse_tube_zero _ _

theorem normalCoordinatesFamily_contMDiffOn (m : ℕ) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞
      (normalCoordinatesFamily m) (normalParameterDomain m) :=
  (normalInverse_contMDiffOn (positiveRepresentative m)).comp
    (positiveParallel_contMDiff m).contMDiffOn (fun _ h => h)

/-- Actual derivative in the real offset parameter, on its genuine tube domain. -/
def normalParameterDerivative (m : ℕ) (q : Circle × ℝ) : E2 :=
  deriv (fun t : ℝ => normalCoordinatesFamily m (q.1, t)) q.2

private theorem normalCoordinates_slice_contMDiffAt (m : ℕ) (q : Circle × ℝ)
    (hq : q ∈ normalParameterDomain m) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ∞
      (fun t : ℝ => normalCoordinatesFamily m (q.1, t)) q.2 := by
  have hf : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞ (normalCoordinatesFamily m) q := (normalCoordinatesFamily_contMDiffOn m).contMDiffAt
    ((normalParameterDomain_isOpen m).mem_nhds hq)
  have hp : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun t : ℝ => (q.1, t)) q.2 := contMDiffAt_const.prodMk contMDiffAt_id
  convert hf.comp q.2 hp using 1
  rfl

theorem normalCoordinatesFamily_hasDerivAt (m : ℕ) (q : Circle × ℝ)
    (hq : q ∈ normalParameterDomain m) :
    HasDerivAt (fun t : ℝ => normalCoordinatesFamily m (q.1, t))
      (normalParameterDerivative m q) q.2 :=
  ((normalCoordinates_slice_contMDiffAt m q hq).contDiffAt.differentiableAt (by simp)).hasDerivAt

set_option backward.isDefEq.respectTransparency false in
theorem normalParameterDerivative_contMDiffAt (m : ℕ) (q : Circle × ℝ)
    (hq : q ∈ normalParameterDomain m) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞
      (normalParameterDerivative m) q := by
  let F : (Circle × ℝ) → ℝ → E2 := fun p t => normalCoordinatesFamily m (p.1, t)
  have hf : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ∞ (normalCoordinatesFamily m) q := (normalCoordinatesFamily_contMDiffOn m).contMDiffAt
    ((normalParameterDomain_isOpen m).mem_nhds hq)
  have hp : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (fun p : (Circle × ℝ) × ℝ => (p.1.1, p.2)) (q, q.2) :=
    (contMDiffAt_fst.comp (q, q.2) contMDiffAt_fst).prodMk contMDiffAt_snd
  have hF : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, E2) ∞ (uncurry F) (q, q.2) := hf.comp (q, q.2) hp
  have hd := ContMDiffAt.mfderiv (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E2))
    (J := (𝓡 1).prod 𝓘(ℝ, ℝ)) (m := ∞) (n := ∞) F (fun p => p.2)
    hF contMDiffAt_snd (by simp)
  simp +unfoldPartialApp only [inTangentCoordinates, inCoordinates_tangent_bundle_core_model_space] at hd
  have he : (fun p => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (F p) p.2) =
      (fun p => fderiv ℝ (F p) p.2) := by
    funext p
    rw [mfderiv_eq_fderiv]
    rfl
  rw [he] at hd
  convert hd.clm_apply (contMDiffAt_const (c := (1 : ℝ))) using 1
  rfl

theorem normalParameterDerivative_continuousOn (m : ℕ) :
    ContinuousOn (normalParameterDerivative m) (normalParameterDomain m) :=
  fun q hq => (normalParameterDerivative_contMDiffAt m q hq).continuousAt.continuousWithinAt

theorem normalParameterDerivative_zero (m : ℕ) (s : Circle) :
    normalParameterDerivative m (s, 0) = diagramNormalVelocity m s := by
  have hdisk : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞
      (normalInverse (positiveRepresentative m) ∘ diagramDisk m s) 0 :=
    ((normalInverse_contMDiffOn (positiveRepresentative m)).contMDiffAt
      ((tubularHomeomorph (positiveRepresentative m)).open_target.mem_nhds
        (normalParameterDomain_zero m s))).comp 0 (diagramDisk_contMDiff m s 0)
  have hf := (hdisk.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have h := hf.comp_hasDerivAt (f := fun t : ℝ => (t : ℂ)) 0 hi
  rw [diagramNormalVelocity_fderiv] at h
  exact h.deriv

/-- The actual open error-and-radius domain. The final bound includes the frozen j0 access radius. -/
def parallelGoodDomain (m : ℕ) : Set (Circle × ℝ) :=
  {q | q ∈ normalParameterDomain m ∧
    ‖normalParameterDerivative m q - diagramNormalVelocity m q.1‖ < ‖diagramNormalVelocity m q.1‖ / 2 ∧
    |q.2| * ‖diagramNormalVelocity m q.1‖ < tubeRadius (positiveRepresentative m) / 2 ∧
    |q.2| * sourceClockScale m < windingRadius m 0}

theorem parallelGoodDomain_isOpen (m : ℕ) : IsOpen (parallelGoodDomain m) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hd := (normalParameterDerivative_contMDiffAt m q hq.1).continuousAt
  have hu : ContinuousAt (fun p : Circle × ℝ => diagramNormalVelocity m p.1) q :=
    (diagramNormalVelocity_contMDiff m).continuous.continuousAt.comp continuousAt_fst
  have he := (hd.sub hu).norm.eventually_lt (hu.norm.div_const 2) hq.2.1
  have hr := (continuousAt_snd.abs.mul hu.norm).eventually_lt continuousAt_const hq.2.2.1
  have hw := (continuousAt_snd.abs.mul_const (sourceClockScale m)).eventually_lt
    continuousAt_const hq.2.2.2
  exact Filter.inter_mem ((normalParameterDomain_isOpen m).mem_nhds hq.1)
    (he.and (hr.and hw))

theorem parallelGoodDomain_zero (m : ℕ) (s : Circle) : (s, (0 : ℝ)) ∈ parallelGoodDomain m := by
  refine ⟨normalParameterDomain_zero m s, ?_, ?_, ?_⟩
  · simp only [normalParameterDerivative_zero, sub_self, norm_zero]
    exact half_pos (norm_pos_iff.mpr (diagramNormalVelocity_ne m s))
  · simp only [abs_zero, zero_mul]
    exact half_pos (tubeRadius_pos (positiveRepresentative m))
  · simp only [abs_zero, zero_mul]
    exact windingRadius_pos m 0

/-- Proved uniform smallness, including the literal frozen winding-radius guard. -/
theorem exists_parallelRadiusBound (m : ℕ) :
    ∃ ε > 0, ∀ (s : Circle) (t : ℝ), |t| ≤ ε → (s, t) ∈ parallelGoodDomain m :=
  compactCircle_parameter_strip (parallelGoodDomain m) (parallelGoodDomain_isOpen m)
    (parallelGoodDomain_zero m)

def parallelRadiusBound (m : ℕ) : ℝ := Classical.choose (exists_parallelRadiusBound m)

theorem parallelRadiusBound_pos (m : ℕ) : 0 < parallelRadiusBound m :=
  (Classical.choose_spec (exists_parallelRadiusBound m)).1

theorem parallelRadiusBound_spec (m : ℕ) (s : Circle) (t : ℝ) (ht : |t| ≤ parallelRadiusBound m) :
    (s, t) ∈ parallelGoodDomain m :=
  (Classical.choose_spec (exists_parallelRadiusBound m)).2 s t ht

set_option backward.isDefEq.respectTransparency false in
/-- Actual normal error estimate, valid for every permitted positive radius. -/
theorem normalCoordinatesFamily_error (m : ℕ) (s : Circle) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    ‖normalCoordinatesFamily m (s, δ) - δ • diagramNormalVelocity m s‖ ≤
      δ * (‖diagramNormalVelocity m s‖ / 2) := by
  let g : ℝ → E2 := fun t => normalCoordinatesFamily m (s, t) - t • diagramNormalVelocity m s
  have hsmall (t : ℝ) (ht : t ∈ Icc 0 δ) : (s, t) ∈ parallelGoodDomain m :=
    parallelRadiusBound_spec m s t (by rw [abs_of_nonneg ht.1]; exact ht.2.trans hmax)
  have hd (t : ℝ) (ht : t ∈ Icc 0 δ) :
      HasDerivWithinAt g (normalParameterDerivative m (s, t) - diagramNormalVelocity m s) (Icc 0 δ) t :=
    by
      convert! ((normalCoordinatesFamily_hasDerivAt m (s, t) (hsmall t ht).1).sub
        ((hasDerivAt_id t).smul_const (diagramNormalVelocity m s))).hasDerivWithinAt (s := Icc 0 δ) using 1
      simp
  have hb (t : ℝ) (ht : t ∈ Ico 0 δ) :
      ‖normalParameterDerivative m (s, t) - diagramNormalVelocity m s‖ ≤
        ‖diagramNormalVelocity m s‖ / 2 :=
    le_of_lt (hsmall t (Ico_subset_Icc_self ht)).2.1
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb δ ⟨hδ.le, le_rfl⟩
  simpa [g, mul_comm] using he

/-- Every permitted positive offset has nonzero actual tube normal coordinate. -/
theorem normalCoordinatesFamily_ne (m : ℕ) (s : Circle) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    normalCoordinatesFamily m (s, δ) ≠ 0 := by
  intro hz
  have he := normalCoordinatesFamily_error m s δ hδ hmax
  have hu := norm_pos_iff.mpr (diagramNormalVelocity_ne m s)
  rw [hz, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at he
  nlinarith

set_option backward.isDefEq.respectTransparency false in
/-- The actual j0 raw derivative, including both transverse coordinates. -/
theorem rawCurve_deriv_cutClock_zero (m : ℕ) :
    deriv (rawCurve m) (cutClock m 0) = (Pi.single 0 1 : Space) := by
  open DoubleTwistPieceData DoubleTwistEmbedding DoubleTwistLayout in
  rw [rawCurve_deriv_eq_runPoint m (cutRun 0) _ (cutClock_mem_run m 0)]
  have he : EqOn (runPoint m 0) (runAffine m 0)
      (Icc (cutClock m 0 - 1 / 2) (cutClock m 0 + 1 / 2)) := by
    intro t ht
    have hc : correction m 0 (t - 1) = 0 := by
      apply correction_zero_collar
      right
      simp only [cutClock, Matrix.cons_val_zero] at ht
      dsimp [width] at ht
      linarith [ht.1]
    simp [runPoint, runCorrection, hc]
  have hd := deriv_eq_of_eqOn_Icc (by linarith : cutClock m 0 - 1 / 2 < cutClock m 0 + 1 / 2)
    (runPoint_smooth m 0) (runAffine_smooth m 0) he
    (by constructor <;> linarith : cutClock m 0 ∈ Icc (cutClock m 0 - 1 / 2) (cutClock m 0 + 1 / 2))
  change deriv (runPoint m 0) (cutClock m 0) = _
  rw [hd]
  have ha : HasDerivAt (runAffine m 0) (Pi.single 0 1 : Space) (cutClock m 0) := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert! hasDerivAt_id (cutClock m 0) using 1
    · simpa [runAffine] using hasDerivAt_const (cutClock m 0) (1 : ℝ)
    · simpa [runAffine] using hasDerivAt_const (cutClock m 0) (0 : ℝ)
  exact ha.deriv

theorem rawAngularTangent_cut_zero (m : ℕ) :
    rawAngularTangent m (cutSource m 0) = sourceClockScale m • (Pi.single 0 1 : Space) := by
  have hd := spatialAngular_hasDerivAt m (cutClock m 0) (cutClock_mem_Ico m 0)
  rw [rawCurve_deriv_cutClock_zero] at hd
  exact hd.deriv

/-- The literal cut radius is delta times the actual source-clock scale. -/
theorem diagramDirection_cut_zero (m : ℕ) :
    diagramDirection m (cutSource m 0) = sourceClockScale m • (Pi.single 1 1 : Space) := by
  ext i
  fin_cases i <;> simp [diagramDirection, rawAngularTangent_cut_zero]

theorem parallelRadiusBound_cut_radius (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    0 < δ * sourceClockScale m ∧ δ * sourceClockScale m < windingRadius m 0 :=
  ⟨mul_pos hδ (sourceClockScale_pos m),
    by simpa [abs_of_pos hδ] using
      (parallelRadiusBound_spec m (cutSource m 0) δ (by simpa [abs_of_pos hδ] using hmax)).2.2.2⟩

def sourceCoordinatesFamily (m : ℕ) (q : Circle × ℝ) : Source :=
  (tubularHomeomorph (positiveRepresentative m)).symm (positiveParallel m q.2 q.1)

theorem sourceCoordinatesFamily_continuousOn (m : ℕ) :
    ContinuousOn (sourceCoordinatesFamily m) (normalParameterDomain m) :=
  (tubularHomeomorph (positiveRepresentative m)).continuousOn_symm.comp
    (positiveParallel_contMDiff m).continuous.continuousOn (fun _ h => h)

@[simp] theorem sourceCoordinatesFamily_normal (m : ℕ) (q : Circle × ℝ) :
    (sourceCoordinatesFamily m q).2 = normalCoordinatesFamily m q := rfl

@[simp] theorem sourceCoordinatesFamily_zero (m : ℕ) (s : Circle) :
    sourceCoordinatesFamily m (s, 0) = (s, (0 : E2)) := by
  have hx : (s, (0 : E2)) ∈ (tubularHomeomorph (positiveRepresentative m)).source := by
    change ‖(0 : E2)‖ < tubeRadius (positiveRepresentative m)
    simpa using tubeRadius_pos (positiveRepresentative m)
  have hi := (tubularHomeomorph (positiveRepresentative m)).left_inv hx
  change (tubularHomeomorph (positiveRepresentative m)).symm (tubeMap (positiveRepresentative m) (s, 0)) = _ at hi
  simpa [sourceCoordinatesFamily] using hi

theorem normalCoordinatesFamily_norm_lt (m : ℕ) (q : Circle × ℝ)
    (hq : q ∈ normalParameterDomain m) :
    ‖normalCoordinatesFamily m q‖ < tubeRadius (positiveRepresentative m) :=
  (tubularHomeomorph (positiveRepresentative m)).map_target hq

/-- Literal actual inverse tube coordinates of every permitted positive parallel. -/
def parallelTubeCoordinates (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (s : Circle) : PuncturedClosedTube (positiveRepresentative m) :=
  ⟨⟨sourceCoordinatesFamily m (s, δ),
    (normalCoordinatesFamily_norm_lt m (s, δ)
      (parallelRadiusBound_spec m s δ (by simpa [abs_of_pos hδ] using hmax)).1).le⟩,
    normalCoordinatesFamily_ne m s δ hδ hmax⟩

theorem parallelTubeCoordinates_continuous (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Continuous (parallelTubeCoordinates m δ hδ hmax) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (sourceCoordinatesFamily_continuousOn m).comp_continuous
    (continuous_id.prodMk continuous_const)
    (fun s => (parallelRadiusBound_spec m s δ (by simpa [abs_of_pos hδ] using hmax)).1)

def parallelComplementMap (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (puncturedTubeMap (positiveRepresentative m)).comp
    ⟨parallelTubeCoordinates m δ hδ hmax, parallelTubeCoordinates_continuous m δ hδ hmax⟩

@[simp] theorem parallelComplementMap_literal (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (s : Circle) :
    (parallelComplementMap m δ hδ hmax s : SphereChart.S3) = positiveParallel m δ s :=
  (tubularHomeomorph (positiveRepresentative m)).right_inv
    (parallelRadiusBound_spec m s δ (by simpa [abs_of_pos hδ] using hmax)).1

/-- The literal raw parallel lies in the actual spatial knot complement. -/
theorem rawParallel_not_mem_curve (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (s : Circle) :
    rawParallel m δ s ∉ range (circleCurve m) := by
  rintro ⟨z, hz⟩
  apply (parallelComplementMap m δ hδ hmax s).2
  refine ⟨z, ?_⟩
  rw [parallelComplementMap_literal]
  change OrientedSphereChart.embedding (circleCurve m z) = OrientedSphereChart.embedding (rawParallel m δ s)
  exact congrArg OrientedSphereChart.embedding hz

def diagramParallelMap (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    C(Circle, SpatialComplement m) :=
  ⟨fun s => ⟨rawParallel m δ s, rawParallel_not_mem_curve m δ hδ hmax s⟩,
    ((rawParallel_contMDiff m).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

theorem diagramParallelMap_positive (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    (DoubleTwistComplementInfinity.positiveChartComplementMap m).comp
      (diagramParallelMap m δ hδ hmax) = parallelComplementMap m δ hδ hmax := by
  apply ContinuousMap.ext
  intro s
  apply Subtype.ext
  exact (parallelComplementMap_literal m δ hδ hmax s).symm

def parallelNormalInterpolation (m : ℕ) (δ : ℝ) (q : unitInterval × Circle) : E2 :=
  (1 - (q.1 : ℝ)) • normalCoordinatesFamily m (q.2, δ) +
    (q.1 : ℝ) • (δ • diagramNormalVelocity m q.2)

private theorem interpolation_error (m : ℕ) (δ : ℝ) (q : unitInterval × Circle) :
    parallelNormalInterpolation m δ q - δ • diagramNormalVelocity m q.2 =
      (1 - (q.1 : ℝ)) •
        (normalCoordinatesFamily m (q.2, δ) - δ • diagramNormalVelocity m q.2) := by
  unfold parallelNormalInterpolation
  module

theorem parallelNormalInterpolation_ne (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (q : unitInterval × Circle) :
    parallelNormalInterpolation m δ q ≠ 0 := by
  have he := normalCoordinatesFamily_error m q.2 δ hδ hmax
  have h0 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
  have h1 : 1 - (q.1 : ℝ) ≤ 1 := by linarith [q.1.2.1]
  have hi : ‖parallelNormalInterpolation m δ q - δ • diagramNormalVelocity m q.2‖ ≤
      δ * (‖diagramNormalVelocity m q.2‖ / 2) := by
    rw [interpolation_error, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans he
  intro hz
  rw [hz, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at hi
  have hu := norm_pos_iff.mpr (diagramNormalVelocity_ne m q.2)
  nlinarith

theorem scaledNormalVelocity_norm_lt (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (s : Circle) :
    ‖δ • diagramNormalVelocity m s‖ < tubeRadius (positiveRepresentative m) := by
  have hr := (parallelRadiusBound_spec m s δ (by simpa [abs_of_pos hδ] using hmax)).2.2.1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  exact lt_trans (by simpa [abs_of_pos hδ] using hr) (half_lt_self (tubeRadius_pos _))

theorem parallelNormalInterpolation_norm_le (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (q : unitInterval × Circle) :
    ‖parallelNormalInterpolation m δ q‖ ≤ tubeRadius (positiveRepresentative m) := by
  have hv := (normalCoordinatesFamily_norm_lt m (q.2, δ)
    (parallelRadiusBound_spec m q.2 δ (by simpa [abs_of_pos hδ] using hmax)).1).le
  have hu := (scaledNormalVelocity_norm_lt m δ hδ hmax q.2).le
  have h0 : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.mpr q.1.2.2
  calc
    _ ≤ ‖(1 - (q.1 : ℝ)) • normalCoordinatesFamily m (q.2, δ)‖ +
      ‖(q.1 : ℝ) • (δ • diagramNormalVelocity m q.2)‖ := norm_add_le _ _
    _ = (1 - (q.1 : ℝ)) * ‖normalCoordinatesFamily m (q.2, δ)‖ +
      (q.1 : ℝ) * ‖δ • diagramNormalVelocity m q.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h0, abs_of_nonneg q.1.2.1]
    _ ≤ (1 - (q.1 : ℝ)) * tubeRadius (positiveRepresentative m) +
      (q.1 : ℝ) * tubeRadius (positiveRepresentative m) :=
        add_le_add (mul_le_mul_of_nonneg_left hv h0) (mul_le_mul_of_nonneg_left hu q.1.2.1)
    _ = _ := by ring

theorem parallelNormalInterpolation_continuous (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Continuous (parallelNormalInterpolation m δ) := by
  have hv : Continuous (fun q : unitInterval × Circle => normalCoordinatesFamily m (q.2, δ)) :=
    (normalCoordinatesFamily_contMDiffOn m).continuousOn.comp_continuous
      (continuous_snd.prodMk continuous_const)
      (fun q => (parallelRadiusBound_spec m q.2 δ (by simpa [abs_of_pos hδ] using hmax)).1)
  have hu := (diagramNormalVelocity_contMDiff m).continuous.comp
    (continuous_snd : Continuous (fun q : unitInterval × Circle => q.2))
  unfold parallelNormalInterpolation
  have hdu : Continuous (fun q : unitInterval × Circle => δ • diagramNormalVelocity m q.2) := by
    convert! (continuous_const (y := δ)).smul hu using 1
  convert! ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hv).add
    ((continuous_subtype_val.comp continuous_fst).smul hdu) using 1

def contractingParameter (δ : ℝ) (q : unitInterval × Circle) : Circle × ℝ :=
  (q.2, (1 - (q.1 : ℝ)) * δ)

theorem contractingParameter_mem (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (q : unitInterval × Circle) :
    contractingParameter δ q ∈ normalParameterDomain m := by
  apply (parallelRadiusBound_spec m q.2 ((1 - (q.1 : ℝ)) * δ) _).1
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr q.1.2.2) hδ.le)]
  exact (mul_le_of_le_one_left hδ.le (by linarith [q.1.2.1])).trans hmax

/-- Actual first-stage coordinates, contracting the actual inverse longitude and normal error together. -/
def parallelLinearCoordinates (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (q : unitInterval × Circle) :
    PuncturedClosedTube (positiveRepresentative m) :=
  ⟨⟨((sourceCoordinatesFamily m (contractingParameter δ q)).1, parallelNormalInterpolation m δ q),
    parallelNormalInterpolation_norm_le m δ hδ hmax q⟩,
    parallelNormalInterpolation_ne m δ hδ hmax q⟩

theorem parallelLinearCoordinates_continuous (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Continuous (parallelLinearCoordinates m δ hδ hmax) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (continuous_fst.comp ((sourceCoordinatesFamily_continuousOn m).comp_continuous
    (by unfold contractingParameter; fun_prop) (contractingParameter_mem m δ hδ hmax))).prodMk
      (parallelNormalInterpolation_continuous m δ hδ hmax)

def scaledVelocityComplementMap (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (puncturedTubeMap (positiveRepresentative m)).comp
    ⟨fun s => ⟨⟨(s, δ • diagramNormalVelocity m s), (scaledNormalVelocity_norm_lt m δ hδ hmax s).le⟩,
      smul_ne_zero hδ.ne' (diagramNormalVelocity_ne m s)⟩,
      by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        convert! continuous_id.prodMk
          ((continuous_const (y := δ)).smul (diagramNormalVelocity_contMDiff m).continuous) using 1⟩

/-- Actual nonzero first-stage homotopy, retaining its literal cut0 endpoint trace. -/
def parallelLinearHomotopy (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    (parallelComplementMap m δ hδ hmax).Homotopy (scaledVelocityComplementMap m δ hδ hmax) where
  toFun q := puncturedTubeMap (positiveRepresentative m) (parallelLinearCoordinates m δ hδ hmax q)
  continuous_toFun := (puncturedTubeMap _).continuous.comp (parallelLinearCoordinates_continuous m δ hδ hmax)
  map_zero_left s := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      ((sourceCoordinatesFamily m (contractingParameter δ (0, s))).1, parallelNormalInterpolation m δ (0, s)) = _
    simp [contractingParameter, parallelNormalInterpolation, parallelComplementMap, parallelTubeCoordinates,
      puncturedTubeMap, KnotExterior.closedTubeMap, sourceCoordinatesFamily, normalCoordinatesFamily, normalInverse]
  map_one_left s := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      ((sourceCoordinatesFamily m (contractingParameter δ (1, s))).1, parallelNormalInterpolation m δ (1, s)) = _
    simp [contractingParameter, parallelNormalInterpolation, scaledVelocityComplementMap, puncturedTubeMap,
      KnotExterior.closedTubeMap]

open KnotExteriorRetraction

/-- The actual existing boundary graph, included into the actual positive complement. -/
def diagramBoundaryComplementMap (m : ℕ) : C(Circle, KnotComplement.Complement (positiveRepresentative m)) :=
  (boundaryComplementMap (positiveRepresentative m)).comp (diagramBoundaryGraph m)

def parallelRadialCoordinates (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (q : unitInterval × Circle) :
    PuncturedClosedTube (positiveRepresentative m) :=
  ⟨⟨(q.2, radialVector (tubeRadius (positiveRepresentative m)) q.1 (δ • diagramNormalVelocity m q.2)), by
    change ‖radialVector (tubeRadius (positiveRepresentative m)) q.1 (δ • diagramNormalVelocity m q.2)‖ ≤ _
    rw [radialVector_norm (tubeRadius_pos _) q.1 (smul_ne_zero hδ.ne' (diagramNormalVelocity_ne m q.2))]
    exact radialLength_le q.1 (scaledNormalVelocity_norm_lt m δ hδ hmax q.2).le⟩,
    radialVector_nonzero (tubeRadius_pos _) q.1 (smul_ne_zero hδ.ne' (diagramNormalVelocity_ne m q.2))⟩

theorem parallelRadialCoordinates_continuous (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Continuous (parallelRadialCoordinates m δ hδ hmax) := by
  have hv : Continuous (fun q : unitInterval × Circle => δ • diagramNormalVelocity m q.2) := by
    convert! (continuous_const (y := δ)).smul ((diagramNormalVelocity_contMDiff m).continuous.comp continuous_snd) using 1
  have ht : Continuous (fun q : unitInterval × Circle => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous (fun q : unitInterval × Circle =>
      radialLength (tubeRadius (positiveRepresentative m)) q.1 (δ • diagramNormalVelocity m q.2)) :=
    ((continuous_const.sub ht).mul hv.norm).add (ht.mul continuous_const)
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  convert! continuous_snd.prodMk
    ((hl.div hv.norm (fun q => (norm_pos_iff.mpr
      (smul_ne_zero hδ.ne' (diagramNormalVelocity_ne m q.2))).ne')).smul hv) using 1

private theorem radial_scaled_one {δ r : ℝ} {u : E2} (hδ : 0 < δ) (hu : u ≠ 0) :
    radialVector r 1 (δ • u) = r • (‖u‖⁻¹ • u) := by
  have hn := (norm_pos_iff.mpr hu).ne'
  simp only [radialVector, radialLength, show ((1 : unitInterval) : ℝ) = 1 from rfl, sub_self, zero_mul, one_mul, zero_add,
    norm_smul, Real.norm_eq_abs, abs_of_pos hδ, smul_smul]
  congr 1
  field_simp [hδ.ne', hn]

/-- Actual radial expansion to the literal graph, with no framing identification assumed. -/
def parallelRadialHomotopy (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    (scaledVelocityComplementMap m δ hδ hmax).Homotopy (diagramBoundaryComplementMap m) where
  toFun q := puncturedTubeMap (positiveRepresentative m) (parallelRadialCoordinates m δ hδ hmax q)
  continuous_toFun := (puncturedTubeMap _).continuous.comp (parallelRadialCoordinates_continuous m δ hδ hmax)
  map_zero_left s := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      (s, radialVector (tubeRadius (positiveRepresentative m)) 0 (δ • diagramNormalVelocity m s)) = _
    rw [radialVector_zero (smul_ne_zero hδ.ne' (diagramNormalVelocity_ne m s))]
    rfl
  map_one_left s := by
    apply Subtype.ext
    change tubeMap (positiveRepresentative m)
      (s, radialVector (tubeRadius (positiveRepresentative m)) 1 (δ • diagramNormalVelocity m s)) =
        tubeMap (positiveRepresentative m)
          (s, tubeRadius (positiveRepresentative m) • circleCoordinates (polarAngle (diagramNormalVelocityMap m s)))
    rw [radial_scaled_one hδ (diagramNormalVelocity_ne m s), circleCoordinates_polarAngle]
    rfl

/-- Full actual parallel-to-boundary homotopy for every sufficiently small positive delta. -/
def diagramParallelTubeHomotopy (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    (parallelComplementMap m δ hδ hmax).Homotopy (diagramBoundaryComplementMap m) :=
  (parallelLinearHomotopy m δ hδ hmax).trans (parallelRadialHomotopy m δ hδ hmax)

/-- Literal full-source endpoint trace at the fixed actual j0 source. -/
def diagramParallelEndpointTrace (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (parallelComplementMap m δ hδ hmax (cutSource m 0))
      (diagramBoundaryComplementMap m (cutSource m 0)) :=
  (diagramParallelTubeHomotopy m δ hδ hmax).evalAt (cutSource m 0)

open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding

def diagramNormalDirection (m : ℕ) : C(Circle, Circle) :=
  ⟨fun s => polarAngle (diagramNormalVelocityMap m s),
    polarAngle_contMDiff.continuous.comp (diagramNormalVelocityMap m).continuous⟩

def normalizedDiagramNormalDirection (m : ℕ) : C(Circle, Circle) :=
  ⟨fun s => (diagramNormalDirection m 1)⁻¹ * diagramNormalDirection m s, by fun_prop⟩

@[simp] theorem normalizedDiagramNormalDirection_base (m : ℕ) :
    normalizedDiagramNormalDirection m 1 = 1 := by simp [normalizedDiagramNormalDirection]

def normalizedDiagramGraph (m : ℕ) : C(Circle, TorusSource) :=
  ⟨fun s => (s, normalizedDiagramNormalDirection m s),
    continuous_id.prodMk (normalizedDiagramNormalDirection m).continuous⟩

@[simp] theorem normalizedDiagramGraph_base (m : ℕ) :
    normalizedDiagramGraph m 1 = ((1, 1) : TorusSource) := by
  simp [normalizedDiagramGraph]

def diagramNormalLoop (m : ℕ) : Path (1 : Circle) 1 :=
  (positiveLoop.map (normalizedDiagramNormalDirection m).continuous).cast
    (normalizedDiagramNormalDirection_base m).symm (normalizedDiagramNormalDirection_base m).symm

/-- Actual normalized graph loop, with one literal positive turn in its source longitude. -/
def diagramTorusLoop (m : ℕ) : Path ((1, 1) : TorusSource) (1, 1) :=
  positiveLoop.prod (diagramNormalLoop m)

def diagramTorusClass (m : ℕ) : TorusGroup := FundamentalGroup.fromPath ⟦diagramTorusLoop m⟧

theorem diagramTorusClass_eq_product (m : ℕ) :
    diagramTorusClass m = torusProductEquiv
      (positiveClass, FundamentalGroup.fromPath ⟦diagramNormalLoop m⟧) := rfl

/-- Actual native torus core degree, from the literal first-coordinate path. -/
theorem diagramTorusClass_core_degree (m : ℕ) :
    (torusDeckEquiv (diagramTorusClass m)).toAdd.2 = 1 := by
  rw [diagramTorusClass_eq_product]
  simp only [torusDeckEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change (circlePi1EquivInt positiveClass).toAdd = 1
  rw [positive_generator_normalization]
  rfl

theorem normalizedDiagramGraph_class (m : ℕ) :
    FundamentalGroup.mapOfEq (normalizedDiagramGraph m) (normalizedDiagramGraph_base m) positiveClass =
      diagramTorusClass m := by
  rw [FundamentalGroup.mapOfEq_apply]
  change ⟦(positiveLoop.map (normalizedDiagramGraph m).continuous).cast
    (normalizedDiagramGraph_base m).symm (normalizedDiagramGraph_base m).symm⟧ =
      ⟦diagramTorusLoop m⟧
  congr 1

def diagramPhasePath (m : ℕ) : Path (diagramNormalDirection m 1) (1 : Circle) where
  toFun t := Circle.exp ((1 - (t : ℝ)) * (diagramNormalDirection m 1 : ℂ).arg)
  continuous_toFun := by fun_prop
  source' := by simp [Circle.exp_arg]
  target' := by simp

/-- Actual normal-phase homotopy at the genuine source point 1. -/
def diagramGraphPhaseHomotopy (m : ℕ) :
    (diagramBoundaryGraph m).Homotopy (normalizedDiagramGraph m) where
  toFun q := (q.2, diagramPhasePath m q.1 * (diagramNormalDirection m 1)⁻¹ * diagramNormalDirection m q.2)
  continuous_toFun := by fun_prop
  map_zero_left s := by
    change (s, diagramPhasePath m 0 * (diagramNormalDirection m 1)⁻¹ * diagramNormalDirection m s) =
      (s, diagramNormalDirection m s)
    rw [(diagramPhasePath m).source, mul_inv_cancel, one_mul]
  map_one_left s := by
    simp [normalizedDiagramGraph, normalizedDiagramNormalDirection]

def diagramSourceRotation (m : ℕ) : C(Circle, Circle) :=
  ⟨fun z => cutSource m 0 * z, by fun_prop⟩

@[simp] theorem diagramSourceRotation_base (m : ℕ) :
    diagramSourceRotation m 1 = cutSource m 0 := by simp [diagramSourceRotation]

def diagramSourceRotationHomotopy (m : ℕ) :
    (diagramSourceRotation m).Homotopy (ContinuousMap.id Circle) where
  toFun q := sourceLongitudePath m 0 q.1 * q.2
  continuous_toFun := by fun_prop
  map_zero_left z := by simp [diagramSourceRotation]
  map_one_left z := by simp

def diagramSourceClass (m : ℕ) : FundamentalGroup Circle (cutSource m 0) :=
  FundamentalGroup.mapOfEq (diagramSourceRotation m) (diagramSourceRotation_base m) positiveClass

theorem diagramSourceClass_transports (m : ℕ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (sourceLongitudePath m 0)
      (diagramSourceClass m) = positiveClass := by
  have h := basedHomotopyTransportOfEq (diagramSourceRotationHomotopy m) 1
    (diagramSourceRotation_base m) rfl positiveClass
  have hp : ((diagramSourceRotationHomotopy m).evalAt 1).cast
      (diagramSourceRotation_base m).symm rfl = sourceLongitudePath m 0 := by
    apply Path.ext
    funext t
    change sourceLongitudePath m 0 t * 1 = sourceLongitudePath m 0 t
    rw [mul_one]
  rw [hp, mapOfEq_rfl_apply] at h
  exact h

/-- Actual torus access follows the graph along the existing source-longitude path,
then the literal phase path at source 1. -/
def diagramTorusAccess (m : ℕ) :
    Path (diagramBoundaryGraph m (cutSource m 0)) ((1, 1) : TorusSource) :=
  ((sourceLongitudePath m 0).map (diagramBoundaryGraph m).continuous).trans
    (((diagramGraphPhaseHomotopy m).evalAt 1).cast rfl (normalizedDiagramGraph_base m).symm)

theorem diagramTorusAccess_transports (m : ℕ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramTorusAccess m)
      (FundamentalGroup.map (diagramBoundaryGraph m) (cutSource m 0) (diagramSourceClass m)) =
        diagramTorusClass m := by
  unfold diagramTorusAccess
  rw [basedTransport_trans]
  have hn := DoubleTwistComplementInfinity.basedPathTransport_map
    (diagramBoundaryGraph m) (sourceLongitudePath m 0) (diagramSourceClass m)
  rw [diagramSourceClass_transports] at hn
  rw [← hn]
  have hp := basedHomotopyTransportOfEq (diagramGraphPhaseHomotopy m) 1 rfl
    (normalizedDiagramGraph_base m) positiveClass
  rw [mapOfEq_rfl_apply, normalizedDiagramGraph_class] at hp
  exact hp

/-- The graph's based access, included into the literal existing knot complement. -/
def diagramBoundaryAccess (m : ℕ) :
    Path (diagramBoundaryComplementMap m (cutSource m 0))
      (KnotExterior.exteriorInclusion (positiveRepresentative m) (KnotExterior.boundaryPoint (positiveRepresentative m))) :=
  (diagramTorusAccess m).map (boundaryComplementMap (positiveRepresentative m)).continuous

theorem diagramBoundaryAccess_transports (m : ℕ) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramBoundaryAccess m)
      (FundamentalGroup.map (diagramBoundaryComplementMap m) (cutSource m 0) (diagramSourceClass m)) =
        boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m) := by
  have hn := DoubleTwistComplementInfinity.basedPathTransport_map
    (boundaryComplementMap (positiveRepresentative m)) (diagramTorusAccess m)
      (FundamentalGroup.map (diagramBoundaryGraph m) (cutSource m 0) (diagramSourceClass m))
  rw [diagramTorusAccess_transports] at hn
  have hc : FundamentalGroup.map (diagramBoundaryComplementMap m) (cutSource m 0) (diagramSourceClass m) =
      FundamentalGroup.map (boundaryComplementMap (positiveRepresentative m)) (diagramBoundaryGraph m (cutSource m 0))
        (FundamentalGroup.map (diagramBoundaryGraph m) (cutSource m 0) (diagramSourceClass m)) := by
    change Path.Homotopic.Quotient.map _ ((boundaryComplementMap (positiveRepresentative m)).comp (diagramBoundaryGraph m)) =
      Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map _ (diagramBoundaryGraph m))
        (boundaryComplementMap (positiveRepresentative m))
    exact Path.Homotopic.Quotient.map_comp
  rw [hc]
  exact hn.symm

open CategoryTheory
open KnotHolonomy.Topology.FourPuncturedPlane
open DoubleTwistOverlapRetraction

def diagramCutRadius (m : ℕ) (δ : ℝ) : ℝ := δ * sourceClockScale m

theorem diagramCutRadius_pos (m : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    0 < diagramCutRadius m δ := mul_pos hδ (sourceClockScale_pos m)

theorem diagramCutRadius_le_quarter (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    diagramCutRadius m δ ≤ meridianRadius :=
  (parallelRadiusBound_cut_radius m δ hδ hmax).2.le.trans (windingRadius_le_quarter m 0)

theorem rawParallel_cut_zero (m : ℕ) (δ : ℝ) :
    rawParallel m δ (cutSource m 0) = ![cutAxis m, cutY 0 + diagramCutRadius m δ, 0] := by
  have hg : circleCurve m (cutSource m 0) = cutPoint m 0 := by
    exact (circleCurve_scaled_exp m _ (cutClock_mem_Ico m 0)).trans (rawCurve_cutClock m 0)
  rw [rawParallel, hg, diagramDirection_cut_zero]
  ext i
  fin_cases i <;> simp [cutPoint, diagramCutRadius]

theorem diagramParallelMap_cut_zero (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    planeSpatialMap m (circleAtRadius 0 (diagramCutRadius m δ)
      (diagramCutRadius_pos m δ hδ) (diagramCutRadius_le_quarter m δ hδ hmax) 1) =
        diagramParallelMap m δ hδ hmax (cutSource m 0) := by
  apply Subtype.ext
  rw [show (diagramParallelMap m δ hδ hmax (cutSource m 0) : Space) =
    rawParallel m δ (cutSource m 0) from rfl, rawParallel_cut_zero]
  change ![cutAxis m, _, _] = _
  simp [circleAtRadius]

/-- The radial tail begins at exactly the frozen winding-radius endpoint. -/
def diagramSmallRadialRadius (m : ℕ) (δ : ℝ) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * windingRadius m 0 + (t : ℝ) * diagramCutRadius m δ

theorem diagramSmallRadialRadius_pos (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (t : unitInterval) :
    0 < diagramSmallRadialRadius m δ t := by
  have hw := windingRadius_pos m 0
  have hr := diagramCutRadius_pos m δ hδ
  have ht0 := t.2.1
  have ht1 := t.2.2
  by_cases h : (t : ℝ) = 0
  · simpa [diagramSmallRadialRadius, h] using hw
  · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hw.le) (mul_pos htp hr)

theorem diagramSmallRadialRadius_le_winding (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (t : unitInterval) :
    diagramSmallRadialRadius m δ t ≤ windingRadius m 0 := by
  have hr := (parallelRadiusBound_cut_radius m δ hδ hmax).2.le
  have ht0 := t.2.1
  dsimp [diagramSmallRadialRadius, diagramCutRadius]
  nlinarith

def diagramSmallRadialPath (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (circleAtRadius 0 (windingRadius m 0) (windingRadius_pos m 0) (windingRadius_le_quarter m 0) 1)
      (circleAtRadius 0 (diagramCutRadius m δ) (diagramCutRadius_pos m δ hδ)
        (diagramCutRadius_le_quarter m δ hδ hmax) 1) where
  toFun t := circleAtRadius 0 (diagramSmallRadialRadius m δ t)
    (diagramSmallRadialRadius_pos m δ hδ t)
    ((diagramSmallRadialRadius_le_winding m δ hδ hmax t).trans (windingRadius_le_quarter m 0)) 1
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp [diagramSmallRadialRadius] <;> fun_prop
  source' := by apply Subtype.ext; simp [diagramSmallRadialRadius]
  target' := by apply Subtype.ext; simp [diagramSmallRadialRadius]
/-- Literal original cut0 horizontal/vertical access, followed by its actual planar radial trace. -/
def diagramSpatialAccess (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (coverBasePoint m) (diagramParallelMap m δ hδ hmax (cutSource m 0)) :=
  ((((baseWhisker 0).trans (radialAccess 0 (windingRadius m 0) (windingRadius_pos m 0)
    (windingRadius_le_quarter m 0))).trans (diagramSmallRadialPath m δ hδ hmax)).map
      (planeSpatialMap m).continuous).cast
        (planeSpatialMap_base m).symm (diagramParallelMap_cut_zero m δ hδ hmax).symm

def diagramSpatialClass (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup (SpatialComplement m) (coverBasePoint m) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramSpatialAccess m δ hδ hmax)).symm
    (FundamentalGroup.map (diagramParallelMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m))

private theorem path_trans_mem {X : Type} [TopologicalSpace X] {a b c : X}
    (p : Path a b) (q : Path b c) (S : Set X)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : ∀ t, p.trans q t ∈ S := by
  intro t
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

private theorem homotopy_trans_mem {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g h : C(X, Y)} (H : f.Homotopy g) (G : g.Homotopy h) (S : Set Y)
    (hH : ∀ q, H q ∈ S) (hG : ∀ q, G q ∈ S) : ∀ q, H.trans G q ∈ S := by
  intro q
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hH _
  · exact hG _

theorem puncturedTubeMap_mem_tubePart (K : KnotType.Representative) (p : PuncturedClosedTube K) :
    puncturedTubeMap K p ∈ tubePart K :=
  ⟨p.1, p.1.2, rfl⟩

theorem boundaryComplementMap_mem_tubePart (K : KnotType.Representative) (p : TorusSource) :
    boundaryComplementMap K p ∈ tubePart K := by
  refine ⟨(p.1, tubeRadius K • circleCoordinates p.2), ?_, rfl⟩
  change ‖tubeRadius K • circleCoordinates p.2‖ ≤ tubeRadius K
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos (tubeRadius_pos K)]

theorem diagramParallelEndpointTrace_mem_tube (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (t : unitInterval) :
    diagramParallelEndpointTrace m δ hδ hmax t ∈ tubePart (positiveRepresentative m) := by
  exact homotopy_trans_mem (parallelLinearHomotopy m δ hδ hmax)
    (parallelRadialHomotopy m δ hδ hmax) (tubePart (positiveRepresentative m))
    (fun q => puncturedTubeMap_mem_tubePart _ (parallelLinearCoordinates m δ hδ hmax q))
    (fun q => puncturedTubeMap_mem_tubePart _ (parallelRadialCoordinates m δ hδ hmax q))
    (t, cutSource m 0)

theorem diagramBoundaryAccess_mem_tube (m : ℕ) (t : unitInterval) :
    diagramBoundaryAccess m t ∈ tubePart (positiveRepresentative m) :=
  boundaryComplementMap_mem_tubePart _ (diagramTorusAccess m t)

theorem smallCircleCanonicalAccess_mem_tube (m : ℕ) (j : Fin 4) (t : unitInterval) :
    smallCircleCanonicalAccess m j t ∈ tubePart (positiveRepresentative m) := by
  apply path_trans_mem (normalBoundaryAccess m j) (canonicalBoundaryAccess m j)
    (tubePart (positiveRepresentative m)) _ _ t
  · intro v
    apply path_trans_mem ((longitudeContraction m j).evalAt 1)
      (((normalRadialHomotopy m j).evalAt 1).cast rfl (boundaryNormalMap_base m j).symm)
      (tubePart (positiveRepresentative m)) _ _ v
    · exact fun u => puncturedTubeMap_mem_tubePart _ (longitudeTubeCoordinates m j (u, 1))
    · exact fun u => puncturedTubeMap_mem_tubePart _ (radialTubeCoordinates m j (u, 1))
  · exact fun v => boundaryComplementMap_mem_tubePart _ (canonicalTorusAccess m j v)

/-- Actual radial tail in the positive sphere complement. -/
def diagramSmallSphereRadialPath (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (actualSmallCircleMap m 0 1) (parallelComplementMap m δ hδ hmax (cutSource m 0)) :=
  ((diagramSmallRadialPath m δ hδ hmax).map (positivePlaneMap m).continuous).cast rfl
    (by
      have h := congrArg (DoubleTwistComplementInfinity.positiveChartComplementMap m)
        (diagramParallelMap_cut_zero m δ hδ hmax)
      exact (h.trans (by
        have e := congrArg (fun f : C(Circle, KnotComplement.Complement (positiveRepresentative m)) =>
          f (cutSource m 0)) (diagramParallelMap_positive m δ hδ hmax)
        exact e)).symm)

/-- This literal radial segment stays in the actual existing tube disk. -/
theorem diagramSmallSphereRadialPath_mem_tube (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (t : unitInterval) :
    diagramSmallSphereRadialPath m δ hδ hmax t ∈ tubePart (positiveRepresentative m) := by
  have he : (diagramSmallSphereRadialPath m δ hδ hmax t : SphereChart.S3) =
      cutDiskComplex m 0 (diagramSmallRadialRadius m δ t : ℂ) := by
    change OrientedSphereChart.embedding _ = OrientedSphereChart.embedding _
    congr 1
    rw [cutDiskCoordinates_literal]
    ext i
    fin_cases i <;> simp [diagramSmallRadialPath, circleAtRadius]
    all_goals rfl
  apply KnotExterior.tubeImage_subset_closedTube (positiveRepresentative m)
  rw [he]
  apply cutDiskComplex_mem_tube
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (diagramSmallRadialRadius_pos m δ hδ t)]
  exact lt_of_le_of_lt (diagramSmallRadialRadius_le_winding m δ hδ hmax t) (windingRadius_lt_tube_disk m 0)

/-- New literal tail from the common frozen small-circle endpoint to the canonical boundary point. -/
def diagramSmallCanonicalTail (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (actualSmallCircleMap m 0 1)
      (KnotExterior.exteriorInclusion (positiveRepresentative m) (KnotExterior.boundaryPoint (positiveRepresentative m))) :=
  (diagramSmallSphereRadialPath m δ hδ hmax).trans
    ((diagramParallelEndpointTrace m δ hδ hmax).trans (diagramBoundaryAccess m))

theorem diagramSmallCanonicalTail_mem_tube (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (t : unitInterval) :
    diagramSmallCanonicalTail m δ hδ hmax t ∈ tubePart (positiveRepresentative m) :=
  path_trans_mem _ _ _ (diagramSmallSphereRadialPath_mem_tube m δ hδ hmax)
    (path_trans_mem _ _ _ (diagramParallelEndpointTrace_mem_tube m δ hδ hmax)
      (diagramBoundaryAccess_mem_tube m)) t

/-- Actual loop measuring the difference of the two literal tails, based at the canonical point. -/
def diagramAccessDifference (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :=
  (diagramSmallCanonicalTail m δ hδ hmax).symm.trans (smallCircleCanonicalAccess m 0)

theorem diagramAccessDifference_mem_tube (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) (t : unitInterval) :
    diagramAccessDifference m δ hδ hmax t ∈ tubePart (positiveRepresentative m) :=
  path_trans_mem _ _ _ (fun u => diagramSmallCanonicalTail_mem_tube m δ hδ hmax (unitInterval.symm u))
    (smallCircleCanonicalAccess_mem_tube m 0) t

private theorem native_map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x a = FundamentalGroup.map g (f x) (FundamentalGroup.map f x a) := by
  change Path.Homotopic.Quotient.map a (g.comp f) = (Path.Homotopic.Quotient.map a f).map g
  exact Path.Homotopic.Quotient.map_comp

private theorem native_mapOfEq_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z)
    (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) a =
      FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf a) := by
  subst y
  subst z
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, mapOfEq_rfl_apply]
  exact native_map_comp f g x a

private theorem actual_torus_commute (p q : TorusGroup) : Commute p q := by
  change p * q = q * p
  apply torusDeckEquiv.injective
  rw [map_mul, map_mul]
  exact mul_comm _ _

/-- Actual tube-to-torus projection, using the already-proved closed-tube inverse. -/
def closedTubeTorusProjection (K : KnotType.Representative) : C(↥(tubePart K), TorusSource) :=
  ⟨fun p => ((tubeCoordinates K p : Source).1,
    polarAngle ⟨(tubeCoordinates K p : Source).2, tubeCoordinates_nonzero K p⟩), by
    have hc := continuous_subtype_val.comp (tubeCoordinates_continuous K)
    exact hc.fst.prodMk (polarAngle_contMDiff.continuous.comp (hc.snd.subtype_mk _))⟩

def closedTubeInclusion (K : KnotType.Representative) : C(↥(tubePart K), KnotComplement.Complement K) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Actual radial homotopy on the genuine punctured closed tube. -/
def closedTubeBoundaryHomotopy (K : KnotType.Representative) :
    (closedTubeInclusion K).Homotopy ((boundaryComplementMap K).comp (closedTubeTorusProjection K)) where
  toFun q := tubeDeformation K q.1 q.2
  continuous_toFun := tubeDeformation_continuous K
  map_zero_left p := tubeDeformation_zero K p
  map_one_left p := by
    apply Subtype.ext
    change tubeMap K ((tubeCoordinates K p : Source).1, radialVector (tubeRadius K) 1 (tubeCoordinates K p : Source).2) =
      tubeMap K ((tubeCoordinates K p : Source).1,
        tubeRadius K • circleCoordinates (polarAngle ⟨(tubeCoordinates K p : Source).2, tubeCoordinates_nonzero K p⟩))
    have he := radial_scaled_one (δ := 1) (r := tubeRadius K) (u := (tubeCoordinates K p : Source).2)
      zero_lt_one (tubeCoordinates_nonzero K p)
    simp only [one_smul] at he
    rw [he, circleCoordinates_polarAngle]

def closedTubeCanonicalBase (K : KnotType.Representative) : ↥(tubePart K) :=
  ⟨boundaryComplementMap K (1, 1), boundaryComplementMap_mem_tubePart K (1, 1)⟩

private theorem closedTubeCanonicalBase_exterior (K : KnotType.Representative) :
    (closedTubeCanonicalBase K).1 ∈ exteriorPart K := (KnotExterior.boundaryPoint K).2

theorem closedTubeCanonicalBase_coordinates (K : KnotType.Representative) :
    (tubeCoordinates K (closedTubeCanonicalBase K) : Source) = (1, tubeRadius K • circleCoordinates 1) := by
  let c : KnotExterior.ClosedTubeSource K :=
    ⟨(1, tubeRadius K • circleCoordinates 1), by
      change ‖tubeRadius K • circleCoordinates 1‖ ≤ tubeRadius K
      simp [norm_smul, Real.norm_eq_abs, abs_of_pos (tubeRadius_pos K)]⟩
  have he : tubeCoordinates K (closedTubeCanonicalBase K) = c :=
    KnotExterior.closedTubeMap_injective K (tubeCoordinates_map K (closedTubeCanonicalBase K))
  exact congrArg Subtype.val he

theorem closedTubeTorusProjection_base (K : KnotType.Representative) :
    closedTubeTorusProjection K (closedTubeCanonicalBase K) = ((1, 1) : TorusSource) := by
  apply Prod.ext
  · change (tubeCoordinates K (closedTubeCanonicalBase K) : Source).1 = 1
    exact congrArg Prod.fst (closedTubeCanonicalBase_coordinates K)
  · apply circleCoordinates_injective
    change circleCoordinates (polarAngle
      ⟨(tubeCoordinates K (closedTubeCanonicalBase K) : Source).2, tubeCoordinates_nonzero K _⟩) = circleCoordinates 1
    rw [circleCoordinates_polarAngle]
    have hc := congrArg Prod.snd (closedTubeCanonicalBase_coordinates K)
    simp only [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (tubeRadius_pos K), circleCoordinates_norm, mul_one,
      smul_smul, inv_mul_cancel₀ (tubeRadius_pos K).ne', one_smul]

/-- Actual supported loop, lifted by subtype membership only. -/
def closedTubeSupportedLoop (K : KnotType.Representative)
    (p : Path (boundaryComplementMap K (1, 1)) (boundaryComplementMap K (1, 1)))
    (hp : ∀ t, p t ∈ tubePart K) : Path (closedTubeCanonicalBase K) (closedTubeCanonicalBase K) where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem native_pathTransport_refl {X : Type} [TopologicalSpace X]
    (x : X) (a : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x) a = a := by
  change (𝟙 (FundamentalGroupoid.mk x)) ≫ a ≫
    (𝟙 (FundamentalGroupoid.mk x)) = a
  simp
/-- Every actual closed-tube supported loop at the canonical point is an actual boundary image. -/
theorem closedTubeSupportedLoop_boundary (K : KnotType.Representative)
    (p : Path (boundaryComplementMap K (1, 1)) (boundaryComplementMap K (1, 1)))
    (hp : ∀ t, p t ∈ tubePart K) :
    FundamentalGroup.fromPath ⟦p⟧ =
      boundaryComplementHom K
        (FundamentalGroup.mapOfEq (closedTubeTorusProjection K) (closedTubeTorusProjection_base K)
          (FundamentalGroup.fromPath ⟦closedTubeSupportedLoop K p hp⟧)) := by
  have hb : ((boundaryComplementMap K).comp (closedTubeTorusProjection K)) (closedTubeCanonicalBase K) =
      boundaryComplementMap K (1, 1) := congrArg (boundaryComplementMap K) (closedTubeTorusProjection_base K)
  have h := basedHomotopyTransportOfEq (closedTubeBoundaryHomotopy K) (closedTubeCanonicalBase K) rfl hb
    (FundamentalGroup.fromPath ⟦closedTubeSupportedLoop K p hp⟧)
  have ht : ((closedTubeBoundaryHomotopy K).evalAt (closedTubeCanonicalBase K)).cast rfl hb.symm =
      Path.refl (boundaryComplementMap K (1, 1)) := by
    apply Path.ext
    funext t
    exact tubeDeformation_boundary K t (closedTubeCanonicalBase K) (closedTubeCanonicalBase_exterior K)
  rw [ht, mapOfEq_rfl_apply] at h
  have hl : FundamentalGroup.map (closedTubeInclusion K) (closedTubeCanonicalBase K)
      (FundamentalGroup.fromPath ⟦closedTubeSupportedLoop K p hp⟧) = FundamentalGroup.fromPath ⟦p⟧ := by
    congr 1
  have hm := native_mapOfEq_comp (closedTubeTorusProjection K) (boundaryComplementMap K)
    (closedTubeTorusProjection_base K) rfl (FundamentalGroup.fromPath ⟦closedTubeSupportedLoop K p hp⟧)
  rw [mapOfEq_rfl_apply] at hm
  rw [hl, hm] at h
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (boundaryComplementMap K (1, 1)))
    (FundamentalGroup.fromPath ⟦p⟧) = _ at h
  exact (native_pathTransport_refl _ _).symm.trans h

theorem closedTubeSupportedLoop_commutes (K : KnotType.Representative)
    (p : Path (boundaryComplementMap K (1, 1)) (boundaryComplementMap K (1, 1)))
    (hp : ∀ t, p t ∈ tubePart K) (q : TorusGroup) :
    Commute (FundamentalGroup.fromPath ⟦p⟧) (boundaryComplementHom K q) := by
  rw [closedTubeSupportedLoop_boundary K p hp]
  exact (actual_torus_commute _ q).map (boundaryComplementHom K)

private theorem native_pathTransport_symm_apply {X : Type} [TopologicalSpace X] {a b : X}
    (p : Path a b) (g : FundamentalGroup X a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) = g := by
  let e : FundamentalGroupoid.mk a ≅ FundamentalGroupoid.mk b :=
    (Groupoid.isoEquivHom _ _).symm ⟦p⟧
  have he : (Groupoid.isoEquivHom (FundamentalGroupoid.mk b) (FundamentalGroupoid.mk a)).symm ⟦p.symm⟧ =
      e.symm := by
    apply Iso.ext
    rfl
  change ((Groupoid.isoEquivHom _ _).symm ⟦p.symm⟧).conj (e.conj g) = g
  rw [he]
  exact e.symm_self_conj g

private theorem native_pathTransport_loop_of_commute {X : Type} [TopologicalSpace X] {a : X}
    (p : Path a a) (g : FundamentalGroup X a)
    (hc : Commute (FundamentalGroup.fromPath ⟦p⟧) g) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p g = g := by
  change FundamentalGroup.fromPath ⟦p⟧ * g * (FundamentalGroup.fromPath ⟦p⟧)⁻¹ = g
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- The actual access difference acts trivially on the actual boundary graph class. -/
theorem diagramAccessDifference_transport_boundary (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramAccessDifference m δ hδ hmax)
      (boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m)) =
        boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m) :=
  native_pathTransport_loop_of_commute _ _
    (closedTubeSupportedLoop_commutes _ (diagramAccessDifference m δ hδ hmax)
      (diagramAccessDifference_mem_tube m δ hδ hmax) (diagramTorusClass m))

/-- The native class at the common actual frozen small-circle point. -/
def diagramSmallBasedClass (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup (KnotComplement.Complement (positiveRepresentative m)) (actualSmallCircleMap m 0 1) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramSmallSphereRadialPath m δ hδ hmax)).symm
    (FundamentalGroup.map (parallelComplementMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m))

theorem diagramSmallCanonicalTail_transports (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramSmallCanonicalTail m δ hδ hmax)
      (diagramSmallBasedClass m δ hδ hmax) =
        boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m) := by
  unfold diagramSmallCanonicalTail diagramSmallBasedClass
  rw [basedTransport_trans, basedTransport_trans, MulEquiv.apply_symm_apply]
  have hh := homotopy_based_transport (diagramParallelTubeHomotopy m δ hδ hmax) (cutSource m 0) (diagramSourceClass m)
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramParallelEndpointTrace m δ hδ hmax)
    (FundamentalGroup.map (parallelComplementMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m)) =
      FundamentalGroup.map (diagramBoundaryComplementMap m) (cutSource m 0) (diagramSourceClass m) at hh
  rw [hh]
  exact diagramBoundaryAccess_transports m

/-- The frozen old tail and the newly constructed tail identify the same actual boundary class. -/
theorem frozenSmallCircleTail_transports (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (smallCircleCanonicalAccess m 0)
      (diagramSmallBasedClass m δ hδ hmax) =
        boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m) := by
  have h := diagramAccessDifference_transport_boundary m δ hδ hmax
  rw [← diagramSmallCanonicalTail_transports m δ hδ hmax] at h
  unfold diagramAccessDifference at h
  rw [basedTransport_trans, native_pathTransport_symm_apply] at h
  exact h.trans (diagramSmallCanonicalTail_transports m δ hδ hmax)

@[simp] theorem diagramParallelMap_positive_cut (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementInfinity.positiveChartComplementMap m
      (diagramParallelMap m δ hδ hmax (cutSource m 0)) =
        parallelComplementMap m δ hδ hmax (cutSource m 0) :=
  congrArg (fun f : C(Circle, KnotComplement.Complement (positiveRepresentative m)) =>
    f (cutSource m 0)) (diagramParallelMap_positive m δ hδ hmax)

/-- Exact image of the explicitly constructed spatial access, with its actual endpoint cast. -/
def diagramSphereSpatialAccess (m : ℕ) (δ : ℝ) (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m))
      (parallelComplementMap m δ hδ hmax (cutSource m 0)) :=
  ((diagramSpatialAccess m δ hδ hmax).map
    (DoubleTwistComplementInfinity.positiveChartComplementMap m).continuous).cast rfl
      (diagramParallelMap_positive_cut m δ hδ hmax).symm

def frozenSmallSpherePrefix (m : ℕ) :
    Path (DoubleTwistComplementInfinity.positiveChartComplementMap m (coverBasePoint m))
      (actualSmallCircleMap m 0 1) :=
  (originalSphereAccess m 0).trans ((actualShrinkingHomotopy m 0).evalAt 1)

theorem diagramSphereSpatialAccess_eq_prefix (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    diagramSphereSpatialAccess m δ hδ hmax =
      (frozenSmallSpherePrefix m).trans (diagramSmallSphereRadialPath m δ hδ hmax) := by
  unfold diagramSphereSpatialAccess diagramSpatialAccess frozenSmallSpherePrefix
  rw [actualShrinkingHomotopy_trace]
  simp only [Path.map_trans]
  apply Path.ext
  funext t
  simp only [originalSphereAccess, diagramSmallSphereRadialPath, Path.cast_coe, Path.map_coe,
    Function.comp_apply]
  dsimp only [unitInterval] at *
  simp +unfoldPartialApp only [Path.trans_apply, Path.map_coe, Function.comp_apply]
  split_ifs <;> first
    | rfl
    | (conv_rhs => rw (config := {transparency := .default}) [Path.trans_apply]
       simp_all only [Subtype.coe_mk, Path.cast_coe, Path.map_coe, Function.comp_apply]
       rfl)
private theorem native_mapOfEq_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (hfg : f = g) {x : X} {y : Y} {hf : f x = y} {hg : g x = y}
    (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hf a = FundamentalGroup.mapOfEq g hg a := by
  cases hfg
  rfl

theorem diagramParallelClass_positive_naturality (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.mapOfEq (DoubleTwistComplementInfinity.positiveChartComplementMap m)
      (diagramParallelMap_positive_cut m δ hδ hmax)
      (FundamentalGroup.map (diagramParallelMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m)) =
        FundamentalGroup.map (parallelComplementMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m) := by
  have h := native_mapOfEq_comp (diagramParallelMap m δ hδ hmax)
    (DoubleTwistComplementInfinity.positiveChartComplementMap m) rfl
      (diagramParallelMap_positive_cut m δ hδ hmax) (diagramSourceClass m)
  rw [mapOfEq_rfl_apply] at h
  have hc : FundamentalGroup.mapOfEq
      ((DoubleTwistComplementInfinity.positiveChartComplementMap m).comp (diagramParallelMap m δ hδ hmax))
      ((congrArg (DoubleTwistComplementInfinity.positiveChartComplementMap m) rfl).trans
        (diagramParallelMap_positive_cut m δ hδ hmax)) (diagramSourceClass m) =
      FundamentalGroup.mapOfEq (parallelComplementMap m δ hδ hmax) rfl (diagramSourceClass m) :=
    native_mapOfEq_congr (diagramParallelMap_positive m δ hδ hmax) (diagramSourceClass m)
  rw [mapOfEq_rfl_apply] at hc
  exact h.symm.trans hc

/-- Native positive inclusion naturality uses the literal spatial access, not a chosen conjugator. -/
theorem diagramSphereSpatialAccess_transports (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramSphereSpatialAccess m δ hδ hmax)
      (DoubleTwistComplementInfinity.positiveInfinityGroupEquiv m (diagramSpatialClass m δ hδ hmax)) =
        FundamentalGroup.map (parallelComplementMap m δ hδ hmax) (cutSource m 0) (diagramSourceClass m) := by
  have hn := basedPathTransport_mapOfEq (DoubleTwistComplementInfinity.positiveChartComplementMap m)
    (diagramSpatialAccess m δ hδ hmax) rfl (diagramParallelMap_positive_cut m δ hδ hmax)
      (diagramSpatialClass m δ hδ hmax)
  unfold diagramSpatialClass at hn
  rw [MulEquiv.apply_symm_apply, diagramParallelClass_positive_naturality, mapOfEq_rfl_apply] at hn
  rw [DoubleTwistComplementInfinity.positiveInfinityGroupEquiv_apply]
  exact hn.symm

/-- The actual parallel class lands at the common frozen small-circle endpoint with the computed class. -/
theorem frozenSmallSpherePrefix_transports (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (frozenSmallSpherePrefix m)
      (DoubleTwistComplementInfinity.positiveInfinityGroupEquiv m (diagramSpatialClass m δ hδ hmax)) =
        diagramSmallBasedClass m δ hδ hmax := by
  have h := diagramSphereSpatialAccess_transports m δ hδ hmax
  rw [diagramSphereSpatialAccess_eq_prefix, basedTransport_trans] at h
  unfold diagramSmallBasedClass
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath (diagramSmallSphereRadialPath m δ hδ hmax)).injective
  rw [MulEquiv.apply_symm_apply]
  exact h

/-- Full actual based boundary comparison in the existing positive infinity/meridian basepoint interface. -/
theorem diagramSpatialClass_boundary (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementPushout.positiveBoundaryGroupEquiv m (diagramSpatialClass m δ hδ hmax) =
      boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m) := by
  have h := frozenSmallSpherePrefix_transports m δ hδ hmax
  unfold frozenSmallSpherePrefix at h
  rw [basedTransport_trans] at h
  change FundamentalGroup.fundamentalGroupMulEquivOfPath (cutPeripheralWhisker m 0)
    (DoubleTwistComplementInfinity.positiveInfinityGroupEquiv m (diagramSpatialClass m δ hδ hmax)) = _
  unfold cutPeripheralWhisker
  rw [basedTransport_trans, basedTransport_trans, h]
  exact frozenSmallCircleTail_transports m δ hδ hmax

/-- All sufficiently small literal parallels represent exactly the same original based spatial class. -/
theorem diagramSpatialClass_radius_independent (m : ℕ) (δ δ' : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m)
    (hδ' : 0 < δ') (hmax' : δ' ≤ parallelRadiusBound m) :
    diagramSpatialClass m δ hδ hmax = diagramSpatialClass m δ' hδ' hmax' := by
  apply (DoubleTwistComplementPushout.positiveBoundaryGroupEquiv m).injective
  rw [diagramSpatialClass_boundary, diagramSpatialClass_boundary]

/-- Exact actual quotient checkpoint for a later geometric word calculation. No word is asserted here. -/
theorem diagramSpatialClass_cutPresented (m : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hmax : δ ≤ parallelRadiusBound m) :
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m (diagramSpatialClass m δ hδ hmax) =
      DoubleTwistComplementPushout.positiveComplementPi1EquivCutPresented m
        (boundaryComplementHom (positiveRepresentative m) (diagramTorusClass m)) := by
  rw [← diagramSpatialClass_boundary m δ hδ hmax]
  change DoubleTwistComplementPushout.spatialPi1EquivCutPresented m _ =
    DoubleTwistComplementPushout.spatialPi1EquivCutPresented m
      ((DoubleTwistComplementPushout.positiveBoundaryGroupEquiv m).symm
        (DoubleTwistComplementPushout.positiveBoundaryGroupEquiv m _))
  rw [MulEquiv.symm_apply_apply]

end KnotHolonomy.Family.DoubleTwistBoundaryLongitudeTrace
