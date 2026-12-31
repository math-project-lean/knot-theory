import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.QuaternionConjugationOnTheFullNineSlotsIsAContinuousRotationOfActualCurvatures

universe u

/-- Insert the three imaginary components into the four Hamilton slots. -/
private def insertImaginary {G : Type*} [Zero G] (f : Fin 3 → G) : Fin 4 → G :=
  Fin.cases 0 f

/-- The real slot stays fixed and each imaginary slot changes sign. -/
private def conjugateTuple {G : Type*} [Neg G] (v : Fin 4 → G) : Fin 4 → G :=
  Fin.cases (v 0) (fun i => -v i.succ)

/-- First multiply on the left by the original gauge, then on the right by its conjugate. -/
private def applyBothActions {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L R : (Fin 4 → A) →L[ℝ] (Fin 4 → G) →L[ℝ] (Fin 4 → G))
    (v : Fin 4 → A) (f : Fin 3 → G) : Fin 4 → G :=
  R (conjugateTuple v) (L v (insertImaginary f))

private theorem continuous_rotation {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L R : (Fin 4 → A) →L[ℝ] (Fin 4 → G) →L[ℝ] (Fin 4 → G)) :
    Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) => fun i : Fin 3 =>
      applyBothActions L R q.1 q.2 i.succ) := by
  have hIn : Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) => insertImaginary q.2) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [insertImaginary, Fin.cases_zero] using
        (continuous_const : Continuous (fun _ : (Fin 4 → A) × (Fin 3 → G) => (0 : G)))
    · change Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) => q.2 j)
      exact (continuous_apply j).comp continuous_snd
  have hAdj : Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) => conjugateTuple q.1) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) => q.1 0)
      exact (continuous_apply (0 : Fin 4)).comp continuous_fst
    · change Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) => -q.1 j.succ)
      exact ((continuous_apply j.succ).comp continuous_fst).neg
  have hLeft : Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) =>
      L q.1 (insertImaginary q.2)) :=
    (L.continuous.comp continuous_fst).clm_apply hIn
  have hBoth : Continuous (fun q : (Fin 4 → A) × (Fin 3 → G) =>
      applyBothActions L R q.1 q.2) :=
    (R.continuous.comp hAdj).clm_apply hLeft
  exact continuous_pi fun i => (continuous_apply i.succ).comp hBoth

private theorem rotation_bound {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L R : (Fin 4 → A) →L[ℝ] (Fin 4 → G) →L[ℝ] (Fin 4 → G))
    (v : Fin 4 → A) (f : Fin 3 → G) :
    ‖fun i : Fin 3 => applyBothActions L R v f i.succ‖ ≤
      (‖R‖ * ‖L‖ + 1) * ‖v‖ ^ 2 * ‖f‖ := by
  have hIn : ‖insertImaginary f‖ ≤ ‖f‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [insertImaginary, Fin.cases_zero, norm_zero] using norm_nonneg f
    · simpa only [insertImaginary, Fin.cases_succ] using norm_le_pi_norm f j
  have hAdj : ‖conjugateTuple v‖ ≤ ‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [conjugateTuple, Fin.cases_zero] using norm_le_pi_norm v 0
    · simpa only [conjugateTuple, Fin.cases_succ, norm_neg] using norm_le_pi_norm v j.succ
  have hLeft : ‖L v (insertImaginary f)‖ ≤ ‖L‖ * ‖v‖ * ‖f‖ :=
    (L.le_opNorm₂ v (insertImaginary f)).trans
      (mul_le_mul_of_nonneg_left hIn (mul_nonneg (norm_nonneg L) (norm_nonneg v)))
  have hOuter : ‖R‖ * ‖conjugateTuple v‖ ≤ ‖R‖ * ‖v‖ :=
    mul_le_mul_of_nonneg_left hAdj (norm_nonneg R)
  calc
    ‖fun i : Fin 3 => applyBothActions L R v f i.succ‖ ≤ ‖applyBothActions L R v f‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        (fun i => norm_le_pi_norm (applyBothActions L R v f) i.succ)
    _ ≤ ‖R‖ * ‖conjugateTuple v‖ * ‖L v (insertImaginary f)‖ :=
      R.le_opNorm₂ (conjugateTuple v) (L v (insertImaginary f))
    _ ≤ (‖R‖ * ‖v‖) * (‖L‖ * ‖v‖ * ‖f‖) :=
      mul_le_mul hOuter hLeft (norm_nonneg _) (mul_nonneg (norm_nonneg R) (norm_nonneg v))
    _ = (‖R‖ * ‖L‖) * ‖v‖ ^ 2 * ‖f‖ := by ring
    _ ≤ (‖R‖ * ‖L‖ + 1) * ‖v‖ ^ 2 * ‖f‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg ‖v‖))
        (norm_nonneg f)

/-- The ordered product preserves the purely imaginary quaternion subspace. -/
private theorem re_conjugated_eq_zero (a b : Quaternion ℝ) (hb : b.re = 0) :
    (a * b * star a).re = 0 := by
  have hStar : star b = -b := by
    apply Quaternion.ext
    · rw [Quaternion.re_star]
      change b.re = -b.re
      simp [hb]
    · rfl
    · rfl
    · rfl
  have hOpposite : star (a * b * star a) = -(a * b * star a) := by
    simp only [star_mul, star_star, hStar, neg_mul, mul_neg, mul_assoc]
  have hReal : (star (a * b * star a)).re = (-(a * b * star a)).re :=
    congrArg (fun q : Quaternion ℝ => q.re) hOpposite
  rw [Quaternion.re_star] at hReal
  change (a * b * star a).re = -(a * b * star a).re at hReal
  linarith

/-- Once the product has real part zero, its imaginary slots recover the full quaternion. -/
private theorem read_projected_imaginary (w : Fin 4 → ℝ) (q : Quaternion ℝ)
    (hw : (⟨w 0, w 1, w 2, w 3⟩ : Quaternion ℝ) = q) (hq : q.re = 0) :
    (⟨0, w (0 : Fin 3).succ, w (1 : Fin 3).succ, w (2 : Fin 3).succ⟩ : Quaternion ℝ) =
      q := by
  have hI : w 1 = q.imI := congrArg (fun a : Quaternion ℝ => a.imI) hw
  have hJ : w 2 = q.imJ := congrArg (fun a : Quaternion ℝ => a.imJ) hw
  have hK : w 3 = q.imK := congrArg (fun a : Quaternion ℝ => a.imK) hw
  apply Quaternion.ext
  · exact hq.symm
  · exact hI
  · exact hJ
  · exact hK

/-- Pointwise equality on every ordered pair detects each of the three actual L² elements. -/
private theorem imaginary_read_ext {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Fin 3 → Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 μ)
    (h : ∀ᵐ p ∂μ, ∀ i j : Fin 3,
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Quaternion ℝ) =
        ⟨0, g 0 p (i,j), g 1 p (i,j), g 2 p (i,j)⟩) :
    f = g := by
  funext k
  apply Lp.ext
  filter_upwards [h] with p hp
  apply PiLp.ext
  rintro ⟨i, j⟩
  fin_cases k
  · exact congrArg (fun q : Quaternion ℝ => q.imI) (hp i j)
  · exact congrArg (fun q : Quaternion ℝ => q.imJ) (hp i j)
  · exact congrArg (fun q : Quaternion ℝ => q.imK) (hp i j)


theorem actual_three_component_conjugation_has_exact_ordered_readback_bound_and_continuity :
  let E := EuclideanSpace ℝ (Fin 3)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let Y := EuclideanSpace ℝ (Fin 3 × Fin 3)
    let Y₂ := Lp Y 2 μ
    let Q₀ := Quaternion ℝ
    let V₀ := Fin 3 → Y₂
    let quat := fun (v : Fin 4 → ℝ) => (⟨v 0, v 1, v 2, v 3⟩ : Q₀)
    let val := fun (v : Fin 4 → X) (p : E) => quat (fun k => ext (v k) p)
    let slot := fun (w : Fin 4 → Y₂) (p : E) (i j : Fin 3) =>
      quat (fun k => w k p (i,j))
    let read := fun (f : V₀) (p : E) (i j : Fin 3) =>
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Q₀)
    ∀ L R : (Fin 4 → X) →L[ℝ] (Fin 4 → Y₂) →L[ℝ] (Fin 4 → Y₂),
      (∀ (v : Fin 4 → X) (w : Fin 4 → Y₂), ∀ᵐ p ∂μ, ∀ i j : Fin 3,
        slot (L v w) p i j = val v p * slot w p i j ∧
        slot (R v w) p i j = slot w p i j * val v p) →
      ∃ (Rot : (Fin 4 → X) × V₀ → V₀) (c : ℝ), Continuous Rot ∧ 0 < c ∧
        (∀ v f, ‖Rot (v,f)‖ ≤ c * ‖v‖ ^ 2 * ‖f‖) ∧
        (∀ (v : Fin 4 → X) (f h : V₀), h = Rot (v,f) ↔
          ∀ᵐ p ∂μ, ∀ i j, read h p i j = val v p * read f p i j * star (val v p)) := by
  intro E B μ K X ext Y Y₂ Q₀ V₀ quat val slot read L R hActions
  let Rot : (Fin 4 → X) × V₀ → V₀ :=
    fun q i => applyBothActions L R q.1 q.2 i.succ
  have hAdj (v : Fin 4 → X) (p : E) : val (conjugateTuple v) p = star (val v p) := by
    have hExt (u : X) : ext (-u) p = -ext u p := by
      change (if h : p ∈ K then (-u) ⟨p, h⟩ else 0) =
        -(if h : p ∈ K then u ⟨p, h⟩ else 0)
      split_ifs
      · rfl
      · exact (neg_zero : -(0 : ℝ) = 0).symm
    apply Quaternion.ext
    · rw [Quaternion.re_star]
      rfl
    · exact hExt (v 1)
    · exact hExt (v 2)
    · exact hExt (v 3)
  have hRead (v : Fin 4 → X) (f : V₀) : ∀ᵐ p ∂μ, ∀ i j : Fin 3,
      read (Rot (v, f)) p i j = val v p * read f p i j * star (val v p) := by
    filter_upwards [hActions v (insertImaginary f),
      hActions (conjugateTuple v) (L v (insertImaginary f)), Lp.coeFn_zero Y 2 μ]
      with p hLeft hRight hZero
    intro i j
    have hIn : slot (insertImaginary f) p i j = read f p i j := by
      apply Quaternion.ext
      · exact congrArg (fun y : Y => y (i, j)) hZero
      · rfl
      · rfl
      · rfl
    have hOrder : slot (applyBothActions L R v f) p i j =
        val v p * read f p i j * star (val v p) := by
      change slot (R (conjugateTuple v) (L v (insertImaginary f))) p i j = _
      rw [(hRight i j).2, (hLeft i j).1, hIn, hAdj]
    exact read_projected_imaginary (fun k => applyBothActions L R v f k p (i, j))
      _ hOrder (re_conjugated_eq_zero (val v p) (read f p i j) rfl)
  refine ⟨Rot, ‖R‖ * ‖L‖ + 1, continuous_rotation L R, ?_, rotation_bound L R, ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg R) (norm_nonneg L)) zero_lt_one
  intro v f h
  constructor
  · rintro rfl
    exact hRead v f
  · intro hReadback
    apply imaginary_read_ext μ h (Rot (v, f))
    filter_upwards [hReadback, hRead v f] with p hp hRot
    exact fun i j => (hp i j).trans (hRot i j).symm

end KnotHolonomy.ProofExecution20261113.QuaternionConjugationOnTheFullNineSlotsIsAContinuousRotationOfActualCurvatures

