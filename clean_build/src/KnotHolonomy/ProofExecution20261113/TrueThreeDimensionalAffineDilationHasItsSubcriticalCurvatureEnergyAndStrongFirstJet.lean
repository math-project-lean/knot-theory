import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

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

namespace KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Form := Space →L[ℝ] Matrix2
private abbrev dilation (A : Space → Form) (t : ℝ) (p : Space) := t • A (t • p)
private abbrev axis (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
private abbrev entries (A : Space → Form) (p : Space) (i j : Fin 3) :=
  matrixFormCurvature A p (axis i) (axis j)
private abbrev density (A : Space → Form) (p : Space) : ℝ := ‖entries A p‖ ^ 2

/-- The affine input map contributes one scale and the coefficient contributes the other. -/
private theorem dilation_jet (A : Space → Form) (hA : ContDiff ℝ 1 A) (t : ℝ) :
    ContDiff ℝ 1 (dilation A t) ∧
    (∀ p : Space, fderiv ℝ (dilation A t) p = t ^ 2 • fderiv ℝ A (t • p)) ∧
    (∀ p u v : Space, matrixFormCurvature (dilation A t) p u v =
      t ^ 2 • matrixFormCurvature A (t • p) u v) := by
  have hInput : ContDiff ℝ 1 (fun p : Space => t • p) :=
    contDiff_id.const_smul t
  have hDerivative (p : Space) :
      fderiv ℝ (dilation A t) p = t ^ 2 • fderiv ℝ A (t • p) := by
    have hp : HasFDerivAt (fun x : Space => t • x) (t • ContinuousLinearMap.id ℝ Space) p :=
      (hasFDerivAt_id p).const_smul t
    have hAp := hA.differentiable (by simp) (t • p)
    have hCombined : HasFDerivAt (dilation A t)
        (t • (fderiv ℝ A (t • p)).comp (t • ContinuousLinearMap.id ℝ Space)) p :=
      (hAp.hasFDerivAt.comp p hp).const_smul t
    rw [hCombined.fderiv]
    apply ContinuousLinearMap.ext
    intro w
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul, pow_two]
  refine ⟨(hA.comp hInput).const_smul t, hDerivative, ?_⟩
  intro p u v
  have hProduct (M N : Matrix2) : (t • M) * (t • N) = t ^ 2 • (M * N) := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pow_two]
  unfold matrixFormCurvature
  simp only [hDerivative p, dilation, smul_apply, hProduct,
    ← smul_sub, ← smul_add]

/-- The pushforward of the unit ball measure uses the Jacobian of the Euclidean three-space. -/
private theorem integral_dilation (t : ℝ) (ht : 0 < t) (f : Space → ℝ) :
    (∫ p in Metric.ball (0 : Space) 1, f (t • p)) =
      (t ^ 3)⁻¹ * ∫ q in Metric.ball (0 : Space) t, f q := by
  let S : Set Space := Metric.ball 0 1
  let T : Space → Space := fun p => t • p
  have hEmbedding : MeasurableEmbedding T :=
    (Homeomorph.smulOfNeZero t ht.ne' : Space ≃ₜ Space).measurableEmbedding
  have hImage : T '' S = Metric.ball (0 : Space) t := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p ∈ Metric.ball (0 : Space) 1 at hp
      change t • p ∈ Metric.ball (0 : Space) t
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hNorm := mem_ball_zero_iff.mp hp
      simpa only [mul_one] using mul_lt_mul_of_pos_left hNorm ht
    · intro hq
      refine ⟨t⁻¹ • q, ?_, ?_⟩
      · change t⁻¹ • q ∈ Metric.ball (0 : Space) 1
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
        have hNorm := mem_ball_zero_iff.mp hq
        simpa only [inv_mul_cancel₀ ht.ne'] using
          mul_lt_mul_of_pos_left hNorm (inv_pos.mpr ht)
      · change t • (t⁻¹ • q) = q
        rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hMap :
      Measure.map T (volume : Measure Space) =
        ENNReal.ofReal ((t ^ 3)⁻¹) • (volume : Measure Space) := by
    simpa only [T, finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le 3))] using
      Measure.map_addHaar_smul (volume : Measure Space) ht.ne'
  have hRestrict :
      Measure.map T ((volume : Measure Space).restrict S) =
        ENNReal.ofReal ((t ^ 3)⁻¹) • (volume : Measure Space).restrict (Metric.ball 0 t) := by
    calc
      Measure.map T ((volume : Measure Space).restrict S) =
          (Measure.map T (volume : Measure Space)).restrict (T '' S) := by
        rw [hEmbedding.restrict_map, Set.preimage_image_eq S hEmbedding.injective]
      _ = _ := by rw [hMap, hImage, Measure.restrict_smul]
  change (∫ p, f (T p) ∂volume.restrict S) = _
  rw [← hEmbedding.integral_map f, hRestrict, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg ht.le 3)), smul_eq_mul]

private theorem dilation_energy (A : Space → Form) (hA : ContDiff ℝ 1 A)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ p in Metric.ball (0 : Space) 1, density (dilation A t) p) =
      t * (∫ q in Metric.ball (0 : Space) t, density A q) ∧
    (∫ p in Metric.ball (0 : Space) 1, density (dilation A t) p) ≤
      t * (∫ q in Metric.ball (0 : Space) 1, density A q) := by
  have hCurvature := (dilation_jet A hA t).2.2
  have hDensity (p : Space) : density (dilation A t) p = t ^ 4 * density A (t • p) := by
    have hEntries : entries (dilation A t) p = t ^ 2 • entries A (t • p) := by
      funext i j
      exact hCurvature p (axis i) (axis j)
    change ‖entries (dilation A t) p‖ ^ 2 = t ^ 4 * ‖entries A (t • p)‖ ^ 2
    rw [hEntries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    ring
  have hEquality :
      (∫ p in Metric.ball (0 : Space) 1, density (dilation A t) p) =
        t * (∫ q in Metric.ball (0 : Space) t, density A q) := by
    have hFun : density (dilation A t) = fun p => t ^ 4 * density A (t • p) :=
      funext hDensity
    rw [hFun, integral_const_mul]
    rcases eq_or_lt_of_le ht.1 with hZero | hPos
    · simp [← hZero]
    · rw [integral_dilation t hPos]
      have hScale : t ^ 4 * (t ^ 3)⁻¹ = t := by
        field_simp [hPos.ne']
      rw [← mul_assoc, hScale]
  refine ⟨hEquality, ?_⟩
  rw [hEquality]
  apply mul_le_mul_of_nonneg_left _ ht.1
  have hJet : Continuous (fderiv ℝ A) := hA.continuous_fderiv (by simp)
  have hEntries : Continuous (entries A) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have hFirst (i j : Fin 3) :
        Continuous (fun p : Space => fderiv ℝ A p (axis i) (axis j)) :=
      (hJet.clm_apply continuous_const).clm_apply continuous_const
    have hCoeff (i : Fin 3) : Continuous (fun p : Space => A p (axis i)) :=
      hA.continuous.clm_apply continuous_const
    exact ((hFirst i j).sub (hFirst j i)).add
      (((hCoeff i).matrix_mul (hCoeff j)).sub ((hCoeff j).matrix_mul (hCoeff i)))
  have hContinuous : Continuous (density A) := hEntries.norm.pow 2
  have hIntegral : IntegrableOn (density A) (Metric.ball (0 : Space) 1) := by
    have hClosed : IntegrableOn (density A) (Metric.closedBall (0 : Space) 1) :=
      hContinuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    exact hClosed.mono_set Metric.ball_subset_closedBall
  exact setIntegral_mono_set hIntegral (Filter.Eventually.of_forall (fun p => sq_nonneg _))
    (Metric.ball_subset_ball ht.2).eventuallyLE

set_option synthInstance.maxHeartbeats 220000 in
/-- Both components of the first jet are jointly continuous. On a compact time
interval times the closed unit ball their squared distance has one integrable bound. -/
private theorem dilation_gap (A : Space → Form) (hA : ContDiff ℝ 1 A) (t : ℝ) :
    Tendsto (fun s => ∫ p in Metric.ball (0 : Space) 1,
      ‖dilation A s p - dilation A t p‖ ^ 2 +
        ‖fderiv ℝ (dilation A s) p - fderiv ℝ (dilation A t) p‖ ^ 2) (𝓝 t) (𝓝 0) := by
  let B : Set Space := Metric.ball 0 1
  let μ : Measure Space := volume.restrict B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hCompact : IsCompact (Metric.closedBall (0 : Space) 1) :=
    isCompact_closedBall _ _
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top hCompact.measure_ne_top (measure_mono Metric.ball_subset_closedBall))
  let J := fun (s : ℝ) (p : Space) => s ^ 2 • fderiv ℝ A (s • p)
  let G := fun z : ℝ × Space =>
    dist (dilation A z.1 z.2) (dilation A t z.2) ^ 2 +
      dist (J z.1 z.2) (J t z.2) ^ 2
  have hScaled : Continuous (fun z : ℝ × Space => z.1 • z.2) :=
    continuous_fst.smul continuous_snd
  have hD : Continuous (fun z : ℝ × Space => dilation A z.1 z.2) :=
    continuous_fst.smul (hA.continuous.comp hScaled)
  have hJ : Continuous (fun z : ℝ × Space => J z.1 z.2) :=
    (continuous_fst.pow 2).smul ((hA.continuous_fderiv (by simp)).comp hScaled)
  have hG : Continuous G := by
    have hFixed : Continuous (fun z : ℝ × Space => (t, z.2)) :=
      continuous_const.prodMk continuous_snd
    exact ((hD.dist (hD.comp hFixed)).pow 2).add
      ((hJ.dist (hJ.comp hFixed)).pow 2)
  let K : Set (ℝ × Space) := Metric.closedBall t 1 ×ˢ Metric.closedBall 0 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hCompact
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hDerivative (s : ℝ) (p : Space) : fderiv ℝ (dilation A s) p = J s p :=
    (dilation_jet A hA s).2.1 p
  have hValue (s : ℝ) (p : Space) :
      ‖dilation A s p - dilation A t p‖ ^ 2 +
        ‖fderiv ℝ (dilation A s) p - fderiv ℝ (dilation A t) p‖ ^ 2 = G (s, p) := by
    unfold G
    rw [dist_eq_norm (dilation A s p) (dilation A t p), dist_eq_norm (J s p) (J t p),
      hDerivative s p, hDerivative t p]
  have hIntegral :
      (fun s => ∫ p in Metric.ball (0 : Space) 1, ‖dilation A s p - dilation A t p‖ ^ 2 +
        ‖fderiv ℝ (dilation A s) p - fderiv ℝ (dilation A t) p‖ ^ 2) =
        (fun s => ∫ p, G (s, p) ∂μ) := by
    funext s
    exact congrArg (fun f : Space → ℝ => ∫ p, f p ∂μ) (funext (hValue s))
  rw [hIntegral]
  have hConvergence :
      Tendsto (fun s => ∫ p, G (s, p) ∂μ) (𝓝 t) (𝓝 (∫ _ : Space, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun s =>
        (hG.comp (continuous_const.prodMk continuous_id : Continuous (fun p : Space => (s, p)))).aestronglyMeasurable)
    · filter_upwards [Metric.closedBall_mem_nhds t zero_lt_one] with s hs
      filter_upwards [ae_restrict_mem hB] with p hp
      exact hC (s, p) ⟨hs, Metric.ball_subset_closedBall hp⟩
    · exact integrable_const C
    · refine Filter.Eventually.of_forall (fun p => ?_)
      have hAlong : Continuous (fun s : ℝ => G (s, p)) :=
        hG.comp (continuous_id.prodMk continuous_const)
      have hZero : G (t, p) = 0 := by
        simp only [G, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      have hLimit : Tendsto (fun s : ℝ => G (s, p)) (𝓝 t) (𝓝 (G (t, p))) :=
        hAlong.continuousAt
      simpa only [hZero] using hLimit
  simpa only [integral_zero] using hConvergence

theorem the_three_dimensional_curvature_dilation_has_the_true_radius_factor_and_strong_first_jet_continuity :
  let E := EuclideanSpace ℝ (Fin 3)
    let W := E →L[ℝ] Matrix2
    let D := fun (A : E → W) (t : ℝ) (p : E) => t • A (t • p)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let F := fun (A : E → W) (p : E) (i j : Fin 3) => matrixFormCurvature A p (e i) (e j)
    let energy := fun (A : E → W) (r : ℝ) =>
      ∫ p in Metric.ball (0 : E) r, ‖F A p‖ ^ 2
    let gap := fun (A B : E → W) =>
      ∫ p in Metric.ball (0 : E) 1, ‖A p - B p‖ ^ 2 +
        ‖fderiv ℝ A p - fderiv ℝ B p‖ ^ 2
    ∀ A : E → W, ContDiff ℝ 1 A →
    (D A 0 = 0 ∧ D A 1 = A) ∧
    (∀ t : ℝ, ContDiff ℝ 1 (D A t) ∧
      (∀ p : E, fderiv ℝ (D A t) p = t^2 • fderiv ℝ A (t • p)) ∧
      (∀ p u v : E, matrixFormCurvature (D A t) p u v =
        t^2 • matrixFormCurvature A (t • p) u v)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, energy (D A t) 1 = t * energy A t ∧
      energy (D A t) 1 ≤ t * energy A 1) ∧
    (∀ t : ℝ, Tendsto (fun s => gap (D A s) (D A t)) (𝓝 t) (𝓝 0)) := by
  dsimp only
  intro A hA
  refine ⟨⟨?_, ?_⟩, dilation_jet A hA, dilation_energy A hA, dilation_gap A hA⟩
  · funext p
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℝ) • A ((0 : ℝ) • p) v = (0 : Matrix2)
    exact zero_smul ℝ _
  · funext p
    change dilation A 1 p = A p
    simp [dilation]

end KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet
