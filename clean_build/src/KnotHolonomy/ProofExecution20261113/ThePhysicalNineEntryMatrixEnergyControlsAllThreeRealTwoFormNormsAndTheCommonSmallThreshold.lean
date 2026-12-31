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

namespace KnotHolonomy.ProofExecution20261113.ThePhysicalNineEntryMatrixEnergyControlsAllThreeRealTwoFormNormsAndTheCommonSmallThreshold

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev OrderedPair := Fin 3 × Fin 3
private abbrev MatrixTwoForm := Fin 3 → Fin 3 → Matrix2
private abbrev TwoFormSpace := EuclideanSpace ℝ OrderedPair
private abbrev ballMeasure : Measure Space :=
  (volume : Measure Space).restrict (Metric.ball (0 : Space) 1)
private abbrev Curvature := Fin 3 → Lp TwoFormSpace 2 ballMeasure

private def quaternionReading (f : Curvature) (p : Space) (i j : Fin 3) :
    Quaternion ℝ :=
  ⟨0, f 0 p (i, j), f 1 p (i, j), f 2 p (i, j)⟩

private def matrixEnergy (b : Space → MatrixTwoForm) : ℝ :=
  ∫ p, ‖b p‖ ^ 2 ∂ballMeasure

/-- Each imaginary slot is bounded by the quaternion norm, in the given order. -/
private theorem imaginary_square_le (x : Fin 3 → ℝ) (k : Fin 3) :
    x k ^ 2 ≤ ‖(⟨0, x 0, x 1, x 2⟩ : Quaternion ℝ)‖ ^ 2 := by
  have hnorm :
      ‖(⟨0, x 0, x 1, x 2⟩ : Quaternion ℝ)‖ ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    change (0 : ℝ) ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = _
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  rw [hnorm]
  fin_cases k
  · change x 0 ^ 2 ≤ _
    linarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  · change x 1 ^ 2 ≤ _
    linarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  · change x 2 ^ 2 ≤ _
    linarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- The two outer supremum norms control each original matrix without changing
the matrix norm used by the given continuous linear map. -/
private theorem matrix_slot_square_le (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (b : MatrixTwoForm) (i j : Fin 3) :
    ‖ψ (b i j)‖ ^ 2 ≤ ‖ψ‖ ^ 2 * ‖b‖ ^ 2 := by
  have hrow : ‖b i‖ ≤ ‖b‖ := norm_le_pi_norm b i
  have hentry : ‖b i j‖ ≤ ‖b i‖ := norm_le_pi_norm (b i) j
  have hmap : ‖ψ (b i j)‖ ≤ ‖ψ‖ * ‖b i j‖ := ψ.le_opNorm (b i j)
  have hfull : ‖ψ (b i j)‖ ≤ ‖ψ‖ * ‖b‖ :=
    hmap.trans (mul_le_mul_of_nonneg_left (hentry.trans hrow) (norm_nonneg ψ))
  rw [← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg (ψ (b i j))) (mul_nonneg (norm_nonneg ψ) (norm_nonneg b))).2 hfull

/-- The reduced scalar coordinates are measured in the Euclidean norm on the
nine ordered pairs. Each summand uses the same bound from the same tensor. -/
private theorem pointwise_two_form_energy (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (b : Space → MatrixTwoForm) (f : Curvature)
    (hread : ∀ᵐ p ∂ballMeasure, ∀ i j, quaternionReading f p i j = ψ (b p i j)) :
    ∀ᵐ p ∂ballMeasure, ∀ k, ‖f k p‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * ‖b p‖ ^ 2 := by
  filter_upwards [hread] with p hp
  intro k
  have hcoordinate (ij : OrderedPair) :
      f k p ij ^ 2 ≤ ‖ψ‖ ^ 2 * ‖b p‖ ^ 2 := by
    calc
      f k p ij ^ 2 ≤ ‖quaternionReading f p ij.1 ij.2‖ ^ 2 :=
        imaginary_square_le (fun k' => f k' p ij) k
      _ = ‖ψ (b p ij.1 ij.2)‖ ^ 2 := by rw [hp]
      _ ≤ ‖ψ‖ ^ 2 * ‖b p‖ ^ 2 := matrix_slot_square_le ψ (b p) ij.1 ij.2
  calc
    ‖f k p‖ ^ 2 = ∑ ij : OrderedPair, f k p ij ^ 2 :=
      EuclideanSpace.real_norm_sq_eq _
    _ ≤ ∑ _ : OrderedPair, ‖ψ‖ ^ 2 * ‖b p‖ ^ 2 :=
      Finset.sum_le_sum (fun ij _ => hcoordinate ij)
    _ = 9 * ‖ψ‖ ^ 2 * ‖b p‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul]
      ring

/-- The pointwise comparison is integrable on the actual restricted ball.
For the scalar density we use the same L² representative as in the reading. -/
private theorem integrated_two_form_energy (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (b : Space → MatrixTwoForm) (f : Curvature) (hb : Continuous b)
    (hpointwise : ∀ᵐ p ∂ballMeasure, ∀ k, ‖f k p‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * ‖b p‖ ^ 2) :
    ∀ k, ‖f k‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * matrixEnergy b := by
  have hcompact : IsCompact (Metric.closedBall (0 : Space) 1) :=
    isCompact_closedBall _ _
  have hmatrix : Integrable (fun p => ‖b p‖ ^ 2) ballMeasure :=
    ((hb.norm.pow 2).continuousOn.integrableOn_compact hcompact).mono_set
      Metric.ball_subset_closedBall
  let K : ℝ := 9 * ‖ψ‖ ^ 2
  have hupper : Integrable (fun p => K * ‖b p‖ ^ 2) ballMeasure :=
    hmatrix.const_mul K
  intro k
  have hscalar : Integrable (fun p => ‖f k p‖ ^ 2) ballMeasure := by
    have hLp := (Lp.memLp (f k)).integrable_norm_rpow
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hLp
  have hnorm : ‖f k‖ ^ 2 = ∫ p, ‖f k p‖ ^ 2 ∂ballMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  calc
    ‖f k‖ ^ 2 = ∫ p, ‖f k p‖ ^ 2 ∂ballMeasure := hnorm
    _ ≤ ∫ p, K * ‖b p‖ ^ 2 ∂ballMeasure :=
      integral_mono_ae hscalar hupper (hpointwise.mono (fun _ hp => hp k))
    _ = 9 * ‖ψ‖ ^ 2 * matrixEnergy b := integral_const_mul K _

/-- Taking the maximum over the three scalar components preserves their common
squared bound. -/
private theorem product_norm_square_le (f : Curvature) (T : ℝ) (hT : 0 ≤ T)
    (h : ∀ k, ‖f k‖ ^ 2 ≤ T) : ‖f‖ ^ 2 ≤ T := by
  have hroot : (Real.sqrt T) ^ 2 = T := Real.sq_sqrt hT
  have hcomponent (k : Fin 3) : ‖f k‖ ≤ Real.sqrt T := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [hroot]
    exact h k
  have hmax : ‖f‖ ≤ Real.sqrt T :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 hcomponent
  rw [← hroot]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hmax

theorem the_pointwise_matrix_energy_controls_the_ordered_quaternion_two_form_and_one_uniform_choice_of_threshold :
  let E := EuclideanSpace ℝ (Fin 3)
    let μ := (volume : Measure E).restrict (Metric.ball (0 : E) 1)
    let Q₀ := Quaternion ℝ
    let V₀ := Fin 3 → Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 μ
    let read := fun (f : V₀) (p : E) (i j : Fin 3) =>
      (⟨0, f 0 p (i,j), f 1 p (i,j), f 2 p (i,j)⟩ : Q₀)
    let M₂ := Fin 3 → Fin 3 → Matrix2
    let en := fun (b : E → M₂) => ∫ p, ‖b p‖ ^ 2 ∂μ
    ∀ (ψ : Matrix2 →L[ℝ] Q₀) (c ε : ℝ), 0 < c → 0 < ε →
      let d := 3 * (‖ψ‖ + 1)
      (∀ (b : E → M₂) (f : V₀), Continuous b →
      (∀ᵐ p ∂μ, ∀ i j, read f p i j = ψ (b p i j)) →
        (∀ᵐ p ∂μ, ∀ k, ‖f k p‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * ‖b p‖ ^ 2) ∧
        (∀ k, ‖f k‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * en b) ∧
        ‖f‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * en b) ∧
      ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ 0 < C₀ ∧ d * η₀ ≤ ε ∧ C₀ = 2 * c * d ∧
        ∀ (b : E → M₂) (f : V₀), Continuous b →
      (∀ᵐ p ∂μ, ∀ i j, read f p i j = ψ (b p i j)) →
        ∀ η : ℝ, 0 ≤ η → η ≤ η₀ → en b ≤ η ^ 2 →
          ‖f‖ ≤ d * η ∧ ‖f‖ ≤ ε ∧ ∀ z : ℝ, z ≤ 2 * c * ‖f‖ → z ≤ C₀ * η := by
  dsimp only
  intro ψ c ε hc hε
  have hcomparison (b : Space → MatrixTwoForm) (f : Curvature) (hb : Continuous b)
      (hread : ∀ᵐ p ∂ballMeasure, ∀ i j, quaternionReading f p i j = ψ (b p i j)) :
      (∀ᵐ p ∂ballMeasure, ∀ k, ‖f k p‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * ‖b p‖ ^ 2) ∧
      (∀ k, ‖f k‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * matrixEnergy b) ∧
      ‖f‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * matrixEnergy b := by
    have hp := pointwise_two_form_energy ψ b f hread
    have hi := integrated_two_form_energy ψ b f hb hp
    have henergy : 0 ≤ matrixEnergy b :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hbound : 0 ≤ 9 * ‖ψ‖ ^ 2 * matrixEnergy b :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) henergy
    exact ⟨hp, hi, product_norm_square_le f _ hbound hi⟩
  refine ⟨hcomparison, ?_⟩
  let d : ℝ := 3 * (‖ψ‖ + 1)
  let η₀ : ℝ := ε / d
  have hnorm : 0 ≤ ‖ψ‖ := norm_nonneg ψ
  have hd : 0 < d := by dsimp [d]; positivity
  have hη₀ : 0 < η₀ := div_pos hε hd
  have hthreshold : d * η₀ = ε := by
    dsimp [η₀]
    field_simp
  change ∃ η₀ C₀ : ℝ, 0 < η₀ ∧ 0 < C₀ ∧ d * η₀ ≤ ε ∧ C₀ = 2 * c * d ∧ _
  refine ⟨η₀, 2 * c * d, hη₀, by positivity, hthreshold.le, rfl, ?_⟩
  intro b f hb hread η hη hηle henergy
  have hsq := (hcomparison b f hb hread).2.2
  have hfactor : 0 ≤ 9 * ‖ψ‖ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hlinear : ‖f‖ ≤ 3 * ‖ψ‖ * η := by
    have hright : 0 ≤ 3 * ‖ψ‖ * η :=
      mul_nonneg (mul_nonneg (by norm_num) hnorm) hη
    apply (sq_le_sq₀ (norm_nonneg _) hright).1
    calc
      ‖f‖ ^ 2 ≤ 9 * ‖ψ‖ ^ 2 * matrixEnergy b := hsq
      _ ≤ 9 * ‖ψ‖ ^ 2 * η ^ 2 := mul_le_mul_of_nonneg_left henergy hfactor
      _ = (3 * ‖ψ‖ * η) ^ 2 := by ring
  have hwide : 3 * ‖ψ‖ ≤ d := by dsimp [d]; linarith
  have hsmall : ‖f‖ ≤ d * η :=
    hlinear.trans (mul_le_mul_of_nonneg_right hwide hη)
  have heps : ‖f‖ ≤ ε := calc
    ‖f‖ ≤ d * η := hsmall
    _ ≤ d * η₀ := mul_le_mul_of_nonneg_left hηle hd.le
    _ = ε := hthreshold
  refine ⟨hsmall, heps, ?_⟩
  intro z hz
  calc
    z ≤ 2 * c * ‖f‖ := hz
    _ ≤ 2 * c * (d * η) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = 2 * c * d * η := (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.ThePhysicalNineEntryMatrixEnergyControlsAllThreeRealTwoFormNormsAndTheCommonSmallThreshold
