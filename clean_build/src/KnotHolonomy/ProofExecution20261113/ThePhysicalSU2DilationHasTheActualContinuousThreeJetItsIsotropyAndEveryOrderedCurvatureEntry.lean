import KnotHolonomy.ProofExecution20261113.ReadingRealComponentsOfThePhysicalConnectionGivesTheOrderedQuaternionCurvatureOfItsFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
import KnotHolonomy.ProofExecution20261113.TheTrueMatrixCurvatureAndGaugeTransformationHaveTheSameOrderedQuaternionCoordinates
import KnotHolonomy.ProofExecution20261113.FixedLinearComponentsOfTheActualMatrixDilationPathGiveAContinuousFreeFirstJetCurve
import KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet
import KnotHolonomy.ProofExecution20261113.TheOriginalSpatialDilationCommutesWithActualSmoothGaugePullbackAndIsotropy
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.ThePhysicalSmallEnergyDilationPreservesItsFullIsotropyAndLiftsContinuouslyToThreeSobolevJets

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
open KnotHolonomy.ProofExecution20261113.ReadingRealComponentsOfThePhysicalConnectionGivesTheOrderedQuaternionCurvatureOfItsFirstJet
open KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
open KnotHolonomy.ProofExecution20261113.TheTrueMatrixCurvatureAndGaugeTransformationHaveTheSameOrderedQuaternionCoordinates
open KnotHolonomy.ProofExecution20261113.FixedLinearComponentsOfTheActualMatrixDilationPathGiveAContinuousFreeFirstJetCurve
open KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet
open KnotHolonomy.ProofExecution20261113.TheOriginalSpatialDilationCommutesWithActualSmoothGaugePullbackAndIsotropy
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.ThePhysicalSmallEnergyDilationPreservesItsFullIsotropyAndLiftsContinuouslyToThreeSobolevJets

namespace KnotHolonomy.ProofExecution20261113.ThePhysicalSU2DilationHasTheActualContinuousThreeJetItsIsotropyAndEveryOrderedCurvatureEntry

universe u


private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev UnitBall := Metric.ball (0 : Space) 1
private abbrev BallMeasure := (volume : Measure Space).restrict UnitBall
private abbrev Q := Quaternion ℝ

/-- The same orthogonal transformation preserves the volume restricted to the unit ball. -/
private theorem preserves_unit_ball (O : Space ≃ₗᵢ[ℝ] Space) :
    MeasurePreserving O BallMeasure BallMeasure := by
  have hVolume : MeasurePreserving O volume volume := O.measurePreserving
  have hBall : (O : Space → Space) ⁻¹' UnitBall = UnitBall := by
    ext p
    simp [UnitBall, Metric.mem_ball, dist_zero_right]
  refine ⟨hVolume.measurable, ?_⟩
  ext s hs
  change Measure.map O (volume.restrict UnitBall) s = volume.restrict UnitBall s
  rw [Measure.map_apply hVolume.measurable hs, Measure.restrict_apply (hVolume.measurable hs),
    Measure.restrict_apply hs]
  calc
    volume ((O : Space → Space) ⁻¹' s ∩ UnitBall) =
        volume ((O : Space → Space) ⁻¹' (s ∩ UnitBall)) := by
      rw [preimage_inter, hBall]
    _ = volume (s ∩ UnitBall) := by
      rw [← Measure.map_apply hVolume.measurable (hs.inter Metric.isOpen_ball.measurableSet),
        hVolume.map_eq]

/-- Cancel the actual group conjugation after encoding both Lie algebra values. -/
private theorem cancel_actual_conjugation
    (ρ : Q →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Q)
    (hleft : ∀ q, ψ (ρ q) = q)
    (hmul : ∀ q r, ρ (q * r) = ρ q * ρ r)
    (hLie : ∀ M : Matrix2, M ∈ su2 → ρ (ψ M) = M ∧ (ψ M).re = 0)
    (hGroup : ∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
      ψ (g⁻¹ : SU2).val = star (ψ g.val))
    (g : SU2) {M N : Matrix2} (hM : M ∈ su2) (hN : N ∈ su2)
    (hN_eq : N = g.val * M * (g⁻¹ : SU2).val) :
    ψ M = star (ψ g.val) * ψ N * ψ g.val := by
  apply (show LeftInverse ψ ρ from hleft).injective
  have hInv : ρ (star (ψ g.val)) = (g⁻¹ : SU2).val := by
    rw [← (hGroup g).2.2]
    exact (hGroup g⁻¹).1
  rw [hmul, hmul, hInv, (hLie M hM).1, (hLie N hN).1, (hGroup g).1, hN_eq]
  have hProduct : (g⁻¹ : SU2).val * g.val = 1 :=
    congrArg (fun a : SU2 => a.val) (inv_mul_cancel g)
  calc
    M = ((g⁻¹ : SU2).val * g.val) * M * ((g⁻¹ : SU2).val * g.val) := by
      rw [hProduct, one_mul, mul_one]
    _ = (g⁻¹ : SU2).val * (g.val * M * (g⁻¹ : SU2).val) * g.val := by
      simp only [mul_assoc]

theorem the_same_su2_coordinate_pair_lifts_physical_dilation_isotropy_and_scaled_curvature_to_the_free_jets :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let W := E →L[ℝ] Matrix2
    let D := fun (A : E → W) (t : ℝ) (p : E) => t • A (t • p)
    let F := fun (A : E → W) (p : E) (i j : Fin 3) => matrixFormCurvature A p (e i) (e j)
    let energy := fun (A : E → W) (r : ℝ) =>
      ∫ p in Metric.ball (0 : E) r, ‖F A p‖ ^ 2
      let dir := fun (z : H) (p v : E) => ∑ i : Fin 3, v i * z p 0 i
      let Q₀ := Quaternion ℝ
      let q₃ := fun (r : ℝ) (x : Fin 3 → ℝ) => (⟨r, x 0, x 1, x 2⟩ : Q₀)
      let V₃ := Fin 3 → H
      let field := fun (a : V₃) (p v : E) => q₃ 0 (fun i => dir (a i) p v)
      let A := fun (a : V₃) (p : E) (j : Fin 3) => q₃ 0 (fun i => a i p 0 j)
      let curv := fun (a : V₃) (p : E) (i j : Fin 3) =>
        q₃ 0 (fun k => a k p i.succ j) - q₃ 0 (fun k => a k p j.succ i) +
          (A a p i * A a p j - A a p j * A a p i)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A = (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧ (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val)) ∧
    ∀ (Γ : Type u) (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2) (A : E → W),
    ContDiff ℝ 1 A → (∀ p v, A p v ∈ su2) →
    (∀ γ p v, A (O γ p) (O γ v) = (τ γ : Matrix2) * A p v * ((τ γ)⁻¹ : SU2).val) →
      ∃ x : ℝ → V₃, Continuous x ∧ x 0 = 0 ∧
        (∀ t k, x t k ∈ Z) ∧
        (∀ t, ∀ᵐ p ∂μ, (∀ v, field (x t) p v = ψ (D A t p v)) ∧
          ∀ i j, curv (x t) p i j = ψ (F (D A t) p i j)) ∧
        (∀ t γ, ∀ᵐ p ∂μ, ∀ v, field (x t) p v =
          star (ψ (τ γ).val) * field (x t) (O γ p) (O γ v) * ψ (τ γ).val) ∧
        D A 1 = A ∧
        ∀ t ∈ Icc (0 : ℝ) 1, energy (D A t) 1 = t * energy A t ∧
          energy (D A t) 1 ≤ t * energy A 1 := by
  dsimp only
  obtain ⟨ρ, ψ, hEntries, hRead, hOne, hLeft, hMul, hStar, hDet, hUnitary,
    hLieImage, hLie, hGroup, hCurvature⟩ :=
    the_actual_linear_readings_preserve_the_original_curvature_commutator_and_gauge_derivative_sign
  refine ⟨ρ, ψ, hEntries, hRead, hOne, hLeft, hMul, hStar, hDet, hUnitary,
    hLieImage, hLie, hGroup, ?_⟩
  intro Γ O τ A hA hSu hIsotropy
  obtain ⟨Φ, _, hReadComponents⟩ :=
    the_three_real_linear_matrix_components_read_the_same_physical_field_derivative_and_curvature ψ
  obtain ⟨hPhysical, hEndpoints, hSmooth, hEnergy, hJetPath⟩ :=
    the_isotropy_preserving_physical_dilations_supply_the_full_time_continuous_sobolev_triplet
      Γ O τ A hA hSu hIsotropy
  obtain ⟨x, hContinuous, hZero, hJet, _⟩ := hJetPath Φ
  let D (t : ℝ) (p : Space) := t • A (t • p)
  have hReal (t : ℝ) (p v : Space) : (ψ (D t p v)).re = 0 :=
    (hLie _ ((hPhysical t).1 p v)).2
  have hField (t : ℝ) :=
    (hReadComponents (D t) (hSmooth t) (hReal t)
      (hCurvature (D t) (hSmooth t) (hPhysical t).1).1
      (x t) (fun k => (hJet t k).2)).2
  refine ⟨x, hContinuous, hZero, ?_, hField, ?_, hEndpoints.2, hEnergy⟩
  · intro t k
    exact ⟨Φ k ∘ D t, (hJet t k).1, (hJet t k).2⟩
  · intro t γ
    have hPull := (preserves_unit_ball (O γ)).quasiMeasurePreserving.ae (hField t)
    filter_upwards [hField t, hPull] with p hp hOp
    intro v
    rw [hp.1 v, hOp.1 (O γ v)]
    exact cancel_actual_conjugation ρ ψ hLeft hMul hLie hGroup (τ γ)
      ((hPhysical t).1 p v) ((hPhysical t).1 (O γ p) (O γ v))
      ((hPhysical t).2 γ p v)

end KnotHolonomy.ProofExecution20261113.ThePhysicalSU2DilationHasTheActualContinuousThreeJetItsIsotropyAndEveryOrderedCurvatureEntry

