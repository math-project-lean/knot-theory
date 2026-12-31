import KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet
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
open KnotHolonomy.ProofExecution20261113.TrueThreeDimensionalAffineDilationHasItsSubcriticalCurvatureEnergyAndStrongFirstJet

namespace KnotHolonomy.ProofExecution20261113.TheOriginalSpatialDilationCommutesWithActualSmoothGaugePullbackAndIsotropy

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Form := Space →L[ℝ] Matrix2
private abbrev dilation (A : Space → Form) (t : ℝ) (p : Space) := t • A (t • p)

/-- Leading with the actual spatial linear isometry keeps the same action on
the coefficient and on the tangent direction. -/
private theorem dilation_isotropy {Γ : Type u} (O : Γ → Space ≃ₗᵢ[ℝ] Space)
    (τ : Γ → SU2) (A : Space → Form) (hA : ∀ p v, A p v ∈ su2)
    (hRotate : ∀ γ p v, A (O γ p) (O γ v) =
      (τ γ : Matrix2) * A p v * ((τ γ)⁻¹ : SU2).val) (t : ℝ) :
    (∀ p v, dilation A t p v ∈ su2) ∧
      ∀ γ p v, dilation A t (O γ p) (O γ v) =
        (τ γ : Matrix2) * dilation A t p v * ((τ γ)⁻¹ : SU2).val := by
  refine ⟨?_, ?_⟩
  · intro p v
    simp only [dilation, smul_apply]
    let : LieRing Matrix2 := LieRing.ofAssociativeRing
    exact su2.smul_mem t (hA _ _)
  · intro γ p v
    simp only [dilation, smul_apply, ← (O γ).map_smul t p, hRotate,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- The logarithmic derivative of the pulled-back gauge acquires precisely the
factor from the linear spatial map, including at zero scale. -/
private theorem dilation_gauge (A : Space → Form) (g : Space → SU2)
    (hg : ContDiff ℝ 1 (fun p => (g p : Matrix2))) (t : ℝ) :
    gaugeTransformForm (dilation A t) (fun p => g (t • p)) =
      dilation (gaugeTransformForm A g) t := by
  have hChain (p : Space) :
      fderiv ℝ (fun q : Space => (g (t • q) : Matrix2)) p =
        t • fderiv ℝ (fun q : Space => (g q : Matrix2)) (t • p) := by
    have hScale : HasFDerivAt (fun q : Space => t • q) (t • ContinuousLinearMap.id ℝ Space) p :=
      (hasFDerivAt_id p).const_smul t
    have hOutside := hg.differentiable (by simp) (t • p)
    have hComp : HasFDerivAt (fun q : Space => (g (t • q) : Matrix2))
        ((fderiv ℝ (fun q : Space => (g q : Matrix2)) (t • p)).comp
          (t • ContinuousLinearMap.id ℝ Space)) p :=
      hOutside.hasFDerivAt.comp p hScale
    rw [hComp.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  funext p
  apply ContinuousLinearMap.ext
  intro v
  simp only [dilation, gaugeTransformForm_apply, smul_apply, hChain,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

theorem the_three_dimensional_small_energy_path_keeps_the_same_isotropy_and_actual_pullback_gauge :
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
    ∀ (Γ : Type u) (O : Γ → E ≃ₗᵢ[ℝ] E) (τ : Γ → SU2) (A : E → W),
    ContDiff ℝ 1 A → (∀ p v, A p v ∈ su2) →
    (∀ γ p v, A (O γ p) (O γ v) = (τ γ : Matrix2) * A p v * ((τ γ)⁻¹ : SU2).val) →
    (∀ t : ℝ, (∀ p v, D A t p v ∈ su2) ∧
      ∀ γ p v, D A t (O γ p) (O γ v) =
        (τ γ : Matrix2) * D A t p v * ((τ γ)⁻¹ : SU2).val) ∧
    (∀ (g : E → SU2), ContDiff ℝ 1 (fun p => (g p : Matrix2)) →
      ∀ t : ℝ, gaugeTransformForm (D A t) (fun p => g (t • p)) =
        D (gaugeTransformForm A g) t) ∧
    (D A 0 = 0 ∧ D A 1 = A) ∧
    (∀ t : ℝ, ContDiff ℝ 1 (D A t) ∧
      (∀ p : E, fderiv ℝ (D A t) p = t^2 • fderiv ℝ A (t • p)) ∧
      (∀ p u v : E, matrixFormCurvature (D A t) p u v =
        t^2 • matrixFormCurvature A (t • p) u v)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, energy (D A t) 1 = t * energy A t ∧
      energy (D A t) 1 ≤ t * energy A 1) ∧
    (∀ t : ℝ, Tendsto (fun s => gap (D A s) (D A t)) (𝓝 t) (𝓝 0)) := by
  dsimp only
  intro Γ O τ A hA hMem hRotate
  refine ⟨dilation_isotropy O τ A hMem hRotate, dilation_gauge A, ?_⟩
  exact the_three_dimensional_curvature_dilation_has_the_true_radius_factor_and_strong_first_jet_continuity A hA

end KnotHolonomy.ProofExecution20261113.TheOriginalSpatialDilationCommutesWithActualSmoothGaugePullbackAndIsotropy
