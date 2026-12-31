import KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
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
open KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

namespace KnotHolonomy.ProofExecution20261113.TheTrueMatrixCurvatureAndGaugeTransformationHaveTheSameOrderedQuaternionCoordinates

universe u

private def matrixOfQuaternion (q : Quaternion ℝ) : Matrix2 :=
  !![(⟨q.re, q.imI⟩ : ℂ), (⟨q.imJ, q.imK⟩ : ℂ);
      (⟨-q.imJ, q.imK⟩ : ℂ), (⟨q.re, -q.imI⟩ : ℂ)]

private def quaternionOfMatrix (A : Matrix2) : Quaternion ℝ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

private def encodeCLM : Quaternion ℝ →L[ℝ] Matrix2 :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixOfQuaternion
      map_add' := by
        intro q r
        ext i j : 1
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [matrixOfQuaternion, Matrix.add_apply] <;> ring
      map_smul' := by
        intro x q
        ext i j : 1
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [matrixOfQuaternion, Matrix.smul_apply] }

private def decodeCLM : Matrix2 →L[ℝ] Quaternion ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := quaternionOfMatrix
      map_add' := by
        intro A B
        apply Quaternion.ext <;> simp [quaternionOfMatrix, Matrix.add_apply]
      map_smul' := by
        intro x A
        apply Quaternion.ext <;> simp [quaternionOfMatrix, Matrix.smul_apply] }

private theorem actual_encoding_entries (q : Quaternion ℝ) :
    encodeCLM q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
    encodeCLM q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
    encodeCLM q 1 0 = -star (encodeCLM q 0 1) ∧
    encodeCLM q 1 1 = star (encodeCLM q 0 0) := by
  change (⟨q.re, q.imI⟩ : ℂ) = _ ∧ (⟨q.imJ, q.imK⟩ : ℂ) = _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · apply Complex.ext <;> simp [encodeCLM, matrixOfQuaternion]
  · apply Complex.ext <;> simp [encodeCLM, matrixOfQuaternion]

private theorem fderiv_form_decode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ) (A : E → E →L[ℝ] Matrix2)
    {p : E} (hA : DifferentiableAt ℝ A p) (v w : E) :
    (fderiv ℝ (fun q => ψ.comp (A q)) p v) w = ψ ((fderiv ℝ A p v) w) := by
  let D := ContinuousLinearMap.compL ℝ E Matrix2 (Quaternion ℝ) ψ
  have h := (D.hasFDerivAt.comp p hA.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] E →L[ℝ] Quaternion ℝ => L v w) h

private theorem fderiv_gauge_encode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (g : E → SU2) (hrec : ∀ q, ρ (ψ (g q).val) = (g q).val)
    {p : E} (hg : DifferentiableAt ℝ (fun q => (g q).val) p) (v : E) :
    fderiv ℝ (fun q => (g q).val) p v =
      ρ (fderiv ℝ (fun q => ψ (g q).val) p v) := by
  have hu := (ψ.hasFDerivAt.comp p hg.hasFDerivAt).differentiableAt
  have h := (ρ.hasFDerivAt.comp p hu.hasFDerivAt).fderiv
  have hfun : (fun q => ρ (ψ (g q).val)) = fun q => (g q).val := funext hrec
  change fderiv ℝ (fun q => ρ (ψ (g q).val)) p = _ at h
  rw [hfun] at h
  exact congrArg (fun L : E →L[ℝ] Matrix2 => L v) h

theorem the_actual_linear_readings_preserve_the_original_curvature_commutator_and_gauge_derivative_sign :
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
      let E := EuclideanSpace ℝ (Fin 3)
      ∀ A : E → E →L[ℝ] Matrix2, ContDiff ℝ 1 A → (∀ p v, A p v ∈ su2) →
        let a := fun p => ψ.comp (A p)
        (∀ p v w, ψ (matrixFormCurvature A p v w) =
          (fderiv ℝ a p v) w - (fderiv ℝ a p w) v + (a p v * a p w - a p w * a p v)) ∧
        ∀ g : E → SU2, ContDiff ℝ 1 (fun p => (g p).val) →
          let u := fun p => ψ (g p).val
          ∀ p v, ψ (gaugeTransformForm A g p v) =
            u p * a p v * star (u p) - fderiv ℝ u p v * star (u p) := by
  let ρ := encodeCLM
  let ψ := decodeCLM
  have hentries := actual_encoding_entries
  have hread (A : Matrix2) :
      ψ A = (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ) := rfl
  obtain ⟨hone, hleft, hmul, hstar, hdet, hSU, hlie, hArec, hgrec⟩ :=
    KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra.the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ ψ hentries hread
  refine ⟨ρ, ψ, hentries, hread, hone, hleft, hmul, hstar, hdet, hSU, hlie, hArec, hgrec, ?_⟩
  dsimp only
  intro A hA hA_range
  have ha (p v : EuclideanSpace ℝ (Fin 3)) : ρ (ψ (A p v)) = A p v :=
    (hArec _ (hA_range p v)).1
  constructor
  · intro p v w
    have hdiff : DifferentiableAt ℝ A p := hA.differentiable (by norm_num) p
    have hcomm (s t : EuclideanSpace ℝ (Fin 3)) :
        ψ (A p s * A p t) = ψ (A p s) * ψ (A p t) := calc
      _ = ψ (ρ (ψ (A p s) * ψ (A p t))) := by rw [hmul, ha p s, ha p t]
      _ = _ := hleft _
    rw [matrixFormCurvature, map_add, map_sub, map_sub, hcomm v w, hcomm w v]
    rw [fderiv_form_decode ψ A hdiff v w, fderiv_form_decode ψ A hdiff w v]
    simp only [ContinuousLinearMap.comp_apply]
  · intro g hg p v
    let u := fun q => ψ (g q).val
    have hg_at : DifferentiableAt ℝ (fun q => (g q).val) p := hg.differentiable (by norm_num) p
    have hg_value (q : EuclideanSpace ℝ (Fin 3)) : ρ (u q) = (g q).val := (hgrec (g q)).1
    have hgi : ρ (star (u p)) = ((g p)⁻¹ : SU2).val := by
      change ρ (star (ψ (g p).val)) = _
      rw [← (hgrec (g p)).2.2]
      exact (hgrec (g p)⁻¹).1
    have hg_deriv :
        fderiv ℝ (fun q => (g q).val) p v = ρ (fderiv ℝ u p v) :=
      fderiv_gauge_encode ρ ψ g hg_value hg_at v
    have hconj :
        ψ ((g p).val * A p v * ((g p)⁻¹ : SU2).val) =
          u p * ψ (A p v) * star (u p) := calc
      _ = ψ (ρ (u p * ψ (A p v) * star (u p))) := by
        rw [hmul, hmul, hg_value p, ha p v, hgi]
      _ = _ := hleft _
    have hright :
        ψ (fderiv ℝ (fun q => (g q).val) p v * ((g p)⁻¹ : SU2).val) =
          fderiv ℝ u p v * star (u p) := calc
      _ = ψ (ρ (fderiv ℝ u p v * star (u p))) := by rw [hmul, hg_deriv, hgi]
      _ = _ := hleft _
    change ψ (gaugeTransformForm A g p v) =
      u p * ψ (A p v) * star (u p) - fderiv ℝ u p v * star (u p)
    rw [gaugeTransformForm_apply, map_sub, hconj, hright]

end KnotHolonomy.ProofExecution20261113.TheTrueMatrixCurvatureAndGaugeTransformationHaveTheSameOrderedQuaternionCoordinates
