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

namespace KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

universe u

private def complexCoordinate (x y : ℝ) : ℂ :=
  (x : ℂ) + (y : ℂ) * Complex.I

private def orderedMatrix (q : Quaternion ℝ) : Matrix2 :=
  let a := complexCoordinate q.re q.imI
  let b := complexCoordinate q.imJ q.imK
  !![a, b; -star b, star a]

private def readQuaternion (A : Matrix2) : Quaternion ℝ :=
  ⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩

private theorem ordered_matrix_algebra :
    orderedMatrix 1 = 1 ∧
      (∀ q r, orderedMatrix (q * r) = orderedMatrix q * orderedMatrix r) ∧
      (∀ q, orderedMatrix (star q) = star (orderedMatrix q)) ∧
      (∀ q, (orderedMatrix q).det = ((Quaternion.normSq q : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [orderedMatrix, complexCoordinate]
  · intro q r
    ext i j : 1
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [orderedMatrix, complexCoordinate, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.mul_re, Complex.mul_im] <;> ring
  · intro q
    ext i j : 1
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [orderedMatrix, complexCoordinate, Complex.mul_re, Complex.mul_im]
  · intro q
    rw [Matrix.det_fin_two]
    apply Complex.ext <;>
      simp [orderedMatrix, complexCoordinate, Complex.mul_re,
        Complex.mul_im, Quaternion.normSq_def] <;> ring

private theorem ordered_matrix_recovery :
    (∀ q, readQuaternion (orderedMatrix q) = q) ∧
    (∀ A : Matrix2, A 1 0 = -star (A 0 1) → A 1 1 = star (A 0 0) →
      orderedMatrix (readQuaternion A) = A) := by
  constructor
  · intro q
    apply Quaternion.ext <;>
      simp [orderedMatrix, readQuaternion, complexCoordinate, Complex.mul_re, Complex.mul_im]
  · intro A h₁₀ h₁₁
    have h₀₀ : complexCoordinate (A 0 0).re (A 0 0).im = A 0 0 := by
      apply Complex.ext <;> simp [complexCoordinate]
    have h₀₁ : complexCoordinate (A 0 1).re (A 0 1).im = A 0 1 := by
      apply Complex.ext <;> simp [complexCoordinate]
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact h₀₀
    · exact h₀₁
    · change -star (complexCoordinate (A 0 1).re (A 0 1).im) = A 1 0
      rw [h₀₁, h₁₀]
    · change star (complexCoordinate (A 0 0).re (A 0 0).im) = A 1 1
      rw [h₀₀, h₁₁]

private theorem special_unitary_ordered_entries (g : SU2) :
    (g : Matrix2) 1 0 = -star ((g : Matrix2) 0 1) ∧
    (g : Matrix2) 1 1 = star ((g : Matrix2) 0 0) := by
  let A : Matrix2 := g
  have hdet : A.det = 1 := g.prop.2
  have hadj : A.adjugate = star A := calc
    A.adjugate = A.adjugate * (A * star A) := by
      rw [g.prop.1.2, Matrix.mul_one]
    _ = (A.adjugate * A) * star A := (Matrix.mul_assoc _ _ _).symm
    _ = star A := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
  have h₁₀ : -(A 1 0) = star (A 0 1) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using
      congrArg (fun B : Matrix2 => B 1 0) hadj
  have h₁₁ : A 1 1 = star (A 0 0) := by
    simpa [Matrix.adjugate_fin_two, Matrix.star_eq_conjTranspose] using
      congrArg (fun B : Matrix2 => B 0 0) hadj
  exact ⟨neg_eq_iff_eq_neg.mp h₁₀, h₁₁⟩

private theorem ordered_matrix_special_unitary (q : Quaternion ℝ) :
    orderedMatrix q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1 := by
  have hdet := ordered_matrix_algebra.2.2.2 q
  constructor
  · intro h
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp h).2
    rw [hdet] at hd
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hd
  · intro h
    have hd : (orderedMatrix q).det = 1 := by simpa [h] using hdet
    have hadj : star (orderedMatrix q) = (orderedMatrix q).adjugate := by
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        simp [orderedMatrix, Matrix.adjugate_fin_two]
    refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, hd⟩
    rw [hadj, Matrix.mul_adjugate, hd, one_smul]

private theorem ordered_matrix_lie_carrier :
    (∀ q : Quaternion ℝ, orderedMatrix q ∈ su2 ↔ q.re = 0) ∧
    (∀ A : Matrix2, A ∈ su2 → orderedMatrix (readQuaternion A) = A) := by
  constructor
  · intro q
    change (orderedMatrix q)ᴴ = -(orderedMatrix q) ∧
      Matrix.trace (orderedMatrix q) = 0 ↔ q.re = 0
    constructor
    · rintro ⟨_, htrace⟩
      have h := congrArg Complex.re htrace
      simp [Matrix.trace, Fin.sum_univ_two, orderedMatrix, complexCoordinate,
        Complex.mul_re] at h
      linarith
    · intro hq
      constructor
      · ext i j : 1
        fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
          simp [orderedMatrix, complexCoordinate, Matrix.conjTranspose_apply,
            Complex.mul_re, Complex.mul_im, hq]
      · apply Complex.ext <;>
          simp [Matrix.trace, Fin.sum_univ_two, orderedMatrix, complexCoordinate, hq]
  · intro A hA
    change Aᴴ = -A ∧ Matrix.trace A = 0 at hA
    obtain ⟨hstar, htrace⟩ := hA
    have h₁₀ : -(A 1 0) = star (A 0 1) := by
      simpa [Matrix.conjTranspose_apply] using
        (congrArg (fun B : Matrix2 => B 1 0) hstar).symm
    have h₀₀ : star (A 0 0) = -(A 0 0) := by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun B : Matrix2 => B 0 0) hstar
    have hdiag : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htrace
    have h₁₁ : A 1 1 = star (A 0 0) := by
      rw [h₀₀]
      calc
        A 1 1 = (A 0 0 + A 1 1) - A 0 0 := by abel
        _ = -(A 0 0) := by rw [hdiag, zero_sub]
    exact ordered_matrix_recovery.2 A (neg_eq_iff_eq_neg.mp h₁₀) h₁₁

theorem the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers :
  ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
      (∀ A : Matrix2, ψ A = (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      ρ 1 = 1 ∧ (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧ (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, (ρ q).det = ((Quaternion.normSq q : ℝ) : ℂ)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ Quaternion.normSq q = 1) ∧
      (∀ q, ρ q ∈ su2 ↔ q.re = 0) ∧
      (∀ A : Matrix2, A ∈ su2 → ρ (ψ A) = A ∧ (ψ A).re = 0) ∧
      (∀ g : SU2, ρ (ψ g.val) = g.val ∧ Quaternion.normSq (ψ g.val) = 1 ∧
        ψ (g⁻¹ : SU2).val = star (ψ g.val)) := by
  intro ρ ψ hentries hread
  have hρ (q : Quaternion ℝ) : ρ q = orderedMatrix q := by
    obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := hentries q
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact h₀₀
    · exact h₀₁
    · change ρ q 1 0 = -star (complexCoordinate q.imJ q.imK)
      rw [h₁₀, h₀₁, complexCoordinate]
    · change ρ q 1 1 = star (complexCoordinate q.re q.imI)
      rw [h₁₁, h₀₀, complexCoordinate]
  have hψ (A : Matrix2) : ψ A = readQuaternion A := hread A
  simp only [hρ, hψ]
  obtain ⟨hone, hmul, hstar, hdet⟩ := ordered_matrix_algebra
  obtain ⟨hlef, hrecover⟩ := ordered_matrix_recovery
  obtain ⟨hlie, hlieRecover⟩ := ordered_matrix_lie_carrier
  refine ⟨hone, hlef, hmul, hstar, hdet, ordered_matrix_special_unitary, hlie, ?_, ?_⟩
  · intro A hA
    have hrec := hlieRecover A hA
    refine ⟨hrec, (hlie (readQuaternion A)).mp ?_⟩
    rwa [hrec]
  · intro g
    obtain ⟨h₁₀, h₁₁⟩ := special_unitary_ordered_entries g
    have hrec : orderedMatrix (readQuaternion g.val) = g.val := hrecover g.val h₁₀ h₁₁
    have hnorm : Quaternion.normSq (readQuaternion g.val) = 1 := by
      apply (ordered_matrix_special_unitary (readQuaternion g.val)).mp
      rw [hrec]
      exact g.prop
    refine ⟨hrec, hnorm, ?_⟩
    have hinv : (g⁻¹ : SU2).val = star (g : Matrix2) := rfl
    calc
      readQuaternion (g⁻¹ : SU2).val = readQuaternion (star (orderedMatrix (readQuaternion g.val))) := by
        rw [hinv, hrec]
      _ = readQuaternion (orderedMatrix (star (readQuaternion g.val))) := by rw [hstar]
      _ = star (readQuaternion g.val) := hlef _

end KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra
