import KnotHolonomy.ContractRevision20261020.NativeFlatBoundaryCurvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Cartan calculus for the actual two by two complex matrices in the
fixed end frame. Matrix multiplication retains the original elementwise
norm; these lemmas use the already proved native matrix product rule. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeMatrixCartanCalculus
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def matrixDirection (B : P → P →L[ℝ] Matrix2) (f : P → Matrix2) (v z : P) : Matrix2 :=
  fderiv ℝ f z v + B z v * f z

theorem matrixDirection_fderiv_apply (B : P → P →L[ℝ] Matrix2)
    (f : P → Matrix2) (z v w : P) (hf : ContDiffAt ℝ ∞ f z)
    (hB : DifferentiableAt ℝ B z) :
    fderiv ℝ (matrixDirection B f w) z v =
      fderiv ℝ (fderiv ℝ f) z v w +
        (fderiv ℝ B z v) w * f z + B z w * fderiv ℝ f z v := by
  have hf₁ := hf.differentiableAt (by simp)
  have hf₂ := ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hdf : HasFDerivAt (fun y => fderiv ℝ f y w)
      ((ContinuousLinearMap.apply ℝ Matrix2 w).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ Matrix2 w).hasFDerivAt.comp z hf₂
  have hBw : HasFDerivAt (fun y => B y w)
      ((ContinuousLinearMap.apply ℝ Matrix2 w).comp (fderiv ℝ B z)) z :=
    (ContinuousLinearMap.apply ℝ Matrix2 w).hasFDerivAt.comp z hB.hasFDerivAt
  change fderiv ℝ (fun y => fderiv ℝ f y w + B y w * f y) z v = _
  rw [fderiv_fun_add hdf.differentiableAt (matrix_differentiableAt_mul hBw.differentiableAt hf₁)]
  simp only [ContinuousLinearMap.add_apply]
  rw [hdf.fderiv, matrix_fderiv_mul_apply hBw.differentiableAt hf₁, hBw.fderiv]
  change fderiv ℝ (fderiv ℝ f) z v w +
      ((fderiv ℝ B z v) w * f z + B z w * fderiv ℝ f z v) = _
  abel

/-- The literal curvature from the original boundary layer is the
commutator of the actual framed first derivatives. -/
theorem matrixDirection_Cartan (B : P → P →L[ℝ] Matrix2)
    (f : P → Matrix2) (z v w : P) (hf : ContDiffAt ℝ ∞ f z)
    (hB : DifferentiableAt ℝ B z) :
    matrixDirection B (matrixDirection B f w) v z -
      matrixDirection B (matrixDirection B f v) w z =
        matrixFormCurvature B z v w * f z := by
  change fderiv ℝ (matrixDirection B f w) z v + B z v * matrixDirection B f w z -
    (fderiv ℝ (matrixDirection B f v) z w + B z w * matrixDirection B f v z) = _
  rw [matrixDirection_fderiv_apply B f z v w hf hB,
    matrixDirection_fderiv_apply B f z w v hf hB,
    (hf.isSymmSndFDerivAt (by simp)).eq v w]
  simp only [matrixDirection, matrixFormCurvature]
  noncomm_ring

theorem matrixDirection_congr (B : P → P →L[ℝ] Matrix2)
    (f g : P → Matrix2) (v z : P) (hfg : f =ᶠ[𝓝 z] g) :
    matrixDirection B f v z = matrixDirection B g v z := by
  unfold matrixDirection
  rw [hfg.fderiv_eq, hfg.eq_of_nhds]

theorem matrixDirection_smul (B : P → P →L[ℝ] Matrix2)
    (c : P → ℝ) (g : P → Matrix2) (v z : P)
    (hc : DifferentiableAt ℝ c z) (hg : DifferentiableAt ℝ g z) :
    matrixDirection B (fun x => c x • g x) v z =
      fderiv ℝ c z v • g z + c z • matrixDirection B g v z := by
  have h := hc.hasFDerivAt.smul hg.hasFDerivAt
  change fderiv ℝ (c • g) z v + B z v * (c z • g z) = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, Algebra.mul_smul_comm, matrixDirection, smul_add]
  abel

theorem matrixDirection_sum {r : ℕ} (B : P → P →L[ℝ] Matrix2)
    (g : Fin r → P → Matrix2) (v z : P)
    (hg : ∀ j, DifferentiableAt ℝ (g j) z) :
    matrixDirection B (fun x => ∑ j : Fin r, g j x) v z =
      ∑ j : Fin r, matrixDirection B (g j) v z := by
  unfold matrixDirection
  rw [fderiv_fun_sum (fun j _ => hg j)]
  simp only [ContinuousLinearMap.sum_apply, Finset.mul_sum, Finset.sum_add_distrib]

def gradientCoefficient {r : ℕ} (y : P → Model r)
    (w : P) (j : Fin r) (z : P) : ℝ := fderiv ℝ y z w j

theorem gradientCoefficient_hasFDerivAt {r : ℕ} (y : P → Model r)
    (w : P) (j : Fin r) (z : P) (hy : ContDiffAt ℝ ∞ y z) :
    HasFDerivAt (gradientCoefficient y w j)
      (((EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (Model r) w)).comp
        (fderiv ℝ (fderiv ℝ y) z)) z := by
  exact ((EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (Model r) w)).hasFDerivAt.comp z
    ((hy.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt

theorem gradientCoefficient_fderiv {r : ℕ} (y : P → Model r)
    (w : P) (j : Fin r) (z v : P) (hy : ContDiffAt ℝ ∞ y z) :
    fderiv ℝ (gradientCoefficient y w j) z v = fderiv ℝ (fderiv ℝ y) z v w j := by
  rw [(gradientCoefficient_hasFDerivAt y w j z hy).fderiv]
  rfl

/-- One common coordinate map gives both derivative directions, so its
Hessian cancels before the original native Cartan identity is substituted. -/
theorem matrixCurvature_of_gradient_relation {r : ℕ}
    (B : P → P →L[ℝ] Matrix2) (f : P → Matrix2)
    (g : Fin r → P → Matrix2) (y : P → Model r) (z v w : P)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ∀ j, ContDiffAt ℝ ∞ (g j) z)
    (hy : ContDiffAt ℝ ∞ y z) (hB : DifferentiableAt ℝ B z)
    (hpull : ∀ ξ : P, matrixDirection B f ξ =ᶠ[𝓝 z]
      (fun x => ∑ j : Fin r, gradientCoefficient y ξ j x • g j x)) :
    matrixFormCurvature B z v w * f z =
      ∑ j : Fin r, (gradientCoefficient y w j z • matrixDirection B (g j) v z -
        gradientCoefficient y v j z • matrixDirection B (g j) w z) := by
  have hcoeff (ξ : P) (j : Fin r) :=
    (gradientCoefficient_hasFDerivAt y ξ j z hy).differentiableAt
  have hgs (j : Fin r) := (hg j).differentiableAt (by simp)
  have hsum (ξ : P) (j : Fin r) :
      DifferentiableAt ℝ (fun x => gradientCoefficient y ξ j x • g j x) z :=
    (hcoeff ξ j).smul (hgs j)
  rw [← matrixDirection_Cartan B f z v w hf hB,
    matrixDirection_congr B _ _ v z (hpull w),
    matrixDirection_congr B _ _ w z (hpull v),
    matrixDirection_sum B _ v z (hsum w),
    matrixDirection_sum B _ w z (hsum v), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [matrixDirection_smul B _ _ v z (hcoeff w j) (hgs j),
    matrixDirection_smul B _ _ w z (hcoeff v j) (hgs j),
    gradientCoefficient_fderiv y w j z v hy,
    gradientCoefficient_fderiv y v j z w hy,
    (hy.isSymmSndFDerivAt (by simp)).eq v w]
  abel

#print axioms matrixDirection_Cartan
#print axioms matrixCurvature_of_gradient_relation

end KnotHolonomy.ContractRevision20261020.NativeMatrixCartanCalculus
