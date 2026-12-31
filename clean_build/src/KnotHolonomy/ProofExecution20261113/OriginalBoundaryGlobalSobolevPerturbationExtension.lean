import KnotHolonomy.Dots.Development.HolonomyPerturbation.GlobalTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEInvariants
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
import KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel
import KnotHolonomy.FullContracts20261013.FloerGeometricContracts
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor
import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
open Set Filter Function Manifold
open scoped Matrix Matrix.Norms.Elementwise Topology
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeHolonomyUnitaryDifference

private theorem actual_entry_le (A : Matrix2) (i j : Fin 2) :
    ‖A i j‖ ≤ ‖A‖ :=
  (Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl i j

private theorem actual_mul_norm_le_two (A B : Matrix2) : ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (show 0 ≤ (2 : ℝ) * ‖A‖ * ‖B‖ from by positivity)).2
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  calc
    ‖A i 0 * B 0 j + A i 1 * B 1 j‖
        ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := by
      simp only [norm_mul]
      exact add_le_add
        (mul_le_mul (actual_entry_le A i 0) (actual_entry_le B 0 j)
          (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (actual_entry_le A i 1) (actual_entry_le B 1 j)
          (norm_nonneg _) (norm_nonneg _))
    _ = 2 * ‖A‖ * ‖B‖ := by ring

private theorem actual_adjoint_norm_le (A : Matrix2) : ‖Aᴴ‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).2
  intro i j
  simpa [Matrix.conjTranspose_apply,Complex.star_def] using actual_entry_le A j i

/-- Same full interval, signs and actual transports. The comparison constant is
independent of either coefficient size or the subdivisions used for existence. -/
theorem actual_native_unitary_holonomy_has_global_coefficient_secants
    (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) :
    ‖((nonflatMatrixHolonomy C hC : SU2) : Matrix2) -
      ((nonflatMatrixHolonomy B hB : SU2) : Matrix2)‖ ≤ 8 * ‖B - C‖ := by
  let U := nonflatMatrixTransport B hB
  let V := nonflatMatrixTransport C hC
  let W : ℝ → Matrix2 := fun t => (U t)ᴴ * V t
  let I₁ := Set.Icc (0 : ℝ) 1
  have hDeriv (t : ℝ) (ht : t ∈ I₁) :
      HasDerivWithinAt W ((U t)ᴴ * (matrixTimeExtend B t - matrixTimeExtend C t) * V t)
        I₁ t := by
    have hU := nonflatMatrixTransport_hasDerivWithinAt B hB ht
    have hV := nonflatMatrixTransport_hasDerivWithinAt C hC ht
    have hS : (matrixTimeExtend B t)ᴴ = -matrixTimeExtend B t :=
      (hB (projIcc (0 : ℝ) 1 zero_le_one t)).1
    have h := matrix_hasDerivWithinAt_mul (matrix_hasDerivWithinAt_conjTranspose hU) hV
    apply h.congr_deriv
    simp only [U,V,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hS,
      mul_neg,neg_neg,sub_eq_add_neg,mul_add,add_mul,neg_mul,mul_assoc]
  have hUone (t : ℝ) (ht : t ∈ I₁) : ‖U t‖ ≤ 1 :=
    actual_su2_norm_le_one ⟨U t,nonflatMatrixTransport_mem_SU2 B hB ht⟩
  have hVone (t : ℝ) (ht : t ∈ I₁) : ‖V t‖ ≤ 1 :=
    actual_su2_norm_le_one ⟨V t,nonflatMatrixTransport_mem_SU2 C hC ht⟩
  have hD (t : ℝ) (ht : t ∈ I₁) :
      ‖(U t)ᴴ * (matrixTimeExtend B t - matrixTimeExtend C t) * V t‖ ≤ 4 * ‖B-C‖ := by
    have ha : ‖(U t)ᴴ‖ ≤ 1 := (actual_adjoint_norm_le (U t)).trans (hUone t ht)
    have hb : ‖matrixTimeExtend B t - matrixTimeExtend C t‖ ≤ ‖B-C‖ := by
      change ‖(B-C) _‖ ≤ ‖B-C‖
      exact (B-C).norm_coe_le_norm (projIcc (0 : ℝ) 1 zero_le_one t)
    have hc : ‖V t‖ ≤ 1 := hVone t ht
    calc
      _ ≤ 2 * ‖(U t)ᴴ * (matrixTimeExtend B t - matrixTimeExtend C t)‖ * ‖V t‖ :=
        actual_mul_norm_le_two _ _
      _ ≤ 2 * (2 * ‖(U t)ᴴ‖ * ‖matrixTimeExtend B t - matrixTimeExtend C t‖) * ‖V t‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (actual_mul_norm_le_two _ _) (by norm_num))
          (norm_nonneg _)
      _ ≤ 2 * (2 * 1 * ‖B-C‖) * 1 := by
        have hMid :
            2 * ‖(U t)ᴴ‖ * ‖matrixTimeExtend B t - matrixTimeExtend C t‖ ≤ 2 * 1 * ‖B-C‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (norm_nonneg _) (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hMid (by norm_num))
          hc (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hI0 : (0 : ℝ) ∈ I₁ := by simp [I₁]
  have hI1 : (1 : ℝ) ∈ I₁ := by simp [I₁]
  have hAtZero : W 0 = 1 := by simp [W,U,V,Matrix.conjTranspose_one]
  have hMean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hD
    (convex_Icc (0 : ℝ) 1) hI0 hI1
  have hDist : ‖W 1 - 1‖ ≤ 4 * ‖B-C‖ := by simpa [hAtZero] using hMean
  have hUnit : U 1 * (U 1)ᴴ = 1 := by
    have hs := nonflatMatrixTransport_mem_SU2 B hB hI1
    exact Matrix.mem_unitaryGroup_iff.mp ((Matrix.mem_specialUnitaryGroup_iff.mp hs).1)
  have hMeet : U 1 * (W 1 - 1) = V 1 - U 1 := by
    simp only [W,mul_sub,← mul_assoc,hUnit,one_mul,mul_one]
  change ‖V 1 - U 1‖ ≤ _
  rw [← hMeet]
  calc
    _ ≤ 2 * ‖U 1‖ * ‖W 1 - 1‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * 1 * (4 * ‖B-C‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hUone 1 hI1) (by norm_num))
        hDist (norm_nonneg _) (by norm_num)
    _ = _ := by ring

example :
    ∀ (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2),
      ‖((nonflatMatrixHolonomy C hC : SU2) : Matrix2) -
        ((nonflatMatrixHolonomy B hB : SU2) : Matrix2)‖ ≤ 8 * ‖B - C‖ :=
  actual_native_unitary_holonomy_has_global_coefficient_secants

#print axioms actual_native_unitary_holonomy_has_global_coefficient_secants
end KnotHolonomy.ProofExecution20261113.OriginalNativeHolonomyUnitaryDifference

open MeasureTheory
open scoped BigOperators ENNReal ContDiff Manifold
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalNativeHolonomyUnitaryDifference
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
open KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization
open private signedDisk mem_signedDisk abs_density_integrable from
  KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel
open UniformSpace
open KnotHolonomy.ProofExecution20261113.B2801ActualUniformEndWorkKernel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFamilyHasItsActualFirstTameDivisor

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension

private theorem actual_original_scalar_class_has_global_unitary_tuple_secants
    (K : Representative) (g : IntrinsicGenerator K) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ X Y : Fin g.arity → SU2,
      |g.class_function.scalar Y - g.class_function.scalar X| ≤
        q * ‖(fun i => (Y i : Matrix2)) - (fun i => (X i : Matrix2))‖ := by
  classical
  obtain ⟨F,hF,_⟩ :=
    (the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
      g.arity g.class_function.scalar).mp ⟨g.class_function.smooth,g.class_function.invariant⟩
  let ball := Metric.closedBall (0 : Fin g.arity → Matrix2) 1
  have hBall : IsCompact ball := isCompact_closedBall _ _
  have hBall₀ : ball.Nonempty := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  have hDf : Continuous (fun X : Fin g.arity → Matrix2 => ‖fderiv ℝ F.scalar X‖) :=
    (F.smooth.continuous_fderiv (by simp)).norm
  obtain ⟨x₀,_,hMax⟩ := hBall.exists_isMaxOn hBall₀ hDf.continuousOn
  let q : ℝ := ‖fderiv ℝ F.scalar x₀‖
  have hq : 0 ≤ q := norm_nonneg _
  have hTuple (Z : Fin g.arity → SU2) : (fun i => (Z i : Matrix2)) ∈ ball := by
    change dist (fun i => (Z i : Matrix2)) 0 ≤ 1
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => actual_su2_norm_le_one (Z i)
  have hClass (X Y : Fin g.arity → SU2) :
      |g.class_function.scalar Y - g.class_function.scalar X| ≤
        q * ‖(fun i => (Y i : Matrix2)) - (fun i => (X i : Matrix2))‖ := by
    rw [← hF Y,← hF X,← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (F.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => hMax hx) (convex_closedBall _ _) (hTuple X) (hTuple Y)
  exact ⟨q,hq,hClass⟩

private theorem actual_original_signed_disk_holonomy_tuple_has_global_secants
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k)
    (hm : BanachModelComparisonGoal K n ell hn.ne' R k)
    (g : IntrinsicGenerator K)
    (hCertifiedH1 : ∀ (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2),
      ‖((nonflatMatrixHolonomy C hC : SU2) : Matrix2) -
        ((nonflatMatrixHolonomy B hB : SU2) : Matrix2)‖ ≤ 8 * ‖B - C‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : Core K n ell hn.ne' R k) (z : ℂ) (hz : ‖z‖ ≤ 1),
      ‖(fun i => (intrinsicHolonomyTuple g (coreConnection R b.val) z hz i : Matrix2)) -
        (fun i => (intrinsicHolonomyTuple g (coreConnection R a.val) z hz i : Matrix2))‖ ≤ (8*C) * dist a b := by
  classical
  obtain ⟨E,C,hC,hE,hRead,_⟩ :=
    the_same_original_holonomy_atoms_have_their_bounded_native_Sobolev_coefficient_trace
      K n ell hn R k hk hm g (1 : Circle)
  refine ⟨C,hC,?_⟩
  intro a b z hz
  let A := coreConnection R a.val
  let B := coreConnection R b.val
  have hCoe (z : KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow.UnitDisk) (i : Fin g.arity) :
      ‖actualOriginalDiskCurve K g A i z - actualOriginalDiskCurve K g B i z‖ ≤
        C * dist a b := by
    have hdist : ‖coreToBanach K n ell hn.ne' R k a - coreToBanach K n ell hn.ne' R k b‖ = dist a b :=
      (dist_eq_norm _ _).symm.trans ((coreToBanach_isometry K n ell hn.ne' R k).dist_eq a b)
    apply (ContinuousMap.norm_le _ (mul_nonneg hC dist_nonneg)).mpr
    intro t
    change ‖(actualOriginalDiskCurve K g A i z) t -
      (actualOriginalDiskCurve K g B i z) t‖ ≤ _
    rw [(hRead a i z t).2,(hRead b i z t).2]
    have hCancel (r u v : Matrix2) : r+u-(r+v)=u-v := by abel
    rw [hCancel]
    let j := coreToBanach K n ell hn.ne' R k a - coreToBanach K n ell hn.ne' R k b
    have hSame :
        E i j (z,t) = E i (coreToBanach K n ell hn.ne' R k a) (z,t)
          - E i (coreToBanach K n ell hn.ne' R k b) (z,t) := by
      have hMap : E i j = E i (coreToBanach K n ell hn.ne' R k a)
          - E i (coreToBanach K n ell hn.ne' R k b) :=
        (E i).map_sub (coreToBanach K n ell hn.ne' R k a) (coreToBanach K n ell hn.ne' R k b)
      exact congrArg
        (fun F : C(KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow.UnitDisk ×
          Set.Icc (0 : ℝ) 1, Matrix2) => F (z,t)) hMap
    rw [← hSame]
    calc
      _ ≤ ‖E i j‖ := (E i j).norm_coe_le_norm _
      _ ≤ ‖E i‖ * ‖j‖ := (E i).le_opNorm j
      _ ≤ C * dist a b := by
        rw [show ‖j‖ = dist a b from hdist]
        exact mul_le_mul_of_nonneg_right (hE i) dist_nonneg
  have hp : 0 ≤ (8*C) * dist a b := mul_nonneg (mul_nonneg (by norm_num) hC) dist_nonneg
  apply (pi_norm_le_iff_of_nonneg hp).2
  intro i
  let Z : KnotHolonomy.ProofExecution20261113.B2822ExplicitDiskSecondRow.UnitDisk := ⟨z,hz⟩
  let Ra := actualOriginalDiskCurve K g A i Z
  let Rb := actualOriginalDiskCurve K g B i Z
  have ha (t : Set.Icc (0 : ℝ) 1) : Ra t ∈ su2 := by
    simpa only [Ra,actualOriginalDiskCurve,curveCoefficientPath_apply,Z] using
      A.property.1 (g.tori.curve i z t.val) (realCurveTangent (𝓡 3) (g.tori.curve i z) t.val)
  have hb (t : Set.Icc (0 : ℝ) 1) : Rb t ∈ su2 := by
    simpa only [Rb,actualOriginalDiskCurve,curveCoefficientPath_apply,Z] using
      B.property.1 (g.tori.curve i z t.val) (realCurveTangent (𝓡 3) (g.tori.curve i z) t.val)
  have hReadA : intrinsicHolonomyTuple g A z hz i = nonflatMatrixHolonomy Ra ha := by
    unfold intrinsicHolonomyTuple curveHolonomy Ra actualOriginalDiskCurve <;> rfl
  have hReadB : intrinsicHolonomyTuple g B z hz i = nonflatMatrixHolonomy Rb hb := by
    unfold intrinsicHolonomyTuple curveHolonomy Rb actualOriginalDiskCurve <;> rfl
  change ‖(intrinsicHolonomyTuple g B z hz i : Matrix2) -
    (intrinsicHolonomyTuple g A z hz i : Matrix2)‖ ≤ _
  rw [hReadA,hReadB]
  exact (hCertifiedH1 Ra Rb ha hb).trans
    ((mul_le_mul_of_nonneg_left (hCoe Z i) (by norm_num)).trans_eq (by ring))

private theorem actual_original_atom_signed_integral_transfers_the_two_verified_bounds
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ)
    (g : IntrinsicGenerator K) (hg : IntrinsicGeneratorBasicGoal g)
    (q C : ℝ) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hClass : ∀ X Y : Fin g.arity → SU2,
      |g.class_function.scalar Y - g.class_function.scalar X| ≤
        q * ‖(fun i => (Y i : Matrix2)) - (fun i => (X i : Matrix2))‖)
    (hHol : ∀ (a b : Core K n ell hn.ne' R k) (z : ℂ) (hz : ‖z‖ ≤ 1),
      ‖(fun i => (intrinsicHolonomyTuple g (coreConnection R b.val) z hz i : Matrix2)) -
        (fun i => (intrinsicHolonomyTuple g (coreConnection R a.val) z hz i : Matrix2))‖ ≤ (8*C) * dist a b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a b : Core K n ell hn.ne' R k),
      |intrinsicValue g (coreConnection R b.val) - intrinsicValue g (coreConnection R a.val)| ≤
        L * dist a b := by
  classical
  let density := signedDisk.indicator (fun z => |g.disk_density.density z|)
  have hInt : Integrable density volume := abs_density_integrable g.disk_density
  have hδ₀ (z : ℂ) : 0 ≤ density z := by
    by_cases hz : z ∈ signedDisk
    · simp only [density,Set.indicator_of_mem hz,abs_nonneg]
    · simp only [density,Set.indicator_of_notMem hz,le_refl]
  refine ⟨(q * (8*C)) * ∫ z, density z,
    mul_nonneg (mul_nonneg hq (mul_nonneg (by norm_num) hC)) (integral_nonneg hδ₀),?_⟩
  intro a b
  let A := coreConnection R a.val
  let B := coreConnection R b.val
  let M := q * ((8*C) * dist a b)
  have hM : 0 ≤ M := mul_nonneg hq (mul_nonneg (mul_nonneg (by norm_num) hC) dist_nonneg)
  have hDiff (z : ℂ) : ‖intrinsicIntegrand g B z - intrinsicIntegrand g A z‖ ≤ M*density z := by
    by_cases hz : ‖z‖ ≤ 1
    · simp only [intrinsicIntegrand,dif_pos hz,← mul_sub,norm_mul,Real.norm_eq_abs]
      rw [show density z = |g.disk_density.density z| from Set.indicator_of_mem ((mem_signedDisk z).2 hz) _]
      exact (mul_le_mul_of_nonneg_left ((hClass _ _).trans
        (mul_le_mul_of_nonneg_left (hHol a b z hz) hq)) (abs_nonneg _)).trans_eq (mul_comm _ _)
    · simp only [intrinsicIntegrand,dif_neg hz,sub_self,norm_zero]
      exact mul_nonneg hM (hδ₀ z)
  change |intrinsicValue g B - intrinsicValue g A| ≤ _
  unfold intrinsicValue
  rw [← integral_sub (hg.1 B) (hg.1 A),← Real.norm_eq_abs]
  calc
    _ ≤ ∫ z, ‖intrinsicIntegrand g B z - intrinsicIntegrand g A z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M*density z := integral_mono ((hg.1 B).sub (hg.1 A)).norm (hInt.const_mul M) hDiff
    _ = _ := by rw [integral_const_mul]; dsimp only [M]; ring

/-- Genuine global Lipschitz bound for the original signed atom. The private
scalar, native closed-disk and integral facts use the same g, core and measure. -/
theorem actual_original_signed_disk_atom_is_globally_lipschitz_on_the_same_core
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k)
    (hm : BanachModelComparisonGoal K n ell hn.ne' R k)
    (g : IntrinsicGenerator K) (hg : IntrinsicGeneratorBasicGoal g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (a b : Core K n ell hn.ne' R k),
      |intrinsicValue g (coreConnection R b.val) - intrinsicValue g (coreConnection R a.val)| ≤
        L * dist a b := by
  obtain ⟨q,hq,hClass⟩ := actual_original_scalar_class_has_global_unitary_tuple_secants K g
  obtain ⟨C,hC,hHol⟩ := actual_original_signed_disk_holonomy_tuple_has_global_secants
    K n ell hn R k hk hm g actual_native_unitary_holonomy_has_global_coefficient_secants
  exact actual_original_atom_signed_integral_transfers_the_two_verified_bounds
    K n ell hn R k g hg q C hq hC hClass hHol

private theorem actual_lp_one_abs_hasSum (p : Perturbation) : HasSum (fun i : ℕ => ‖p i‖) ‖p‖ := by
  simpa only [ENNReal.toReal_one,Real.rpow_one] using lp.hasSum_norm (p := (1 : ENNReal)) (by simp) p

private theorem actual_core_series_term_norm_le_parameter
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (R : SmoothConnection K) (k : ℕ)
    (Q : WeightedFamily K)
    (hQ : ∀ i A, |intrinsicValue (Q.generator i) A| ≤ Q.weight i)
    (p : Perturbation) (i : ℕ) (a : Core K n ell hn R k) :
    ‖seriesTerm Q p (coreConnection R a.val) i‖ ≤ ‖p i‖ := by
  rw [seriesTerm,coefficient,norm_mul,Real.norm_eq_abs,abs_div,abs_of_pos (Q.weight_pos i),
    Real.norm_eq_abs,Real.norm_eq_abs (p i)]
  calc
    |p i| / Q.weight i * |intrinsicValue (Q.generator i) (coreConnection R a.val)| ≤
        |p i| / Q.weight i * Q.weight i :=
      mul_le_mul_of_nonneg_left (hQ i _) (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
    _ = |p i| := div_mul_cancel₀ _ (Q.weight_pos i).ne'

private theorem actual_fixed_family_core_series_uniformly_continuous
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (R : SmoothConnection K) (k : ℕ)
    (Q : WeightedFamily K)
    (hBound : ∀ i A, |intrinsicValue (Q.generator i) A| ≤ Q.weight i)
    (hAtom : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : Core K n ell hn R k),
      |intrinsicValue (Q.generator i) (coreConnection R b.val) -
        intrinsicValue (Q.generator i) (coreConnection R a.val)| ≤ C * dist a b) :
    SobolevExtensionGoal K n ell hn R k Q := by
  intro p
  let atom (i : ℕ) (a : Core K n ell hn R k) := intrinsicValue (Q.generator i) (coreConnection R a.val)
  let f (i : ℕ) (a : Core K n ell hn R k) := seriesTerm Q p (coreConnection R a.val) i
  have hf (i : ℕ) : UniformContinuous (f i) := by
    obtain ⟨C,hC,h⟩ := hAtom i
    have H : LipschitzWith ⟨|coefficient Q p i| * C,mul_nonneg (abs_nonneg _) hC⟩ (f i) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [Real.dist_eq]
      change |coefficient Q p i * atom i a - coefficient Q p i * atom i b| ≤ _
      rw [← mul_sub,abs_mul]
      calc
        _ ≤ |coefficient Q p i| * (C * dist b a) :=
          mul_le_mul_of_nonneg_left (h b a) (abs_nonneg _)
        _ = _ := by
          change _ = (|coefficient Q p i| * C) * dist a b
          simp only [dist_comm b a,mul_assoc]
    exact H.uniformContinuous
  have hFinite (s : Finset ℕ) : UniformContinuous (fun a => ∑ i ∈ s, f i a) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (uniformContinuous_const : UniformContinuous (fun _ : Core K n ell hn R k => (0 : ℝ)))
    | @insert i s hi hs =>
      simpa only [Finset.sum_insert hi] using (hf i).add hs
  have hM (i : ℕ) (a : Core K n ell hn R k) : ‖f i a‖ ≤ ‖p i‖ :=
    actual_core_series_term_norm_le_parameter K n ell hn R k Q hBound p i a
  have hUni := tendstoUniformly_tsum_nat (actual_lp_one_abs_hasSum p).summable hM
  exact hUni.uniformContinuous (Filter.Eventually.of_forall (fun n => hFinite (Finset.range n))).frequently

private def actual_canonical_completion_isometry_equiv
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (R : SmoothConnection K) (k : ℕ)
    (hm : BanachModelComparisonGoal K n ell hn R k) :
    Configuration K n ell hn R k ≃ᵢ BanachConfiguration K n ell hn R k where
  toEquiv := Equiv.ofBijective (completionToBanach K n ell hn R k)
      ⟨(completionToBanach_isometry K n ell hn R k).injective,hm.2.2.1⟩
  isometry_toFun := completionToBanach_isometry K n ell hn R k

private theorem actual_completion_extension_matches_original_banach_unique
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (R : SmoothConnection K) (k : ℕ)
    (hm : BanachModelComparisonGoal K n ell hn R k)
    (Q : WeightedFamily K) (hS : SobolevExtensionGoal K n ell hn R k Q) :
    ∃ hB : BanachPerturbationExtensionGoal K n ell hn R k Q,
      ∀ p a, banachPerturbationValue K n ell hn R k Q hB p (completionToBanach K n ell hn R k a) =
        realizedValue K n ell hn R k Q hS p a := by
  let e := actual_canonical_completion_isometry_equiv K n ell hn R k hm
  have hE (a : Configuration K n ell hn R k) : e a = completionToBanach K n ell hn R k a := rfl
  let f (p : Perturbation) := realizedValue K n ell hn R k Q hS p ∘ e.symm
  have hC (p : Perturbation) : Continuous (f p) :=
    (realizedValue_continuous K n ell hn R k Q hS p).comp e.symm.isometry.continuous
  have hAgreement (p : Perturbation) (a : Core K n ell hn R k) :
      f p (coreToBanach K n ell hn R k a) = coreValue K n ell hn R k Q p a := by
    rw [← completionToBanach_core,← hE (a : Configuration K n ell hn R k)]
    simpa only [f,Function.comp_apply,IsometryEquiv.symm_apply_apply,coreValue] using
      realizedValue_core K n ell hn R k Q hS p a
  have hSame (p : Perturbation) (F : BanachConfiguration K n ell hn R k → ℝ)
      (hF : Continuous F) (hD : ∀ a : Core K n ell hn R k,
        F (coreToBanach K n ell hn R k a) = coreValue K n ell hn R k Q p a) :
      ∀ a : Configuration K n ell hn R k, F (e a) = realizedValue K n ell hn R k Q hS p a := by
    intro a
    refine UniformSpace.Completion.induction_on
      (p := fun z : Configuration K n ell hn R k => F (e z) = realizedValue K n ell hn R k Q hS p z)
      a ?_ ?_
    · exact isClosed_eq (hF.comp e.isometry.continuous)
        (realizedValue_continuous K n ell hn R k Q hS p)
    · intro b
      simpa only [hE,completionToBanach_core,realizedValue_core,coreValue] using hD b
  have hB : BanachPerturbationExtensionGoal K n ell hn R k Q := by
    intro p
    refine ⟨f p,⟨hC p,hAgreement p⟩,?_⟩
    rintro F ⟨hF,hD⟩
    funext u
    obtain ⟨a,rfl⟩ := e.surjective u
    simpa only [f,Function.comp_apply,IsometryEquiv.symm_apply_apply] using hSame p F hF hD a
  refine ⟨hB,?_⟩
  intro p a
  rw [← hE]
  exact hSame p _ (Classical.choose_spec (hB p).exists).1
    (banachPerturbationValue_core K n ell hn R k Q hB p) a

theorem the_same_fixed_actual_core_truncations_converge_uniformly
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0)
    (R : SmoothConnection K) (k : ℕ) (Q : WeightedFamily K)
    (hBound : ∀ i A, |intrinsicValue (Q.generator i) A| ≤ Q.weight i)
    (p : Perturbation) :
    TendstoUniformly
      (fun N (a : Core K n ell hn R k) =>
        ∑ i ∈ Finset.range N, seriesTerm Q p (coreConnection R a.val) i)
      (coreValue K n ell hn R k Q p) atTop := by
  exact tendstoUniformly_tsum_nat (actual_lp_one_abs_hasSum p).summable
    (actual_core_series_term_norm_le_parameter K n ell hn R k Q hBound p)

/-- Original fixed Q: only the actual domination of atom values is used for the
uniform series. There is no uniform Lipschitz assumption on its atom constants. -/
theorem the_same_fixed_actual_weighted_family_has_both_native_continuous_realizations
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (hk : 3 ≤ k) (hm : BanachModelComparisonGoal K n ell hn.ne' R k)
    (Q : WeightedFamily K)
    (hBasic : ∀ i, IntrinsicGeneratorBasicGoal (Q.generator i))
    (hBound : ∀ i A, |intrinsicValue (Q.generator i) A| ≤ Q.weight i) :
    ∃ (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
      (hB : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
      ∀ p a, banachPerturbationValue K n ell hn.ne' R k Q hB p
        (completionToBanach K n ell hn.ne' R k a) =
          realizedValue K n ell hn.ne' R k Q hS p a := by
  have hAtoms (i : ℕ) :=
    actual_original_signed_disk_atom_is_globally_lipschitz_on_the_same_core
      K n ell hn R k hk hm (Q.generator i) (hBasic i)
  let hS := actual_fixed_family_core_series_uniformly_continuous K n ell hn.ne' R k Q hBound hAtoms
  obtain ⟨hB,h⟩ := actual_completion_extension_matches_original_banach_unique K n ell hn.ne' R k hm Q hS
  exact ⟨hS,hB,h⟩

private theorem actual_core_series_lipschitz_from_same_atom_divisor
    (K : Representative) (n ell : ℕ) (hn : (n : ℝ) ≠ 0) (R : SmoothConnection K) (k : ℕ)
    (Q : WeightedFamily K) (hQ : SeriesAnalyticGoal Q)
    (L : ℕ → ℝ)
    (hAtom : ∀ i (a b : Core K n ell hn R k),
      |intrinsicValue (Q.generator i) (coreConnection R b.val) -
        intrinsicValue (Q.generator i) (coreConnection R a.val)| ≤ L i * dist a b)
    (hWt : ∀ i, L i ≤ Q.weight i)
    (p : Perturbation) :
    LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (coreValue K n ell hn R k Q p) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  let A := coreConnection R a.val
  let B := coreConnection R b.val
  let fa (i : ℕ) := seriesTerm Q p A i
  let fb (i : ℕ) := seriesTerm Q p B i
  have ha : HasSum fa (coreValue K n ell hn R k Q p a) :=
    (hQ.2.2.1 p A).hasSum
  have hb : HasSum fb (coreValue K n ell hn R k Q p b) :=
    (hQ.2.2.1 p B).hasSum
  have hm : HasSum (fun i : ℕ => ‖p i‖ * dist a b) (‖p‖ * dist a b) :=
    (actual_lp_one_abs_hasSum p).mul_right (dist a b)
  rw [dist_eq_norm]
  change ‖coreValue K n ell hn R k Q p a - coreValue K n ell hn R k Q p b‖ ≤ ‖p‖ * dist a b
  refine (ha.sub hb).norm_le_of_bounded hm fun i => ?_
  change ‖coefficient Q p i * intrinsicValue (Q.generator i) A -
    coefficient Q p i * intrinsicValue (Q.generator i) B‖ ≤ _
  rw [← mul_sub,norm_mul]
  simp only [Real.norm_eq_abs,coefficient,abs_div,abs_of_pos (Q.weight_pos i)]
  calc
    _ ≤ |p i| / Q.weight i * (L i * dist b a) :=
      mul_le_mul_of_nonneg_left (hAtom i b a) (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
    _ ≤ |p i| / Q.weight i * (Q.weight i * dist b a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hWt i) dist_nonneg)
        (div_nonneg (abs_nonneg _) (Q.weight_pos i).le)
    _ = |p i| * dist a b := by
      rw [← mul_assoc,div_mul_cancel₀ _ (Q.weight_pos i).ne',dist_comm b a]

/-- Original actual generator-density input of the earlier tame-divisor parent,
before choosing any weights. It supplies exactly the original CylinderDensityGoal. -/
def WholeOriginalGeneratorDensity
    (K : Representative) (generator : ℕ → IntrinsicGenerator K) : Prop :=
  ∀ (G : IntrinsicGenerator K) (m : ℕ) (A : SmoothConnection K)
    (V : Fin m → SmoothConnection K) (S : Set (Fin m → ℝ)),
    IsCompact S → ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∃ i : ℕ,
      ∀ c ∈ S, ∀ d : ℕ, d ≤ j →
        ‖iteratedFDeriv ℝ d (fun y =>
          intrinsicValue (generator i) (affineConnection A V y) -
            intrinsicValue G (affineConnection A V y)) c‖ < ε

/-- One genuine original weighted family, not an arbitrary pre-existing Q,
simultaneously gives both original completions and the parameter-norm bound. -/
theorem the_original_tame_and_dense_generators_have_one_actual_sobolev_perturbation_family
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (hk : 3 ≤ k) (hm : BanachModelComparisonGoal K n ell hn.ne' R k)
    (generator : ℕ → IntrinsicGenerator K) (tame : ℕ → ℕ → ℝ)
    (hTame : ∀ k i, 0 ≤ tame k i)
    (hBasic : ∀ i, IntrinsicGeneratorBasicGoal (generator i))
    (hDeriv : ∀ (m : ℕ) (A : SmoothConnection K)
      (V : Fin m → SmoothConnection K) (j : ℕ), ∃ k : ℕ,
        ∀ (i : ℕ) (c : Fin m → ℝ),
          ‖iteratedFDeriv ℝ j (fun y =>
            intrinsicValue (generator i) (affineConnection A V y)) c‖ ≤ tame k i)
    (hDense : WholeOriginalGeneratorDensity K generator) :
    ∃ (Q : WeightedFamily K),
      Q.generator = generator ∧ SeriesAnalyticGoal Q ∧ CylinderDensityGoal Q ∧
      ∃ (hS : SobolevExtensionGoal K n ell hn.ne' R k Q)
        (hB : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q),
        (∀ p,
          LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (coreValue K n ell hn.ne' R k Q p) ∧
          LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (realizedValue K n ell hn.ne' R k Q hS p) ∧
          LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (banachPerturbationValue K n ell hn.ne' R k Q hB p)) ∧
        (∀ p a, banachPerturbationValue K n ell hn.ne' R k Q hB p
          (completionToBanach K n ell hn.ne' R k a) =
            realizedValue K n ell hn.ne' R k Q hS p a) := by
  classical
  choose V hV₀ hV using fun i =>
    the_actual_signed_disk_generator_has_one_value_bound_for_all_connections (generator i) (hBasic i)
  choose L hL₀ hL using fun i =>
    actual_original_signed_disk_atom_is_globally_lipschitz_on_the_same_core K n ell hn R k hk hm
      (generator i) (hBasic i)
  let T : ℕ → ℕ → ℝ := fun j i => match j with
    | 0 => max (V i) (L i)
    | k+1 => tame k i
  have hT₀ (j i : ℕ) : 0 ≤ T j i := by
    cases j with
    | zero => exact (hV₀ i).trans (le_max_left _ _)
    | succ k => exact hTame k i
  have hTV (A : SmoothConnection K) : ∃ k : ℕ, ∀ i, |intrinsicValue (generator i) A| ≤ T k i :=
    ⟨0, fun i => (hV i A).trans (le_max_left _ _)⟩
  have hTD (m : ℕ) (A : SmoothConnection K) (F : Fin m → SmoothConnection K) (j : ℕ) :
      ∃ k : ℕ, ∀ (i : ℕ) (c : Fin m → ℝ),
        ‖iteratedFDeriv ℝ j (fun y => intrinsicValue (generator i) (affineConnection A F y)) c‖ ≤ T k i := by
    obtain ⟨a,ha⟩ := hDeriv m A F j
    exact ⟨a+1,ha⟩
  obtain ⟨Q,hGen,hSer,hRatio,_,_,_,hCylinder⟩ :=
    the_original_boundary_holonomy_family_has_its_actual_first_tame_divisor
      K generator T hT₀ hBasic hTV hTD
  have hDecay (i : ℕ) : (1/2 : ℝ)^i ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      calc
        _ ≤ (1 : ℝ) * (1/2) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ 1 := by norm_num
  have hw (i : ℕ) : max (V i) (L i) ≤ Q.weight i := by
    have hRatioOne : max (V i) (L i) / Q.weight i ≤ (1 : ℝ) :=
      (hRatio 0 i (Nat.zero_le i)).trans (hDecay i)
    simpa only [one_mul] using ((div_le_iff₀ (Q.weight_pos i)).mp hRatioOne)
  have hb (i : ℕ) (a b : Core K n ell hn.ne' R k) :
      |intrinsicValue (Q.generator i) (coreConnection R b.val) -
        intrinsicValue (Q.generator i) (coreConnection R a.val)| ≤ L i * dist a b := by
    rw [hGen]; exact hL i a b
  have hCore (p : Perturbation) :
      LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (coreValue K n ell hn.ne' R k Q p) :=
    actual_core_series_lipschitz_from_same_atom_divisor K n ell hn.ne' R k Q hSer L hb
      (fun i => (le_max_right _ _).trans (hw i)) p
  let hS : SobolevExtensionGoal K n ell hn.ne' R k Q := fun p => (hCore p).uniformContinuous
  obtain ⟨hB,hBexact⟩ := actual_completion_extension_matches_original_banach_unique K n ell hn.ne' R k hm Q hS
  refine ⟨Q,hGen,hSer,hCylinder hDense,hS,hB,?_,hBexact⟩
  intro p
  have hR : LipschitzWith ⟨‖p‖,norm_nonneg p⟩ (realizedValue K n ell hn.ne' R k Q hS p) :=
    (hCore p).completion_extension
  refine ⟨hCore p,hR,?_⟩
  let e := actual_canonical_completion_isometry_equiv K n ell hn.ne' R k hm
  have hEq : banachPerturbationValue K n ell hn.ne' R k Q hB p =
      realizedValue K n ell hn.ne' R k Q hS p ∘ e.symm := by
    funext u
    obtain ⟨a,rfl⟩ := e.surjective u
    have hae : e a = completionToBanach K n ell hn.ne' R k a := rfl
    rw [Function.comp_apply,IsometryEquiv.symm_apply_apply,hae]
    exact hBexact p a
  rw [hEq]
  simpa only [mul_one] using hR.comp e.symm.isometry.lipschitz

/-- Exact original geometric realization goal (before Chern--Simons, gauge,
gradient, or critical-model regularity). The family is the same one supplied
by the strengthened old tame divisor. -/
theorem the_original_actual_boundary_family_is_a_perturbation_realization_construction
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (hk : 3 ≤ k) (hm : BanachModelComparisonGoal K n ell hn.ne' R k)
    (generator : ℕ → IntrinsicGenerator K) (tame : ℕ → ℕ → ℝ)
    (hTame : ∀ k i, 0 ≤ tame k i)
    (hBasic : ∀ i, IntrinsicGeneratorBasicGoal (generator i))
    (hDeriv : ∀ (m : ℕ) (A : SmoothConnection K)
      (V : Fin m → SmoothConnection K) (j : ℕ), ∃ k : ℕ,
        ∀ (i : ℕ) (c : Fin m → ℝ),
          ‖iteratedFDeriv ℝ j (fun y =>
            intrinsicValue (generator i) (affineConnection A V y)) c‖ ≤ tame k i)
    (hDense : WholeOriginalGeneratorDensity K generator) :
    PerturbationRealizationConstructionGoal K n ell hn.ne' R k := by
  obtain ⟨Q,_,hSeries,hDensity,hS,_,_,_⟩ :=
    the_original_tame_and_dense_generators_have_one_actual_sobolev_perturbation_family
      K n ell hn R k hk hm generator tame hTame hBasic hDeriv hDense
  exact ⟨Q,hSeries,hDensity,hS⟩

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
    (A₀ : SmoothConnection K) (m : ℕ), 3 ≤ m →
    BanachModelComparisonGoal K ν ℓ hν.ne' A₀ m →
    ∀ g : IntrinsicGenerator K, IntrinsicGeneratorBasicGoal g →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : Core K ν ℓ hν.ne' A₀ m,
        |intrinsicValue g (coreConnection A₀ b.val) -
          intrinsicValue g (coreConnection A₀ a.val)| ≤ L * dist a b :=
  actual_original_signed_disk_atom_is_globally_lipschitz_on_the_same_core

#print axioms actual_original_signed_disk_atom_is_globally_lipschitz_on_the_same_core

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
  (A₀ : SmoothConnection K) (m : ℕ), 3 ≤ m →
  BanachModelComparisonGoal K ν ℓ hν.ne' A₀ m →
  ∀ Q : WeightedFamily K,
    (∀ i, IntrinsicGeneratorBasicGoal (Q.generator i)) →
    (∀ i B, |intrinsicValue (Q.generator i) B| ≤ Q.weight i) →
    ∃ (HS : SobolevExtensionGoal K ν ℓ hν.ne' A₀ m Q)
      (HB : BanachPerturbationExtensionGoal K ν ℓ hν.ne' A₀ m Q),
      ∀ ρ b, banachPerturbationValue K ν ℓ hν.ne' A₀ m Q HB ρ
        (completionToBanach K ν ℓ hν.ne' A₀ m b) =
      realizedValue K ν ℓ hν.ne' A₀ m Q HS ρ b :=
  the_same_fixed_actual_weighted_family_has_both_native_continuous_realizations

#print axioms the_same_fixed_actual_weighted_family_has_both_native_continuous_realizations

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
  (A₀ : SmoothConnection K) (m : ℕ), 3 ≤ m →
  BanachModelComparisonGoal K ν ℓ hν.ne' A₀ m →
  ∀ (g : ℕ → IntrinsicGenerator K) (T : ℕ → ℕ → ℝ),
    (∀ j i, 0 ≤ T j i) →
    (∀ i, IntrinsicGeneratorBasicGoal (g i)) →
    (∀ (r : ℕ) (A : SmoothConnection K) (F : Fin r → SmoothConnection K) (s : ℕ),
      ∃ j : ℕ, ∀ (i : ℕ) (c : Fin r → ℝ),
        ‖iteratedFDeriv ℝ s (fun y =>
          intrinsicValue (g i) (affineConnection A F y)) c‖ ≤ T j i) →
    (∀ (G : IntrinsicGenerator K) (r : ℕ) (A : SmoothConnection K)
      (F : Fin r → SmoothConnection K) (D : Set (Fin r → ℝ)),
      IsCompact D → ∀ (s : ℕ) (ε : ℝ), 0 < ε → ∃ i : ℕ,
        ∀ c ∈ D, ∀ j : ℕ, j ≤ s →
          ‖iteratedFDeriv ℝ j (fun y =>
            intrinsicValue (g i) (affineConnection A F y) -
              intrinsicValue G (affineConnection A F y)) c‖ < ε) →
    ∃ Q : WeightedFamily K, Q.generator = g ∧ SeriesAnalyticGoal Q ∧ CylinderDensityGoal Q ∧
      ∃ (HS : SobolevExtensionGoal K ν ℓ hν.ne' A₀ m Q)
        (HB : BanachPerturbationExtensionGoal K ν ℓ hν.ne' A₀ m Q),
        (∀ ρ,
          LipschitzWith ⟨‖ρ‖,norm_nonneg ρ⟩ (coreValue K ν ℓ hν.ne' A₀ m Q ρ) ∧
          LipschitzWith ⟨‖ρ‖,norm_nonneg ρ⟩ (realizedValue K ν ℓ hν.ne' A₀ m Q HS ρ) ∧
          LipschitzWith ⟨‖ρ‖,norm_nonneg ρ⟩ (banachPerturbationValue K ν ℓ hν.ne' A₀ m Q HB ρ)) ∧
        (∀ ρ b, banachPerturbationValue K ν ℓ hν.ne' A₀ m Q HB ρ
          (completionToBanach K ν ℓ hν.ne' A₀ m b) =
          realizedValue K ν ℓ hν.ne' A₀ m Q HS ρ b) :=
  the_original_tame_and_dense_generators_have_one_actual_sobolev_perturbation_family

#print axioms the_original_tame_and_dense_generators_have_one_actual_sobolev_perturbation_family

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : 0 < (ν : ℝ))
  (A₀ : SmoothConnection K) (m : ℕ), 3 ≤ m →
  BanachModelComparisonGoal K ν ℓ hν.ne' A₀ m →
  ∀ (g : ℕ → IntrinsicGenerator K) (T : ℕ → ℕ → ℝ),
    (∀ j i, 0 ≤ T j i) →
    (∀ i, IntrinsicGeneratorBasicGoal (g i)) →
    (∀ (r : ℕ) (A : SmoothConnection K) (F : Fin r → SmoothConnection K) (s : ℕ),
      ∃ j : ℕ, ∀ (i : ℕ) (c : Fin r → ℝ),
        ‖iteratedFDeriv ℝ s (fun y =>
          intrinsicValue (g i) (affineConnection A F y)) c‖ ≤ T j i) →
    (∀ (G : IntrinsicGenerator K) (r : ℕ) (A : SmoothConnection K)
      (F : Fin r → SmoothConnection K) (D : Set (Fin r → ℝ)),
      IsCompact D → ∀ (s : ℕ) (ε : ℝ), 0 < ε → ∃ i : ℕ,
        ∀ c ∈ D, ∀ j : ℕ, j ≤ s →
          ‖iteratedFDeriv ℝ j (fun y =>
            intrinsicValue (g i) (affineConnection A F y) -
              intrinsicValue G (affineConnection A F y)) c‖ < ε) →
    PerturbationRealizationConstructionGoal K ν ℓ hν.ne' A₀ m :=
  the_original_actual_boundary_family_is_a_perturbation_realization_construction

#print axioms the_original_actual_boundary_family_is_a_perturbation_realization_construction

example :
  ∀ (K : Representative) (ν ℓ : ℕ) (hν : (ν : ℝ) ≠ 0)
  (A₀ : SmoothConnection K) (m : ℕ) (Q : WeightedFamily K),
  (∀ i B, |intrinsicValue (Q.generator i) B| ≤ Q.weight i) →
  ∀ ρ : Perturbation, TendstoUniformly
    (fun N (a : Core K ν ℓ hν A₀ m) =>
      ∑ i ∈ Finset.range N, seriesTerm Q ρ (coreConnection A₀ a.val) i)
    (coreValue K ν ℓ hν A₀ m Q ρ) Filter.atTop :=
  the_same_fixed_actual_core_truncations_converge_uniformly

#print axioms the_same_fixed_actual_core_truncations_converge_uniformly

end KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
