import KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension
import KnotHolonomy.Dots.Development.HolonomyPerturbation.FirstVariation
import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation
import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEInvariants
import Mathlib.Topology.Algebra.Module.FiniteDimension
import KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

open Set Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise unitInterval
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private actual_su2_norm_le_one from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualAmbientClassDerivative
open private actual_mul_norm_le_two actual_adjoint_norm_le from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

/-- The old full-SU(2) transport viewed on exactly the compact time domain. -/
def actualCompactTransport (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) : MatrixTimePath :=
  ⟨fun t => nonflatMatrixTransport B hB (t : ℝ),
    continuousOn_iff_continuous_restrict.1 fun _ ht =>
      (nonflatMatrixTransport_hasDerivWithinAt B hB ht).continuousWithinAt⟩

/-- Adjoints of the actual transport on its original unit interval. -/
def actualCompactTransportAdjoint (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) : MatrixTimePath :=
  ⟨fun t => (nonflatMatrixTransport B hB (t : ℝ))ᴴ,
    continuousOn_iff_continuous_restrict.1 fun _ ht =>
      (matrix_hasDerivWithinAt_conjTranspose
        (nonflatMatrixTransport_hasDerivWithinAt B hB ht)).continuousWithinAt⟩

/-- Actual chronological insertion of D between the fixed left and right paths. -/
def actualOrderedInsertion (A V : MatrixTimePath) : MatrixTimePath →L[ℝ] MatrixTimePath :=
  let right : MatrixTimePath →ₗ[ℝ] MatrixTimePath := {
    toFun := fun D => matrixPathApply (matrixMultiplicationPathCLM D) V
    map_add' D E := by
      apply ContinuousMap.ext
      intro t
      change (D t + E t) * V t = D t * V t + E t * V t
      exact add_mul _ _ _
    map_smul' c D := by
      apply ContinuousMap.ext
      intro t
      change (c • D t) * V t = c • (D t * V t)
      exact Matrix.smul_mul c _ _
  }
  let boundedRight := right.mkContinuous (2 * ‖V‖) (fun D => by
    apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 2 * ‖V‖ * ‖D‖)).2
    intro t
    change ‖D t * V t‖ ≤ _
    calc
      _ ≤ 2 * ‖D t‖ * ‖V t‖ := actual_mul_norm_le_two _ _
      _ ≤ 2 * ‖D‖ * ‖V‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (D.norm_coe_le_norm t) (by norm_num))
          (V.norm_coe_le_norm t) (norm_nonneg _) (by positivity)
      _ = _ := by ring)
  (matrixPathApply (matrixMultiplicationPathCLM A)).comp boundedRight

@[simp] theorem actualOrderedInsertion_apply (A V D : MatrixTimePath) (t : I) :
    actualOrderedInsertion A V D t = A t * D t * V t := by
  change A t * (D t * V t) = A t * D t * V t
  exact (mul_assoc _ _ _).symm

private theorem actualOrderedInsertion_sub_right (A U V D : MatrixTimePath) :
    actualOrderedInsertion A (V-U) D =
      actualOrderedInsertion A V D - actualOrderedInsertion A U D := by
  apply ContinuousMap.ext
  intro t
  simp only [actualOrderedInsertion_apply, ContinuousMap.sub_apply, mul_sub]

private theorem actual_triple_bound (A D V : Matrix2) {d v : ℝ}
    (hA : ‖A‖ ≤ 1) (hD : ‖D‖ ≤ d) (hV : ‖V‖ ≤ v) :
    ‖A * D * V‖ ≤ 4 * d * v := by
  have hd : 0 ≤ d := (norm_nonneg D).trans hD
  have hAD : ‖A * D‖ ≤ 2 * d := by
    calc
      _ ≤ 2 * ‖A‖ * ‖D‖ := actual_mul_norm_le_two _ _
      _ ≤ 2 * 1 * d := mul_le_mul
        (mul_le_mul_of_nonneg_left hA (by norm_num)) hD (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ 2 * ‖A * D‖ * ‖V‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * (2*d) * v := mul_le_mul
      (mul_le_mul_of_nonneg_left hAD (by norm_num)) hV (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem actualOrderedInsertion_bound (A V D : MatrixTimePath)
    (hA : ∀ t, ‖A t‖ ≤ 1) :
    ‖actualOrderedInsertion A V D‖ ≤ 4 * ‖D‖ * ‖V‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 4 * ‖D‖ * ‖V‖)).2
  intro t
  rw [actualOrderedInsertion_apply]
  exact actual_triple_bound _ _ _ (hA t) (D.norm_coe_le_norm t) (V.norm_coe_le_norm t)

private theorem actualCompactTransport_norm (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (t : I) :
    ‖actualCompactTransport B hB t‖ ≤ 1 :=
  actual_su2_norm_le_one ⟨_, nonflatMatrixTransport_mem_SU2 B hB t.property⟩

private theorem actualCompactTransport_norm_path (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) :
    ‖actualCompactTransport B hB‖ ≤ 1 :=
  (ContinuousMap.norm_le _ (by norm_num)).2 (actualCompactTransport_norm B hB)

private theorem actualCompactTransportAdjoint_norm (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    (t : I) : ‖actualCompactTransportAdjoint B hB t‖ ≤ 1 :=
  (actual_adjoint_norm_le (actualCompactTransport B hB t)).trans (actualCompactTransport_norm B hB t)

/-- Exact same-interval comparison without a new normalization of the transport. -/
theorem the_actual_unitary_transport_difference_is_its_ordered_volterra_integral
    (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (t : I) :
    actualCompactTransport C hC t - actualCompactTransport B hB t =
      actualCompactTransport B hB t *
        matrixTimePrimitive
          (actualOrderedInsertion (actualCompactTransportAdjoint B hB) (actualCompactTransport C hC)
            (B - C)) t := by
  let U := nonflatMatrixTransport B hB
  let V := nonflatMatrixTransport C hC
  let W : ℝ → Matrix2 := fun s => (U s)ᴴ * V s
  let G := actualOrderedInsertion (actualCompactTransportAdjoint B hB)
      (actualCompactTransport C hC) (B-C)
  let I₁ := Icc (0 : ℝ) 1
  have hg (s : ℝ) (hs : s ∈ I₁) :
      matrixTimeExtend G s = (U s)ᴴ * (matrixTimeExtend B s - matrixTimeExtend C s) * V s := by
    let x : I := ⟨s,hs⟩
    change matrixTimeExtend G (x : ℝ) = _
    rw [matrixTimeExtend_coe,actualOrderedInsertion_apply]
    have hb : matrixTimeExtend B s = B x := matrixTimeExtend_coe B x
    have hc : matrixTimeExtend C s = C x := matrixTimeExtend_coe C x
    rw [hb,hc]
    rfl
  have hd (s : ℝ) (hs : s ∈ I₁) : HasDerivWithinAt W (matrixTimeExtend G s) I₁ s := by
    rw [hg s hs]
    have hU := nonflatMatrixTransport_hasDerivWithinAt B hB hs
    have hV := nonflatMatrixTransport_hasDerivWithinAt C hC hs
    have hsk : (matrixTimeExtend B s)ᴴ = -matrixTimeExtend B s :=
      (hB (projIcc (0 : ℝ) 1 zero_le_one s)).1
    have hh := matrix_hasDerivWithinAt_mul (matrix_hasDerivWithinAt_conjTranspose hU) hV
    apply hh.congr_deriv
    simp only [U,V,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hsk,
      mul_neg,neg_neg,sub_eq_add_neg,mul_add,add_mul,neg_mul,mul_assoc]
  have hsmall : Icc (0 : ℝ) (t : ℝ) ⊆ I₁ := fun _ hx => ⟨hx.1,hx.2.trans t.property.2⟩
  have hW : ContinuousOn W I₁ := fun s hs => (hd s hs).continuousWithinAt
  have hAt (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (t : ℝ)) : HasDerivAt W (matrixTimeExtend G s) s :=
    (hd s ⟨hs.1.le,hs.2.le.trans t.property.2⟩).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le t.property.2))
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    t.property.1 (hW.mono hsmall) hAt ((matrixTimeExtend G).continuous.intervalIntegrable _ _)
  have h0 : W 0 = 1 := by simp [W,U,V,Matrix.conjTranspose_one]
  have hI : matrixTimePrimitive G t = W t - 1 := by
    rw [matrixTimePrimitive_apply,hEq,h0]
  have hu : U t * (U t)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp
      ((Matrix.mem_specialUnitaryGroup_iff.mp (nonflatMatrixTransport_mem_SU2 B hB t.property)).1)
  change V t - U t = U t * matrixTimePrimitive G t
  rw [hI]
  simp only [W,mul_sub,← mul_assoc,hu,one_mul,mul_one]

/-- The useful global all-time secant used only to control the true quadratic remainder. -/
theorem actual_native_unitary_transport_path_secants
    (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) :
    ‖actualCompactTransport C hC - actualCompactTransport B hB‖ ≤ 8 * ‖B-C‖ := by
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 8 * ‖B-C‖)).2
  intro t
  rw [ContinuousMap.sub_apply,the_actual_unitary_transport_difference_is_its_ordered_volterra_integral B C hB hC t]
  let G := actualOrderedInsertion (actualCompactTransportAdjoint B hB) (actualCompactTransport C hC) (B-C)
  have hG : ‖G‖ ≤ 4 * ‖B-C‖ := by
    have hb : (4 * ‖B-C‖) * ‖actualCompactTransport C hC‖ ≤ (4 * ‖B-C‖) * 1 :=
      mul_le_mul_of_nonneg_left (actualCompactTransport_norm_path C hC) (by positivity)
    exact (actualOrderedInsertion_bound _ _ _ (actualCompactTransportAdjoint_norm B hB)).trans
      (by simpa only [mul_one] using hb)
  have hI : ‖matrixTimePrimitive G t‖ ≤ 4 * ‖B-C‖ :=
    ((matrixTimePrimitive G).norm_coe_le_norm t).trans ((matrixTimePrimitive_norm_le G).trans hG)
  calc
    _ ≤ 2 * ‖actualCompactTransport B hB t‖ * ‖matrixTimePrimitive G t‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * 1 * (4 * ‖B-C‖) := mul_le_mul
        (mul_le_mul_of_nonneg_left (actualCompactTransport_norm B hB t) (by norm_num))
        hI (norm_nonneg _) (by norm_num)
    _ = _ := by ring

/-- The actual derivative candidate has the negative sign of U'=-B U.
All components are the original bounded path operators. -/
def actualSignedEndpointDuhamel (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2) :
    MatrixTimePath →L[ℝ] Matrix2 :=
  -((matrixLeftMultiplication (actualCompactTransport B hB (1 : I))).comp
    ((ContinuousMap.evalCLM ℝ (1 : I)).comp
      (matrixTimePrimitiveCLM.comp
        (actualOrderedInsertion (actualCompactTransportAdjoint B hB) (actualCompactTransport B hB)))))

@[simp] theorem actualSignedEndpointDuhamel_apply (B : MatrixTimePath) (hB : ∀ t, B t ∈ su2)
    (D : MatrixTimePath) :
    actualSignedEndpointDuhamel B hB D =
      -(actualCompactTransport B hB (1 : I) *
        matrixTimePrimitive
          (actualOrderedInsertion (actualCompactTransportAdjoint B hB) (actualCompactTransport B hB) D)
          (1 : I)) := rfl

/-- Exact quadratic endpoint error in the original sup coefficient norm. -/
theorem the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder
    (B D : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hBD : ∀ t, (B+D) t ∈ su2) :
    ‖((nonflatMatrixHolonomy (B+D) hBD : SU2) : Matrix2) -
      ((nonflatMatrixHolonomy B hB : SU2) : Matrix2) -
      actualSignedEndpointDuhamel B hB D‖ ≤ 64 * ‖D‖ ^ 2 := by
  let U := actualCompactTransport B hB
  let V := actualCompactTransport (B+D) hBD
  let Adj := actualCompactTransportAdjoint B hB
  let R := actualOrderedInsertion Adj (V-U) D
  have hv : ‖V-U‖ ≤ 8 * ‖D‖ := by
    have hh := actual_native_unitary_transport_path_secants B (B+D) hB hBD
    have he : B-(B+D) = -D := by abel
    simpa only [V,U,he,norm_neg] using hh
  have hR : ‖R‖ ≤ 32 * ‖D‖ ^ 2 := by
    calc
      _ ≤ 4 * ‖D‖ * ‖V-U‖ := actualOrderedInsertion_bound _ _ _ (actualCompactTransportAdjoint_norm B hB)
      _ ≤ 4 * ‖D‖ * (8 * ‖D‖) := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  have hPR : ‖matrixTimePrimitive R (1 : I)‖ ≤ 32 * ‖D‖ ^ 2 :=
    ((matrixTimePrimitive R).norm_coe_le_norm 1).trans ((matrixTimePrimitive_norm_le R).trans hR)
  have hd : V (1 : I) - U (1 : I) =
      -(U (1 : I) * matrixTimePrimitive (actualOrderedInsertion Adj V D) (1 : I)) := by
    have h := the_actual_unitary_transport_difference_is_its_ordered_volterra_integral B (B+D) hB hBD 1
    have he : B-(B+D) = -D := by abel
    rw [he, map_neg] at h
    change V 1 - U 1 = U 1 * matrixTimePrimitiveCLM (-(actualOrderedInsertion Adj V D)) 1 at h
    simpa only [map_neg,ContinuousMap.neg_apply,mul_neg,matrixTimePrimitiveCLM_apply] using h
  have hErr :
      V (1 : I) - U (1 : I) - actualSignedEndpointDuhamel B hB D =
      -(U (1 : I) * matrixTimePrimitive R (1 : I)) := by
    rw [hd,actualSignedEndpointDuhamel_apply]
    change -(U 1 * matrixTimePrimitiveCLM (actualOrderedInsertion Adj V D) 1) -
      -(U 1 * matrixTimePrimitiveCLM (actualOrderedInsertion Adj U D) 1) =
      -(U 1 * matrixTimePrimitiveCLM R 1)
    rw [show R = actualOrderedInsertion Adj V D - actualOrderedInsertion Adj U D from
      actualOrderedInsertion_sub_right Adj U V D, map_sub, ContinuousMap.sub_apply, mul_sub]
    abel
  change ‖V (1 : I) - U (1 : I) - actualSignedEndpointDuhamel B hB D‖ ≤ _
  rw [hErr,norm_neg]
  calc
    _ ≤ 2 * ‖U (1 : I)‖ * ‖matrixTimePrimitive R (1 : I)‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * 1 * (32 * ‖D‖ ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (actualCompactTransport_norm B hB 1) (by norm_num))
        hPR (norm_nonneg _) (by norm_num)
    _ = _ := by ring

#print axioms the_actual_unitary_transport_difference_is_its_ordered_volterra_integral
#print axioms the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder

example :
  ∀ (B C : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (t : I),
  actualCompactTransport C hC t - actualCompactTransport B hB t =
    actualCompactTransport B hB t *
      matrixTimePrimitive
        (actualOrderedInsertion (actualCompactTransportAdjoint B hB)
          (actualCompactTransport C hC) (B - C)) t
    := the_actual_unitary_transport_difference_is_its_ordered_volterra_integral

example :
  ∀ (B H : MatrixTimePath) (hB : ∀ t, B t ∈ su2) (hBH : ∀ t, (B + H) t ∈ su2),
  ‖((nonflatMatrixHolonomy (B + H) hBH : SU2) : Matrix2) -
    ((nonflatMatrixHolonomy B hB : SU2) : Matrix2) -
    actualSignedEndpointDuhamel B hB H‖ ≤ 64 * ‖H‖ ^ 2
    := the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder

end KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

open Set Function Filter Manifold MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise unitInterval Topology Manifold ContDiff
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactAtomsHaveTheirNativeSobolevCoefficientTrace
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualJointCoefficientPaths
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedSecondVariation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

abbrev ClosedAtomDisk := {z : ℂ // ‖z‖ ≤ 1}

/-- Real bounded slice of the same compact disk-times-time coefficient readout. -/
def actualAtomDiskSlice (z : ClosedAtomDisk) : C(ClosedAtomDisk × I, Matrix2) →L[ℝ] MatrixTimePath :=
  (show C(ClosedAtomDisk × I, Matrix2) →ₗ[ℝ] MatrixTimePath from {
    toFun := fun f => ⟨fun t => f (z,t), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
    map_add' f g := by apply ContinuousMap.ext; intro t; rfl
    map_smul' c f := by apply ContinuousMap.ext; intro t; rfl
  }).mkContinuous 1 (fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => f.norm_coe_le_norm (z,t))

@[simp] theorem actualAtomDiskSlice_apply (z : ClosedAtomDisk) (f : C(ClosedAtomDisk × I, Matrix2))
    (t : I) : actualAtomDiskSlice z f t = f (z,t) := rfl

private theorem actualAtomDiskSlice_continuous_after_fixed_path (f : C(ClosedAtomDisk × I, Matrix2)) :
    Continuous (fun z => actualAtomDiskSlice z f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun x : ClosedAtomDisk × I => f x)
  exact f.continuous

private theorem native_su2_coefficients_closed : IsClosed (su2 : Set Matrix2) :=
  (su2.toSubmodule).closed_of_finiteDimensional

/-- The original affine coefficient on the original complete physical space. -/
def actualCompletedDiskCoefficient {K : Representative} (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K)
    (L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (u : BanachConfiguration K n ell hn.ne' R k) (i : Fin g.arity) (z : ClosedAtomDisk) :
    MatrixTimePath :=
  actualOriginalDiskCurve K g R i z + actualAtomDiskSlice z (L i u)

private theorem actual_complete_core_has_dense_exact_image
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K) (k : ℕ) :
    DenseRange (coreToBanach K n ell hn.ne' R k) := by
  let E := coreToBanach K n ell hn.ne' R k
  have hModel := the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn.ne' R k
  intro u
  apply closure_subtype.mpr
  have h :
      ((fun x : BanachConfiguration K n ell hn.ne' R k =>
          (x : BoundaryOrbifoldSobolev.OneJetL2 K n k)) '' Set.range E) =
        Set.range (BoundaryOrbifoldSobolev.oneFormJetLpMap K n ell hn.ne' R.val R.property.1 k) := by
    ext b
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨E a,⟨a,rfl⟩,rfl⟩
  rw [h,hModel.2.1]
  exact u.property

/-- B2838 readout on the whole completed original U, using actual B2847
density, the original closed real su2 algebra, and all closed disk edge points. -/
theorem the_actual_completed_boundary_disk_has_its_affine_su2_coefficient_paths
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k) (g : IntrinsicGenerator K) :
    let U := BanachConfiguration K n ell hn.ne' R k
    ∃ (L : Fin g.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2)) (M : ℝ),
      0 ≤ M ∧ (∀ i, ‖L i‖ ≤ M) ∧
      (∀ (u : U) i z t, actualCompletedDiskCoefficient n ell hn R k g L u i z t ∈ su2) ∧
      (∀ (u : U) i z t, actualAtomDiskSlice z (L i u) t ∈ su2) ∧
      (∀ (u : U) i, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u i)) ∧
      (∀ (a : Core K n ell hn.ne' R k) i z,
        actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) i z =
          actualOriginalDiskCurve K g (coreConnection R a.val) i z) := by
  classical
  let U := BanachConfiguration K n ell hn.ne' R k
  let core := coreToBanach K n ell hn.ne' R k
  have hDense := actual_complete_core_has_dense_exact_image K n ell hn R k
  have hModel := the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn.ne' R k
  obtain ⟨L,M,hM,hL,hCore,_⟩ :=
    the_same_original_holonomy_atoms_have_their_bounded_native_Sobolev_coefficient_trace
      K n ell hn R k hk hModel g (1 : Circle)
  obtain ⟨hBase,hdensity,hJoint⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K g
  have hDir (u : U) (i : Fin g.arity) (z : ClosedAtomDisk) (t : I) :
      actualAtomDiskSlice z (L i u) t ∈ su2 := by
    let V : U → Matrix2 := fun u => actualAtomDiskSlice z (L i u) t
    have hcont : Continuous V :=
      ((continuous_eval_const t : Continuous (fun y : MatrixTimePath => y t))).comp ((actualAtomDiskSlice z).continuous.comp (L i).continuous)
    have hClosed : IsClosed {u | V u ∈ su2} := native_su2_coefficients_closed.preimage hcont
    have hRange : Set.range core ⊆ {u | V u ∈ su2} := by
      rintro _ ⟨a,rfl⟩
      change L i (core a) (z,t) ∈ su2
      rw [(hCore a i z t).1]
      exact matrixOneForm_mem_su2 a.val _ _
    exact (closure_minimal hRange hClosed) (hDense u)
  refine ⟨L,M,hM,hL,?_,hDir,?_,?_⟩
  · intro u i z t
    change actualOriginalDiskCurve K g R i z t + actualAtomDiskSlice z (L i u) t ∈ su2
    exact su2.add_mem (R.property.1 _ _) (hDir u i z t)
  · intro u i
    exact (hBase R i).add (actualAtomDiskSlice_continuous_after_fixed_path (L i u))
  · intro a i z
    apply ContinuousMap.ext
    intro t
    exact (hCore a i z t).2.symm

#print axioms the_actual_completed_boundary_disk_has_its_affine_su2_coefficient_paths

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (A : SmoothConnection K) (k : ℕ), 3 ≤ k →
    ∀ (P : IntrinsicGenerator K),
      let U := BanachConfiguration K n ell hn.ne' A k
      ∃ (Δ : Fin P.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2)) (L : ℝ),
        0 ≤ L ∧ (∀ j, ‖Δ j‖ ≤ L) ∧
        (∀ (u : U) j z t, actualCompletedDiskCoefficient n ell hn A k P Δ u j z t ∈ su2) ∧
        (∀ (u : U) j z t, actualAtomDiskSlice z (Δ j u) t ∈ su2) ∧
        (∀ (u : U) j, Continuous (actualCompletedDiskCoefficient n ell hn A k P Δ u j)) ∧
        ∀ (a : Core K n ell hn.ne' A k) j z,
          actualCompletedDiskCoefficient n ell hn A k P Δ
            (coreToBanach K n ell hn.ne' A k a) j z =
          actualOriginalDiskCurve K P (coreConnection A a.val) j z :=
  the_actual_completed_boundary_disk_has_its_affine_su2_coefficient_paths

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative


namespace KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

/-! Continuity of the actual test insertion after fixing a direction.
The evaluation by z below is only ever applied to a fixed coefficient path. -/

theorem actualCompactTransport_continuous_of_coefficients
    {Z : Type*} [MetricSpace Z] (B : Z → MatrixTimePath)
    (hB : ∀ z t, B z t ∈ su2) (hc : Continuous B) :
    Continuous (fun z => actualCompactTransport (B z) (hB z)) := by
  apply Metric.continuous_iff.mpr
  intro z ε hε
  obtain ⟨δ,hδ,hBδ⟩ := Metric.continuous_iff.mp hc z (ε/8) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro w hw
  have hd := hBδ w hw
  calc
    dist (actualCompactTransport (B w) (hB w)) (actualCompactTransport (B z) (hB z)) ≤
        8 * dist (B w) (B z) := by
      simp only [dist_eq_norm]
      rw [norm_sub_rev (B w) (B z)]
      exact actual_native_unitary_transport_path_secants (B z) (B w) (hB z) (hB w)
    _ < ε := by linarith

private theorem actualCompactTransportAdjoint_dist_le {B C : MatrixTimePath}
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) :
    dist (actualCompactTransportAdjoint B hB) (actualCompactTransportAdjoint C hC) ≤
      dist (actualCompactTransport B hB) (actualCompactTransport C hC) := by
  simp only [dist_eq_norm]
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).2
  intro t
  change ‖(actualCompactTransport B hB t)ᴴ - (actualCompactTransport C hC t)ᴴ‖ ≤ _
  rw [← Matrix.conjTranspose_sub]
  exact (actual_adjoint_norm_le _).trans
    ((actualCompactTransport B hB - actualCompactTransport C hC).norm_coe_le_norm t)

theorem actualSignedEndpointDuhamel_continuous_after_test
    {Z : Type*} [MetricSpace Z] (B D : Z → MatrixTimePath)
    (hB : ∀ z t, B z t ∈ su2) (hBc : Continuous B) (hDc : Continuous D) :
    Continuous (fun z => actualSignedEndpointDuhamel (B z) (hB z) (D z)) := by
  let U := fun z => actualCompactTransport (B z) (hB z)
  let A := fun z => actualCompactTransportAdjoint (B z) (hB z)
  have hU : Continuous U := actualCompactTransport_continuous_of_coefficients B hB hBc
  have hA : Continuous A := by
    apply Metric.continuous_iff.mpr
    intro z ε hε
    obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hU z ε hε
    exact ⟨δ,hδ,fun y hy => (actualCompactTransportAdjoint_dist_le (hB y) (hB z)).trans_lt (h y hy)⟩
  let V := fun z => matrixPathApply (matrixMultiplicationPathCLM (D z)) (U z)
  have hV : Continuous V :=
    (matrixPathApplyCLM.continuous.comp (matrixMultiplicationPathCLM.continuous.comp hDc)).clm_apply hU
  let W := fun z => matrixPathApply (matrixMultiplicationPathCLM (A z)) (V z)
  have hW : Continuous W :=
    (matrixPathApplyCLM.continuous.comp (matrixMultiplicationPathCLM.continuous.comp hA)).clm_apply hV
  have hU1 : Continuous (fun z => U z (1 : I)) := (continuous_eval_const (1 : I)).comp hU
  have hI : Continuous (fun z => matrixTimePrimitive (W z) (1 : I)) :=
    ((ContinuousMap.evalCLM ℝ (1 : I)).comp matrixTimePrimitiveCLM).continuous.comp hW
  exact ((matrixLeftMultiplication.continuous.comp hU1).clm_apply hI).neg


theorem actualSignedDuhamel_norm_apply_le (B D : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) : ‖actualSignedEndpointDuhamel B hB D‖ ≤ 8 * ‖D‖ := by
  let U := actualCompactTransport B hB
  let A := actualCompactTransportAdjoint B hB
  let X := actualOrderedInsertion A U D
  have hX : ‖X‖ ≤ 4 * ‖D‖ := by
    have h : (4 * ‖D‖) * ‖U‖ ≤ (4 * ‖D‖) * 1 :=
      mul_le_mul_of_nonneg_left (actualCompactTransport_norm_path B hB) (by positivity)
    exact (actualOrderedInsertion_bound _ _ _ (actualCompactTransportAdjoint_norm B hB)).trans
      (by simpa only [mul_one] using h)
  have hI : ‖matrixTimePrimitive X (1 : I)‖ ≤ 4 * ‖D‖ :=
    ((matrixTimePrimitive X).norm_coe_le_norm 1).trans ((matrixTimePrimitive_norm_le X).trans hX)
  rw [actualSignedEndpointDuhamel_apply,norm_neg]
  change ‖U 1 * matrixTimePrimitive X 1‖ ≤ 8 * ‖D‖
  calc
    _ ≤ 2 * ‖U (1 : I)‖ * ‖matrixTimePrimitive X (1 : I)‖ := actual_mul_norm_le_two _ _
    _ ≤ 2 * 1 * (4 * ‖D‖) := mul_le_mul
      (mul_le_mul_of_nonneg_left (actualCompactTransport_norm B hB 1) (by norm_num))
      hI (norm_nonneg _) (by norm_num)
    _ = _ := by ring


end KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel

open KnotHolonomy.ProofExecution20261113.OriginalSignedNativeTransportDuhamel
open KnotHolonomy.ProofExecution20261113.OriginalNativeHolonomyUnitaryDifference

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

/-! Same completed native paths and their actual endpoint readout.
The transport here is the actual one used in intrinsicHolonomyTuple. -/

private theorem actualFiberEndpoint_eq_of_coefficient_eq {B C : MatrixTimePath}
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (h : B = C) :
    ((nonflatMatrixHolonomy B hB : SU2) : Matrix2) =
      ((nonflatMatrixHolonomy C hC : SU2) : Matrix2) := by
  subst C
  rfl

private theorem actualAtomDiskSlice_norm_apply_le (z : ClosedAtomDisk)
    (F : C(ClosedAtomDisk × I, Matrix2)) : ‖actualAtomDiskSlice z F‖ ≤ ‖F‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg F)).2 fun t => F.norm_coe_le_norm (z,t)


section ActualDisk
variable (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
  (R : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K)
variable (L : Fin g.arity → (BanachConfiguration K n ell hn.ne' R k) →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
variable (hSu : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)

def actualCompletedDiskHolonomy (u : (BanachConfiguration K n ell hn.ne' R k)) (z : ClosedAtomDisk) : Fin g.arity → SU2 :=
  fun j => nonflatMatrixHolonomy (actualCompletedDiskCoefficient n ell hn R k g L u j z) (hSu u j z)

def actualCompletedDiskHolonomyDifferential (u : (BanachConfiguration K n ell hn.ne' R k)) (z : ClosedAtomDisk) :
    (BanachConfiguration K n ell hn.ne' R k) →L[ℝ] (Fin g.arity → Matrix2) :=
  ContinuousLinearMap.pi fun j =>
    (actualSignedEndpointDuhamel (actualCompletedDiskCoefficient n ell hn R k g L u j z) (hSu u j z)).comp ((actualAtomDiskSlice z).comp (L j))

private theorem actualCompletedDiskCoeff_add (u v : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) (z : ClosedAtomDisk) :
    actualCompletedDiskCoefficient n ell hn R k g L (u+v) j z = actualCompletedDiskCoefficient n ell hn R k g L u j z + actualAtomDiskSlice z (L j v) := by
  unfold actualCompletedDiskCoefficient
  rw [map_add,map_add,add_assoc]

private theorem actualCompletedDiskDirectionBound (C₁ : ℝ) (hC : ∀ j, ‖L j‖ ≤ C₁)
    (v : (BanachConfiguration K n ell hn.ne' R k)) (j : Fin g.arity) (z : ClosedAtomDisk) :
    ‖actualAtomDiskSlice z (L j v)‖ ≤ C₁*‖v‖ :=
  (actualAtomDiskSlice_norm_apply_le z _).trans (((L j).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hC j) (norm_nonneg _)))

/-- Pointwise over the genuine closed disk, the same holonomy data has a uniform
native Sobolev global secant and its actual first-order insertion. -/
theorem actualCompletedDiskEndpointUniformEstimates
    (C₁ : ℝ) (hC0 : 0 ≤ C₁) (hC : ∀ j, ‖L j‖ ≤ C₁) (u v : (BanachConfiguration K n ell hn.ne' R k)) (z : ClosedAtomDisk) :
    let h₀ := fun j => (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j : Matrix2)
    let h₁ := fun j => (actualCompletedDiskHolonomy K n ell hn R k g L hSu (u+v) z j : Matrix2)
    let D := actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z
    ‖h₁-h₀‖ ≤ (8*C₁)*‖v‖ ∧ ‖D v‖ ≤ (8*C₁)*‖v‖ ∧
      ‖h₁-h₀-D v‖ ≤ (64*C₁^2)*‖v‖^2 := by
  intro h₀ h₁ D
  have hE (j : Fin g.arity) :
      ‖h₁ j-h₀ j‖ ≤ (8*C₁)*‖v‖ ∧ ‖D v j‖ ≤ (8*C₁)*‖v‖ ∧
        ‖h₁ j-h₀ j-D v j‖ ≤ (64*C₁^2)*‖v‖^2 := by
    let H := actualAtomDiskSlice z (L j v)
    let V := actualCompletedDiskCoefficient n ell hn R k g L u j z
    have he : actualCompletedDiskCoefficient n ell hn R k g L (u+v) j z = V+H := actualCompletedDiskCoeff_add K n ell hn R k g L u v j z
    have hNew : ∀ t, (V+H) t ∈ su2 := by rw [← he]; exact hSu (u+v) j z
    have hV : ∀ t, V t ∈ su2 := hSu u j z
    have hEnd : h₁ j = ((nonflatMatrixHolonomy (V+H) hNew : SU2) : Matrix2) :=
      actualFiberEndpoint_eq_of_coefficient_eq (hSu (u+v) j z) hNew he
    change ‖h₁ j-h₀ j‖ ≤ _ ∧ ‖actualSignedEndpointDuhamel V hV H‖ ≤ _ ∧
      ‖h₁ j-h₀ j-actualSignedEndpointDuhamel V hV H‖ ≤ _
    have hH : ‖H‖ ≤ C₁*‖v‖ := actualCompletedDiskDirectionBound K n ell hn R k g L C₁ hC v j z
    rw [hEnd]
    refine ⟨?_,?_,?_⟩
    · have hOld := actual_native_unitary_holonomy_has_global_coefficient_secants V (V+H) hV hNew
      have hSymm : V-(V+H) = -H := by abel
      rw [hSymm,norm_neg] at hOld
      exact hOld.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hH (show (0:ℝ) ≤ 8 by norm_num))
    · exact (actualSignedDuhamel_norm_apply_le V H hV).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hH (show (0:ℝ) ≤ 8 by norm_num))
    · have hR := the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder V H hV hNew
      refine hR.trans ?_
      calc
        64 * ‖H‖^2 ≤ 64 * (C₁*‖v‖)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg H) hH _) (by norm_num)
        _ = (64*C₁^2)*‖v‖^2 := by ring
  have hPos : 0 ≤ (8*C₁)*‖v‖ := by positivity
  have hQuad : 0 ≤ (64*C₁^2)*‖v‖^2 := by positivity
  refine ⟨(pi_norm_le_iff_of_nonneg hPos).2 (fun j => (hE j).1),
    (pi_norm_le_iff_of_nonneg hPos).2 (fun j => (hE j).2.1),
    (pi_norm_le_iff_of_nonneg hQuad).2 (fun j => (hE j).2.2)⟩

private theorem actualCompletedDiskHolonomy_continuous_fixed_base
    (hBc : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j)) (u : (BanachConfiguration K n ell hn.ne' R k)) :
    Continuous (fun z : ClosedAtomDisk => fun j : Fin g.arity => (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j : Matrix2)) := by
  apply continuous_pi
  intro j
  exact (continuous_eval_const (1 : I)).comp
    (actualCompactTransport_continuous_of_coefficients (actualCompletedDiskCoefficient n ell hn R k g L u j) (fun z => hSu u j z) (hBc u j))

private theorem actualCompletedDiskHolonomyDifferential_continuous_fixed_test
    (hBc : ∀ (u : (BanachConfiguration K n ell hn.ne' R k)) j, Continuous (actualCompletedDiskCoefficient n ell hn R k g L u j)) (u v : (BanachConfiguration K n ell hn.ne' R k)) :
    Continuous (fun z : ClosedAtomDisk => actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z v) := by
  apply continuous_pi
  intro j
  exact actualSignedEndpointDuhamel_continuous_after_test (actualCompletedDiskCoefficient n ell hn R k g L u j) (fun z => actualAtomDiskSlice z (L j v))
    (fun z => hSu u j z) (hBc u j) (actualAtomDiskSlice_continuous_after_fixed_path (L j v))

end ActualDisk


#print axioms actualCompletedDiskEndpointUniformEstimates
#print axioms actualCompletedDiskHolonomy_continuous_fixed_base
#print axioms actualCompletedDiskHolonomyDifferential_continuous_fixed_test

example :
  ∀ (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
      (A₀ : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K),
    let U := BanachConfiguration K n ell hn.ne' A₀ k
    ∀ (L : Fin g.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hSu : ∀ (u : U) i z t, actualCompletedDiskCoefficient n ell hn A₀ k g L u i z t ∈ su2)
      (C₀ : ℝ), 0 ≤ C₀ → (∀ i, ‖L i‖ ≤ C₀) → ∀ (u v : U) (z : ClosedAtomDisk),
        let F := actualCompletedDiskHolonomy K n ell hn A₀ k g L hSu
        let D := actualCompletedDiskHolonomyDifferential K n ell hn A₀ k g L hSu u z
        let X : Fin g.arity → Matrix2 := fun i => F u z i
        let Y : Fin g.arity → Matrix2 := fun i => F (u+v) z i
        ‖Y-X‖ ≤ (8*C₀)*‖v‖ ∧ ‖D v‖ ≤ (8*C₀)*‖v‖ ∧
          ‖Y-X-D v‖ ≤ (64*C₀^2)*‖v‖^2 :=
  actualCompletedDiskEndpointUniformEstimates

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

/-! Scalar integration of the actual signed disk rows. The proof integrates
each applied linear form; it does not require a norm-continuous operator-valued
evaluation map from the disk. This support is consumed only with the proved
native holonomy data from the same completed original Banach model. -/

private def actualDiskZeroTrace (f : ClosedAtomDisk → ℝ) (z : ℂ) : ℝ :=
  if hz : ‖z‖ ≤ 1 then f ⟨z,hz⟩ else 0

open private integrable_of_disk_trace from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualIntegratedFirstVariation

private theorem actualDiskZeroTrace_integrable (f : ClosedAtomDisk → ℝ) (hf : Continuous f) :
    Integrable (actualDiskZeroTrace f) volume := by
  apply integrable_of_disk_trace
  · change Continuous (fun z : ClosedAtomDisk => actualDiskZeroTrace f z.val)
    have hEq : (fun z : ClosedAtomDisk => actualDiskZeroTrace f z.val) = f :=
      funext fun z => dif_pos z.property
    rw [hEq]; exact hf
  · intro z hz
    change ¬ ‖z‖ ≤ 1 at hz
    exact dif_neg hz

def actualSignedDiskRow (rho f : ClosedAtomDisk → ℝ) : ℂ → ℝ :=
  actualDiskZeroTrace (fun z => rho z * f z)

private theorem actualSignedDiskRow_integrable (rho f : ClosedAtomDisk → ℝ)
    (hrho : Continuous rho) (hf : Continuous f) : Integrable (actualSignedDiskRow rho f) volume :=
  actualDiskZeroTrace_integrable _ (hrho.mul hf)

private theorem actualSignedDiskRow_bound (rho f : ClosedAtomDisk → ℝ) (hrho : Continuous rho)
    {M : ℝ} (hM : ∀ z, |f z| ≤ M) :
    ‖∫ z : ℂ, actualSignedDiskRow rho f z‖ ≤
      M * ∫ z : ℂ, actualDiskZeroTrace (fun z => |rho z|) z := by
  have hInt : Integrable (actualDiskZeroTrace (fun z => |rho z|)) volume :=
    actualDiskZeroTrace_integrable _ hrho.abs
  have hAe : ∀ᵐ x : ℂ ∂volume,
      ‖actualSignedDiskRow rho f x‖ ≤ M * actualDiskZeroTrace (fun z => |rho z|) x := by
    apply Filter.Eventually.of_forall
    intro z
    by_cases hz : ‖z‖ ≤ 1
    · let a : ClosedAtomDisk := ⟨z,hz⟩
      change ‖(if h : ‖z‖ ≤ 1 then rho ⟨z,h⟩ * f ⟨z,h⟩ else 0)‖ ≤ _
      simp only [dif_pos hz,actualDiskZeroTrace,Real.norm_eq_abs,abs_mul]
      calc
        |rho a| * |f a| ≤ |rho a| * M := mul_le_mul_of_nonneg_left (hM a) (abs_nonneg _)
        _ = M * |rho a| := mul_comm _ _
    · simp [actualSignedDiskRow,actualDiskZeroTrace,hz]
  exact (MeasureTheory.norm_integral_le_of_norm_le (hInt.const_mul M) hAe).trans_eq
    (MeasureTheory.integral_const_mul _ _)

private theorem actualQuadraticError_gives_fderiv
    {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : U → V) (u : U) (L : U →L[ℝ] V) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ v, ‖f (u+v)-f u-L v‖ ≤ M * ‖v‖^2) :
    HasFDerivAt f L u := by
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  have hc : 0 < ε/(M+1) := div_pos hε (by linarith)
  have hs : ∀ᶠ v : U in 𝓝 0, ‖v‖ < ε/(M+1) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by simpa using hc)
  filter_upwards [hs] with v hv
  have hh : (M+1)*‖v‖ < ε := by
    have hh' := (lt_div_iff₀ (show 0 < M+1 by linarith)).mp hv
    simpa only [mul_comm] using hh'
  have hh' : M*‖v‖ ≤ ε :=
    ((mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith) (norm_nonneg _))).trans hh.le
  calc
    _ ≤ M*‖v‖^2 := h v
    _ = (M*‖v‖)*‖v‖ := by ring
    _ ≤ ε*‖v‖ := mul_le_mul_of_nonneg_right hh' (norm_nonneg _)

/-- Continuous real linear functional built from each applied insertion. -/
private def actualIntegratedSignedDerivative
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (rho : ClosedAtomDisk → ℝ) (hrho : Continuous rho)
    (D : ClosedAtomDisk → U →L[ℝ] ℝ)
    (hTrace : ∀ v : U, Continuous (fun z => D z v))
    (B : ℝ) (hB : 0 ≤ B) (hD : ∀ (v : U) z, |D z v| ≤ B*‖v‖) :
    U →L[ℝ] ℝ :=
  (show U →ₗ[ℝ] ℝ from {
    toFun := fun v => ∫ z : ℂ, actualSignedDiskRow rho (fun a => D a v) z
    map_add' v w := by
      have he : actualSignedDiskRow rho (fun a => D a (v+w)) =
          actualSignedDiskRow rho (fun a => D a v) + actualSignedDiskRow rho (fun a => D a w) := by
        funext z
        by_cases hz : ‖z‖ ≤ 1
        · simp [actualSignedDiskRow,actualDiskZeroTrace,hz,mul_add]
        · simp [actualSignedDiskRow,actualDiskZeroTrace,hz]
      rw [he]
      change (∫ z : ℂ, actualSignedDiskRow rho (fun a => D a v) z +
        actualSignedDiskRow rho (fun a => D a w) z) = _
      exact MeasureTheory.integral_add (actualSignedDiskRow_integrable _ _ hrho (hTrace v))
        (actualSignedDiskRow_integrable _ _ hrho (hTrace w))
    map_smul' c v := by
      have he : actualSignedDiskRow rho (fun a => D a (c • v)) =
          fun z => c * actualSignedDiskRow rho (fun a => D a v) z := by
        funext z
        by_cases hz : ‖z‖ ≤ 1
        · simp [actualSignedDiskRow,actualDiskZeroTrace,hz,smul_eq_mul,mul_left_comm]
        · simp [actualSignedDiskRow,actualDiskZeroTrace,hz]
      rw [he,integral_const_mul]
      rfl
  }).mkContinuous (B * ∫ z : ℂ, actualDiskZeroTrace (fun z => |rho z|) z) fun v => by
    have h := actualSignedDiskRow_bound rho (fun a => D a v) hrho (hD v)
    calc
      _ ≤ (B * ‖v‖) * ∫ z : ℂ, actualDiskZeroTrace (fun z => |rho z|) z := h
      _ = (B * ∫ z : ℂ, actualDiskZeroTrace (fun z => |rho z|) z) * ‖v‖ := by ring

private theorem actualIntegratedSignedDerivative_apply
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (rho : ClosedAtomDisk → ℝ) (hrho : Continuous rho)
    (D : ClosedAtomDisk → U →L[ℝ] ℝ)
    (hTrace : ∀ v : U, Continuous (fun z => D z v))
    (B : ℝ) (hB : 0 ≤ B) (hD : ∀ (v : U) z, |D z v| ≤ B*‖v‖) (v : U) :
    actualIntegratedSignedDerivative rho hrho D hTrace B hB hD v =
      ∫ z : ℂ, actualSignedDiskRow rho (fun a => D a v) z := rfl

/-- Each pointwise matrix‐class derivative is already the actual insertion.
This lemma integrates its uniform error over the genuine signed disk. -/
private theorem actualSignedDisk_integrated_uniform_remainder
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (rho : ClosedAtomDisk → ℝ) (hrho : Continuous rho) (F : U → ClosedAtomDisk → ℝ)
    (hF : ∀ x, Continuous (F x)) (u : U)
    (D : ClosedAtomDisk → U →L[ℝ] ℝ)
    (hTrace : ∀ v : U, Continuous (fun z => D z v))
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hD : ∀ (v : U) z, |D z v| ≤ B*‖v‖)
    (hR : ∀ (v : U) z, |F (u+v) z-F u z-D z v| ≤ M*‖v‖^2) :
    let value := fun x => ∫ z : ℂ, actualSignedDiskRow rho (F x) z
    let L := actualIntegratedSignedDerivative rho hrho D hTrace B hB hD
    HasFDerivAt value L u ∧
      ∀ v, ‖value (u+v)-value u-L v‖ ≤
        (M * ∫ z : ℂ, actualDiskZeroTrace (fun a => |rho a|) z)*‖v‖^2 := by
  let value := fun x => ∫ z : ℂ, actualSignedDiskRow rho (F x) z
  let L := actualIntegratedSignedDerivative rho hrho D hTrace B hB hD
  let mass := ∫ z : ℂ, actualDiskZeroTrace (fun a => |rho a|) z
  have hMass : 0 ≤ mass := by
    apply integral_nonneg
    intro z
    by_cases hz : ‖z‖ ≤ 1 <;> simp [actualDiskZeroTrace,hz]
  have hBound (v : U) : ‖value (u+v)-value u-L v‖ ≤ (M*mass)*‖v‖^2 := by
    have h1 := actualSignedDiskRow_integrable rho (F (u+v)) hrho (hF _)
    have h0 := actualSignedDiskRow_integrable rho (F u) hrho (hF _)
    have hd := actualSignedDiskRow_integrable rho (fun z => D z v) hrho (hTrace v)
    have he : (fun z => actualSignedDiskRow rho (F (u+v)) z-actualSignedDiskRow rho (F u) z-
          actualSignedDiskRow rho (fun a => D a v) z) =
        actualSignedDiskRow rho (fun a => F (u+v) a-F u a-D a v) := by
      funext z
      by_cases hz : ‖z‖ ≤ 1 <;> simp [actualSignedDiskRow,actualDiskZeroTrace,hz,mul_sub]
    change ‖(∫ z : ℂ, actualSignedDiskRow rho (F (u+v)) z) -
      (∫ z : ℂ, actualSignedDiskRow rho (F u) z) - L v‖ ≤ _
    have h10 : Integrable (fun z : ℂ => actualSignedDiskRow rho (F (u+v)) z -
        actualSignedDiskRow rho (F u) z) volume := h1.sub h0
    rw [show L v = _ from actualIntegratedSignedDerivative_apply rho hrho D hTrace B hB hD v,
      ← integral_sub h1 h0, ← integral_sub h10 hd, he]
    calc
      _ ≤ (M*‖v‖^2)*mass := actualSignedDiskRow_bound rho _ hrho (hR v)
      _ = _ := by ring
  exact ⟨actualQuadraticError_gives_fderiv value u L (M*mass) (mul_nonneg hM hMass) hBound,hBound⟩


/-! Uniform quadratic estimate for the actual ambient real class function
on the convex unit matrix ball; the atom uses its actual signed restrictions. -/
private theorem actualSmoothScalar_has_uniform_closed_unit_ball_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧
      (∀ x ∈ Metric.closedBall (0 : E) 1, ‖fderiv ℝ f x‖ ≤ C) ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ y ∈ Metric.closedBall (0 : E) 1,
        ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ K * ‖y-x‖^2 := by
  let B := Metric.closedBall (0 : E) 1
  have hB : IsCompact B := isCompact_closedBall _ _
  have hBne : B.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  let g := fderiv ℝ f
  have hg : ContDiff ℝ ∞ g := hf.fderiv_right (by simp)
  obtain ⟨x₀,hx₀,h1⟩ := hB.exists_isMaxOn hBne (hf.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨x₁,hx₁,h2⟩ := hB.exists_isMaxOn hBne (hg.continuous_fderiv (by simp)).norm.continuousOn
  let C := ‖g x₀‖
  let K := ‖fderiv ℝ g x₁‖
  have hLip (x y : E) (hx : x ∈ B) (hy : y ∈ B) :
      ‖g y - g x‖ ≤ K * ‖y-x‖ :=
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ => (hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => h2 hx) (convex_closedBall _ _) hx hy
  have hC0 : 0 ≤ C := show 0 ≤ ‖g x₀‖ from norm_nonneg _
  have hK0 : 0 ≤ K := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ g x₁)
  refine ⟨C,K,hC0,hK0,fun x hx => h1 hx,?_⟩
  intro x hx y hy
  let H := B ∩ Metric.closedBall x ‖y-x‖
  let c : E →L[ℝ] ℝ := g x
  let Q : E → ℝ := fun z => f z - c z
  have hxH : x ∈ H := ⟨hx,Metric.mem_closedBall_self (norm_nonneg _)⟩
  have hyH : y ∈ H := ⟨hy,by simp [Metric.mem_closedBall,dist_eq_norm]⟩
  have hQ (v : E) (hv : v ∈ H) : HasFDerivWithinAt Q (g v-c) H v :=
    ((hf.differentiable (by simp) v).hasFDerivAt.sub c.hasFDerivAt).hasFDerivWithinAt
  have hBound (v : E) (hv : v ∈ H) : ‖g v-c‖ ≤ K * ‖y-x‖ := by
    have hnorm : ‖v-x‖ ≤ ‖y-x‖ := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hv.2
    exact (hLip x v hx hv.1).trans (mul_le_mul_of_nonneg_left hnorm hK0)
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hQ hBound ((convex_closedBall _ _).inter (convex_closedBall _ _)) hxH hyH
  have hQsub : f y-f x-g x (y-x) = Q y-Q x := by
    change f y - f x - c (y-x) = (f y-c y) - (f x-c x)
    rw [map_sub]
    abel
  change ‖f y-f x-g x (y-x)‖ ≤ _
  rw [hQsub]
  simpa only [sq, mul_assoc] using h


#print axioms actualSmoothScalar_has_uniform_closed_unit_ball_quadratic
#print axioms actualSignedDisk_integrated_uniform_remainder

example :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (f : E → ℝ), ContDiff ℝ ∞ f →
    ∃ J K : ℝ, 0 ≤ J ∧ 0 ≤ K ∧
      (∀ x ∈ Metric.closedBall (0 : E) 1, ‖fderiv ℝ f x‖ ≤ J) ∧
      ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ y ∈ Metric.closedBall (0 : E) 1,
        ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ K * ‖y-x‖^2 :=
  actualSmoothScalar_has_uniform_closed_unit_ball_quadratic

example :
  ∀ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (rho : ClosedAtomDisk → ℝ) (hrho : Continuous rho) (F : U → ClosedAtomDisk → ℝ)
    (hF : ∀ x, Continuous (F x)) (u : U)
    (D : ClosedAtomDisk → U →L[ℝ] ℝ) (hTrace : ∀ v : U, Continuous (fun z => D z v))
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hD : ∀ (v : U) z, |D z v| ≤ B * ‖v‖)
    (hR : ∀ (v : U) z, |F (u+v) z - F u z - D z v| ≤ M * ‖v‖^2),
    let f := fun x => ∫ z : ℂ, actualSignedDiskRow rho (F x) z
    let L := actualIntegratedSignedDerivative rho hrho D hTrace B hB hD
    HasFDerivAt f L u ∧ ∀ v, ‖f (u+v)-f u-L v‖ ≤
      (M * ∫ z : ℂ, actualDiskZeroTrace (fun a => |rho a|) z) * ‖v‖^2 :=
  actualSignedDisk_integrated_uniform_remainder

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

open KnotHolonomy.ProofExecution20261113.OriginalIntrinsicClassFunctionsHaveTheirActualAmbientRealization

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

/-- The signed Duhamel insertion and the already-published chronological
subdivision derivative act on exactly the same completed native path. -/
theorem actualCompletedDiskEndpoint_matches_original_subdivision_first_variation
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K)
    (L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ]
      C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j z t,
      actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (u : BanachConfiguration K n ell hn.ne' R k) (i : Fin g.arity) (z : ClosedAtomDisk) :
    let X := actualCompletedDiskCoefficient n ell hn R k g L u i z
    let A := (actualAtomDiskSlice z).comp (L i)
    ∃ m : ℕ, 0 < (m : ℝ) ∧
      |1 / (m : ℝ)| * ‖matrixMultiplicationPath X‖ < 1 ∧
      (actualSignedEndpointDuhamel X (hSu u i z)).comp A =
        (subdivisionEndpointDerivative (1 / (m : ℝ)) (matrixMultiplicationPath X) m).comp
          (matrixMultiplicationPathCLM.comp A) := by
  intro X A
  let U := BanachConfiguration K n ell hn.ne' R k
  let coef : U → MatrixTimePath :=
    fun w => actualCompletedDiskCoefficient n ell hn R k g L w i z
  let F : U → Matrix2 := fun w => nonflatMatrixHolonomy (coef w) (hSu w i z)
  have hc : HasFDerivAt coef A u := by
    apply actualQuadraticError_gives_fderiv coef u A 0 (le_refl (0 : ℝ))
    intro v
    have hSum : coef (u+v) = coef u + A v :=
      actualCompletedDiskCoeff_add K n ell hn R k g L u v i z
    have hZero : coef (u+v) - coef u - A v = 0 := by
      rw [hSum]
      abel
    have hnZero : ‖coef (u+v) - coef u - A v‖ = 0 :=
      (congrArg (fun f : MatrixTimePath => ‖f‖) hZero).trans (norm_zero : ‖(0 : MatrixTimePath)‖ = 0)
    have hUpper : (0 : ℝ) ≤ 0 * ‖v‖^2 := by simp only [zero_mul,le_refl]
    exact hnZero.le.trans hUpper
  obtain ⟨m,hm,hSmall⟩ := exists_holonomy_subdivision (matrixMultiplicationPath X)
  have hStep : 0 < 1 / (m : ℝ) := one_div_pos.mpr hm
  have hEnd : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm.ne']
  have hOld : HasFDerivAt F ((subdivisionEndpointDerivative (1 / (m : ℝ))
      (matrixMultiplicationPath X) m).comp (matrixMultiplicationPathCLM.comp A)) u :=
    nonflatMatrixHolonomy_hasFDerivAt coef (fun w => hSu w i z) hc hStep hSmall m hEnd
  let D := (actualSignedEndpointDuhamel X (hSu u i z)).comp A
  have hNew : HasFDerivAt F D u := by
    apply actualQuadraticError_gives_fderiv _ _ _ (64*‖A‖^2) (by positivity)
    intro v
    have hh : coef (u+v) = X + A v :=
      actualCompletedDiskCoeff_add K n ell hn R k g L u v i z
    have hXV : ∀ t, (X+A v) t ∈ su2 := by rw [← hh]; exact hSu (u+v) i z
    have h_eq : F (u+v) = ((nonflatMatrixHolonomy (X+A v) hXV : SU2) : Matrix2) :=
      actualFiberEndpoint_eq_of_coefficient_eq (hSu (u+v) i z) hXV hh
    change ‖F (u+v) - ((nonflatMatrixHolonomy X (hSu u i z) : SU2) : Matrix2)
      - actualSignedEndpointDuhamel X (hSu u i z) (A v)‖ ≤ _
    rw [h_eq]
    refine (the_actual_native_unitary_endpoint_has_its_signed_quadratic_duhamel_remainder
      X (A v) (hSu u i z) hXV).trans ?_
    calc
      _ ≤ 64 * (‖A‖*‖v‖)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) _) (by norm_num)
      _ = _ := by ring
  exact ⟨m,hm,hSmall,hNew.unique hOld⟩


/-- Intrinsic on the completed original Banach carrier, still using the same
signed disk density and actual SU(2) nonflat holonomies. -/
def actualCompletedIntrinsicValue
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K)
    (L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j z t,
      actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (F : AmbientClassFunction g.arity)
    (u : BanachConfiguration K n ell hn.ne' R k) : ℝ :=
  ∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
    (fun a => F.scalar (fun j => (actualCompletedDiskHolonomy K n ell hn R k g L hSu u a j : Matrix2))) z

/-- The actual class derivative composed with the chronological Duhamel insertion. -/
def actualCompletedIntrinsicDerivativeRow
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K)
    (L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j z t,
      actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (F : AmbientClassFunction g.arity)
    (u : BanachConfiguration K n ell hn.ne' R k) (z : ClosedAtomDisk) :
    BanachConfiguration K n ell hn.ne' R k →L[ℝ] ℝ :=
  (fderiv ℝ F.scalar (fun j =>
      (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j : Matrix2))).comp
    (actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu u z)

private theorem actualCompletedIntrinsicValue_core_render
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ)) (R : SmoothConnection K)
    (k : ℕ) (g : IntrinsicGenerator K)
    (L : Fin g.arity → BanachConfiguration K n ell hn.ne' R k →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
    (hSu : ∀ (u : BanachConfiguration K n ell hn.ne' R k) j z t,
      actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
    (F : AmbientClassFunction g.arity)
    (hAgree : ∀ x : Fin g.arity → SU2,
      F.scalar (fun j => (x j : Matrix2)) = g.class_function.scalar x)
    (hCore : ∀ (a : Core K n ell hn.ne' R k) i z,
      actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) i z =
        actualOriginalDiskCurve K g (coreConnection R a.val) i z)
    (a : Core K n ell hn.ne' R k) :
    actualCompletedIntrinsicValue K n ell hn R k g L hSu F (coreToBanach K n ell hn.ne' R k a) =
      intrinsicValue g (coreConnection R a.val) := by
  unfold actualCompletedIntrinsicValue intrinsicValue
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : ‖z‖ ≤ 1
  · let d : ClosedAtomDisk := ⟨z,hz⟩
    simp only [actualSignedDiskRow,actualDiskZeroTrace,intrinsicIntegrand,dite_eq_left hz]
    have ht : actualCompletedDiskHolonomy K n ell hn R k g L hSu
        (coreToBanach K n ell hn.ne' R k a) d =
          intrinsicHolonomyTuple g (coreConnection R a.val) z hz := by
      funext i
      apply Subtype.ext
      let A := coreConnection R a.val
      let C := actualOriginalDiskCurve K g A i d
      have hC (t : I) : C t ∈ su2 := by
        simpa only [C,actualOriginalDiskCurve,curveCoefficientPath_apply,d] using
          A.property.1 (g.tori.curve i z t.val)
            (KnotHolonomy.Dots.Development.GaugeGeometry.realCurveTangent (𝓡 3) (g.tori.curve i z) t.val)
      have hOld : intrinsicHolonomyTuple g A z hz i = nonflatMatrixHolonomy C hC := by
        unfold intrinsicHolonomyTuple curveHolonomy C actualOriginalDiskCurve <;> rfl
      change ((nonflatMatrixHolonomy
        (actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) i d)
        (hSu (coreToBanach K n ell hn.ne' R k a) i d) : SU2) : Matrix2) =
        ((intrinsicHolonomyTuple g A z hz i : SU2) : Matrix2)
      rw [hOld]
      exact actualFiberEndpoint_eq_of_coefficient_eq (hSu _ _ _) hC (hCore a i d)
    rw [show (⟨z,hz⟩ : ClosedAtomDisk) = d from rfl,ht,hAgree]
  · simp [actualSignedDiskRow,actualDiskZeroTrace,intrinsicIntegrand,hz]

/-- The original single signed disk atom on the actual completed native carrier:
an actual Fréchet derivative and a uniform second-order remainder. -/
theorem the_original_completed_signed_disk_atom_has_its_actual_unweighted_derivative
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k) (g : IntrinsicGenerator K) :
    let U := BanachConfiguration K n ell hn.ne' R k
    ∃ (L : Fin g.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hSu : ∀ (u : U) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
      (F : AmbientClassFunction g.arity) (D : U → U →L[ℝ] ℝ) (M : ℝ),
      let value := actualCompletedIntrinsicValue K n ell hn R k g L hSu F
      0 ≤ M ∧
      (∀ (a : Core K n ell hn.ne' R k) j z,
        actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) j z =
          actualOriginalDiskCurve K g (coreConnection R a.val) j z) ∧
      (∀ (v : U) j z t, actualAtomDiskSlice z (L j v) t ∈ su2) ∧
      (∀ X : Fin g.arity → SU2, F.scalar (fun j => (X j : Matrix2)) = g.class_function.scalar X) ∧
      (∀ a : Core K n ell hn.ne' R k,
        value (coreToBanach K n ell hn.ne' R k a) = intrinsicValue g (coreConnection R a.val)) ∧
      (∀ u, HasFDerivAt value (D u) u) ∧
      (∀ u v,
        D u v = ∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
          (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k g L hSu F u a v) z) ∧
      ∀ u v, ‖value (u+v) - value u - D u v‖ ≤ M * ‖v‖^2 := by
  classical
  let U := BanachConfiguration K n ell hn.ne' R k
  obtain ⟨L,C₁,hC,hL,hSu,hDir,hBcont,hCore⟩ :=
    the_actual_completed_boundary_disk_has_its_affine_su2_coefficient_paths K n ell hn R k hk g
  obtain ⟨F,hAgree,_⟩ :=
    (the_same_original_intrinsic_class_functions_have_their_actual_ambient_realization
      g.arity g.class_function.scalar).mp ⟨g.class_function.smooth,g.class_function.invariant⟩
  obtain ⟨J,T,hJ,hT,hDf,hTaylor⟩ :=
    actualSmoothScalar_has_uniform_closed_unit_ball_quadratic F.scalar F.smooth
  obtain ⟨_,hDensity,_⟩ :=
    the_same_original_boundary_intrinsic_generator_has_its_actual_joint_coefficient_paths K g
  let rho : ClosedAtomDisk → ℝ := fun a => g.disk_density.density a.val
  let H : U → ClosedAtomDisk → (Fin g.arity → Matrix2) :=
    fun u z j => (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j : Matrix2)
  let E : U → ClosedAtomDisk → U →L[ℝ] (Fin g.arity → Matrix2) :=
    actualCompletedDiskHolonomyDifferential K n ell hn R k g L hSu
  let Φ : U → ClosedAtomDisk → ℝ := fun u z => F.scalar (H u z)
  let G := actualCompletedIntrinsicDerivativeRow K n ell hn R k g L hSu F
  have hH (u : U) : Continuous (H u) :=
    actualCompletedDiskHolonomy_continuous_fixed_base K n ell hn R k g L hSu hBcont u
  have hE (u v : U) : Continuous (fun z => E u z v) :=
    actualCompletedDiskHolonomyDifferential_continuous_fixed_test
      K n ell hn R k g L hSu hBcont u v
  have hΦ (u : U) : Continuous (Φ u) := F.smooth.continuous.comp (hH u)
  have hG (u v : U) : Continuous (fun z => G u z v) :=
    ((F.smooth.continuous_fderiv (by simp)).comp (hH u)).clm_apply (hE u v)
  have hBall (u : U) (z : ClosedAtomDisk) : H u z ∈ Metric.closedBall (0 : Fin g.arity → Matrix2) 1 := by
    change dist (H u z) 0 ≤ 1
    rw [dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
      actual_su2_norm_le_one (actualCompletedDiskHolonomy K n ell hn R k g L hSu u z j)
  let K₁ := J*(8*C₁)
  let K₂ := T*(8*C₁)^2 + J*(64*C₁^2)
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp [K₂]; positivity
  have hGD (u v : U) (z : ClosedAtomDisk) : |G u z v| ≤ K₁*‖v‖ := by
    obtain ⟨_,hE₂,_⟩ := actualCompletedDiskEndpointUniformEstimates K n ell hn R k g L hSu C₁ hC hL u v z
    change |fderiv ℝ F.scalar (H u z) (E u z v)| ≤ _
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ F.scalar (H u z)‖ * ‖E u z v‖ :=
        (fderiv ℝ F.scalar (H u z)).le_opNorm _
      _ ≤ J*((8*C₁)*‖v‖) := mul_le_mul (hDf _ (hBall u z)) hE₂ (norm_nonneg _) hJ
      _ = _ := by simp [K₁,mul_assoc]
  have hR (u v : U) (z : ClosedAtomDisk) :
      |Φ (u+v) z - Φ u z - G u z v| ≤ K₂*‖v‖^2 := by
    let A := H u z
    let Y := H (u+v) z
    let L₀ := fderiv ℝ F.scalar A
    let W := E u z v
    obtain ⟨hΔ,_,hR⟩ := actualCompletedDiskEndpointUniformEstimates
      K n ell hn R k g L hSu C₁ hC hL u v z
    change ‖Y-A‖ ≤ (8*C₁)*‖v‖ at hΔ
    change ‖Y-A-W‖ ≤ (64*C₁^2)*‖v‖^2 at hR
    change |F.scalar Y-F.scalar A-L₀ W| ≤ _
    rw [← Real.norm_eq_abs]
    have he : F.scalar Y-F.scalar A-L₀ W =
        (F.scalar Y-F.scalar A-L₀ (Y-A)) + L₀ (Y-A-W) := by
      rw [L₀.map_sub (Y-A) W]; abel
    rw [he]
    calc
      _ ≤ ‖F.scalar Y-F.scalar A-L₀ (Y-A)‖ + ‖L₀ (Y-A-W)‖ := norm_add_le _ _
      _ ≤ T*‖Y-A‖^2 + J*‖Y-A-W‖ := add_le_add
        (hTaylor A (hBall u z) Y (hBall (u+v) z))
        ((L₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hDf A (hBall u z)) (norm_nonneg _)))
      _ ≤ T*((8*C₁)*‖v‖)^2 + J*((64*C₁^2)*‖v‖^2) := add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΔ _) hT)
        (mul_le_mul_of_nonneg_left hR hJ)
      _ = K₂*‖v‖^2 := by dsimp [K₂]; ring
  let D : U → U →L[ℝ] ℝ := fun u =>
    actualIntegratedSignedDerivative rho hDensity (G u) (hG u) K₁ hK₁ (hGD u)
  let mass := ∫ z : ℂ, actualDiskZeroTrace (fun a => |rho a|) z
  have hm : 0 ≤ mass := by
    apply integral_nonneg
    intro z
    by_cases hz : ‖z‖ ≤ 1 <;> simp [actualDiskZeroTrace,hz]
  refine ⟨L,hSu,F,D,K₂*mass,mul_nonneg hK₂ hm,hCore,hDir,hAgree,?_,?_,?_,?_⟩
  · exact actualCompletedIntrinsicValue_core_render K n ell hn R k g L hSu F hAgree hCore
  · intro u
    exact (actualSignedDisk_integrated_uniform_remainder rho hDensity Φ hΦ u (G u) (hG u)
      K₁ K₂ hK₁ hK₂ (hGD u) (hR u)).1
  · intro u v
    exact actualIntegratedSignedDerivative_apply rho hDensity (G u) (hG u) K₁ hK₁ (hGD u) v
  · intro u v
    exact (actualSignedDisk_integrated_uniform_remainder rho hDensity Φ hΦ u (G u) (hG u)
      K₁ K₂ hK₁ hK₂ (hGD u) (hR u)).2 v

#print axioms actualCompletedDiskEndpoint_matches_original_subdivision_first_variation
#print axioms the_original_completed_signed_disk_atom_has_its_actual_unweighted_derivative

example :
  ∀ (K : Representative) (n ℓ : ℕ) (hn : 0 < (n : ℝ))
      (A : SmoothConnection K) (m : ℕ), 3 ≤ m → ∀ (g : IntrinsicGenerator K),
    let U := BanachConfiguration K n ℓ hn.ne' A m
    ∃ (L : Fin g.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hPath : ∀ (u : U) j z t,
        actualCompletedDiskCoefficient n ℓ hn A m g L u j z t ∈ su2)
      (F : AmbientClassFunction g.arity) (R : U → U →L[ℝ] ℝ) (M : ℝ),
      let f := actualCompletedIntrinsicValue K n ℓ hn A m g L hPath F
      0 ≤ M ∧
      (∀ (a : Core K n ℓ hn.ne' A m) j z,
        actualCompletedDiskCoefficient n ℓ hn A m g L
          (coreToBanach K n ℓ hn.ne' A m a) j z =
            actualOriginalDiskCurve K g (coreConnection A a.val) j z) ∧
      (∀ (v : U) j z t, actualAtomDiskSlice z (L j v) t ∈ su2) ∧
      (∀ X : Fin g.arity → SU2, F.scalar (fun j => (X j : Matrix2)) = g.class_function.scalar X) ∧
      (∀ a : Core K n ℓ hn.ne' A m,
        f (coreToBanach K n ℓ hn.ne' A m a) = intrinsicValue g (coreConnection A a.val)) ∧
      (∀ u, HasFDerivAt f (R u) u) ∧
      (∀ u v, R u v = ∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
        (fun a => actualCompletedIntrinsicDerivativeRow K n ℓ hn A m g L hPath F u a v) z) ∧
      ∀ u v, ‖f (u+v)-f u-R u v‖ ≤ M * ‖v‖^2 :=
  the_original_completed_signed_disk_atom_has_its_actual_unweighted_derivative

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryGlobalSobolevPerturbationExtension

namespace KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative

private theorem actual_weighted_series_of_one_signed_coordinate
    {K : Representative} (Q : WeightedFamily K) (i : ℕ) (s : ℝ) (A : SmoothConnection K) :
    seriesValue Q (lp.single 1 i s) A =
      (s / Q.weight i) * intrinsicValue (Q.generator i) A := by
  unfold seriesValue
  rw [tsum_eq_single i]
  · simp only [seriesTerm,coefficient,lp.single_apply_self]
  · intro j hj
    simp only [seriesTerm,coefficient,lp.single_apply_ne _ _ _ hj,zero_div,zero_mul]

/-- The true normalized signed coordinate on the unique original B2843 Banach
realization, not a substitute function on the native Hilbert or jet space. -/
theorem the_original_completed_boundary_signed_atom_has_its_actual_frechet_derivative
    (K : Representative) (n ell : ℕ) (hn : 0 < (n : ℝ))
    (R : SmoothConnection K) (k : ℕ) (hk : 3 ≤ k)
    (Q : WeightedFamily K) (hBasic : ∀ i, IntrinsicGeneratorBasicGoal (Q.generator i))
    (hBound : ∀ i A, |intrinsicValue (Q.generator i) A| ≤ Q.weight i)
    (i : ℕ) (sAtom : ℝ) (hsAtom : sAtom ≠ 0) :
    let U := BanachConfiguration K n ell hn.ne' R k
    let p : Perturbation := lp.single 1 i sAtom
    let g := Q.generator i
    p ≠ 0 ∧
    ∃ (hB : BanachPerturbationExtensionGoal K n ell hn.ne' R k Q)
      (L : Fin g.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hSu : ∀ (u : U) j z t, actualCompletedDiskCoefficient n ell hn R k g L u j z t ∈ su2)
      (F : AmbientClassFunction g.arity) (D : U → U →L[ℝ] ℝ) (M : ℝ),
      let value := banachPerturbationValue K n ell hn.ne' R k Q hB p
      0 ≤ M ∧
      (∀ (a : Core K n ell hn.ne' R k) j z,
        actualCompletedDiskCoefficient n ell hn R k g L (coreToBanach K n ell hn.ne' R k a) j z =
          actualOriginalDiskCurve K g (coreConnection R a.val) j z) ∧
      (∀ (v : U) j z t, actualAtomDiskSlice z (L j v) t ∈ su2) ∧
      (∀ X : Fin g.arity → SU2, F.scalar (fun j => (X j : Matrix2)) = g.class_function.scalar X) ∧
      (∀ u, value u =
        (sAtom / Q.weight i) * actualCompletedIntrinsicValue K n ell hn R k g L hSu F u) ∧
      (∀ u, HasFDerivAt value (D u) u) ∧
      (∀ u v, D u v = (sAtom / Q.weight i) *
        (∫ z : ℂ, actualSignedDiskRow (fun a => g.disk_density.density a.val)
          (fun a => actualCompletedIntrinsicDerivativeRow K n ell hn R k g L hSu F u a v) z)) ∧
      ∀ u v, ‖value (u+v)-value u-D u v‖ ≤ M * ‖v‖^2 := by
  classical
  let U := BanachConfiguration K n ell hn.ne' R k
  let p : Perturbation := lp.single 1 i sAtom
  let g := Q.generator i
  let c := sAtom / Q.weight i
  have hp : p ≠ 0 := by
    intro E
    have h := congrArg (fun x : Perturbation => x i) E
    exact hsAtom (by simpa [p,lp.single_apply_self] using h)
  have hM := the_original_boundary_sobolev_completion_is_its_actual_banach_model K n ell hn.ne' R k
  obtain ⟨_,hB,_⟩ :=
    the_same_fixed_actual_weighted_family_has_both_native_continuous_realizations
      K n ell hn R k hk hM Q hBasic hBound
  obtain ⟨L,hSu,F,D,M,hM0,hPathCore,hDir,hClass,hCore,hFder,hD,hErr⟩ :=
    the_original_completed_signed_disk_atom_has_its_actual_unweighted_derivative K n ell hn R k hk g
  let f := actualCompletedIntrinsicValue K n ell hn R k g L hSu F
  let b := banachPerturbationValue K n ell hn.ne' R k Q hB p
  have hsame : (fun u : U => c*f u) = b := by
    have hContinuous : Continuous f :=
      continuous_iff_continuousAt.2 fun u => (hFder u).continuousAt
    have hCond : Continuous (fun u : U => c*f u) ∧ ∀ a : Core K n ell hn.ne' R k,
        c*f (coreToBanach K n ell hn.ne' R k a) = coreValue K n ell hn.ne' R k Q p a := by
      refine ⟨continuous_const.mul hContinuous,?_⟩
      intro a
      have ha := actual_weighted_series_of_one_signed_coordinate Q i sAtom (coreConnection R a.val)
      change c * actualCompletedIntrinsicValue K n ell hn R k g L hSu F
        (coreToBanach K n ell hn.ne' R k a) = coreValue K n ell hn.ne' R k Q p a
      rw [hCore a]
      exact ha.symm
    have hBdata : Continuous b ∧ ∀ a : Core K n ell hn.ne' R k,
        b (coreToBanach K n ell hn.ne' R k a) = coreValue K n ell hn.ne' R k Q p a :=
      ⟨(Classical.choose_spec (hB p).exists).1,
        fun a => banachPerturbationValue_core K n ell hn.ne' R k Q hB p a⟩
    exact (hB p).unique hCond hBdata
  let D' : U → U →L[ℝ] ℝ := fun u => c • D u
  have hWeightedRem (u v : U) : ‖b (u+v) - b u - D' u v‖ ≤ (|c| * M)*‖v‖^2 := by
    rw [← hsame]
    have he : c*f (u+v)-c*f u-D' u v = c*(f (u+v)-f u-D u v) := by
      change c*f (u+v)-c*f u-c*D u v = _
      ring
    calc
      _ = ‖c*(f (u+v)-f u-D u v)‖ := congrArg norm he
      _ = |c| * ‖f (u+v)-f u-D u v‖ := by rw [norm_mul, Real.norm_eq_abs c]
      _ ≤ |c| * (M*‖v‖^2) := mul_le_mul_of_nonneg_left (hErr u v) (abs_nonneg _)
      _ = _ := by ring

  refine ⟨hp,hB,L,hSu,F,D',|c| * M,mul_nonneg (abs_nonneg _) hM0,hPathCore,hDir,hClass,?_,?_,?_,hWeightedRem⟩
  · intro u
    exact (congrFun hsame u).symm
  · intro u
    exact actualQuadraticError_gives_fderiv b u (D' u) (|c| * M)
      (mul_nonneg (abs_nonneg _) hM0) (hWeightedRem u)
  · intro u v
    change c * D u v = _
    rw [hD u v]

#print axioms the_original_completed_boundary_signed_atom_has_its_actual_frechet_derivative

example :
  ∀ (K : Representative) (n ℓ : ℕ) (hn : 0 < (n : ℝ))
      (A₀ : SmoothConnection K) (m : ℕ), 3 ≤ m →
    ∀ (Q : WeightedFamily K),
      (∀ j, IntrinsicGeneratorBasicGoal (Q.generator j)) →
      (∀ j A, |intrinsicValue (Q.generator j) A| ≤ Q.weight j) →
      ∀ (i : ℕ) (s : ℝ), s ≠ 0 →
        let U := BanachConfiguration K n ℓ hn.ne' A₀ m
        let p : Perturbation := lp.single 1 i s
        let atom := Q.generator i
        p ≠ 0 ∧
        ∃ (H : BanachPerturbationExtensionGoal K n ℓ hn.ne' A₀ m Q)
          (L : Fin atom.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
          (hPath : ∀ (u : U) j z t,
            actualCompletedDiskCoefficient n ℓ hn A₀ m atom L u j z t ∈ su2)
          (F : AmbientClassFunction atom.arity) (R : U → U →L[ℝ] ℝ) (M : ℝ),
          let f := banachPerturbationValue K n ℓ hn.ne' A₀ m Q H p
          0 ≤ M ∧
          (∀ (a : Core K n ℓ hn.ne' A₀ m) j z,
             actualCompletedDiskCoefficient n ℓ hn A₀ m atom L
               (coreToBanach K n ℓ hn.ne' A₀ m a) j z =
                 actualOriginalDiskCurve K atom (coreConnection A₀ a.val) j z) ∧
          (∀ (v : U) j z t, actualAtomDiskSlice z (L j v) t ∈ su2) ∧
          (∀ X : Fin atom.arity → SU2,
            F.scalar (fun j => (X j : Matrix2)) = atom.class_function.scalar X) ∧
          (∀ u, f u = (s / Q.weight i) *
            actualCompletedIntrinsicValue K n ℓ hn A₀ m atom L hPath F u) ∧
          (∀ u, HasFDerivAt f (R u) u) ∧
          (∀ u v, R u v = (s / Q.weight i) *
            (∫ z : ℂ, actualSignedDiskRow (fun a => atom.disk_density.density a.val)
              (fun a => actualCompletedIntrinsicDerivativeRow K n ℓ hn A₀ m atom L hPath F u a v) z)) ∧
          ∀ u v, ‖f (u+v)-f u-R u v‖ ≤ M * ‖v‖^2 :=
  the_original_completed_boundary_signed_atom_has_its_actual_frechet_derivative

example :
  ∀ (K : Representative) (n ℓ : ℕ) (hn : 0 < (n : ℝ))
      (A₀ : SmoothConnection K) (k : ℕ) (g : IntrinsicGenerator K),
    let U := BanachConfiguration K n ℓ hn.ne' A₀ k
    ∀ (S : Fin g.arity → U →L[ℝ] C(ClosedAtomDisk × I, Matrix2))
      (hS : ∀ (y : U) j z t, actualCompletedDiskCoefficient n ℓ hn A₀ k g S y j z t ∈ su2)
      (u : U) (j : Fin g.arity) (z : ClosedAtomDisk),
      let B := actualCompletedDiskCoefficient n ℓ hn A₀ k g S u j z
      let L := (actualAtomDiskSlice z).comp (S j)
      ∃ q : ℕ, 0 < (q : ℝ) ∧ |1 / (q : ℝ)| * ‖matrixMultiplicationPath B‖ < 1 ∧
        (actualSignedEndpointDuhamel B (hS u j z)).comp L =
          (subdivisionEndpointDerivative (1 / (q : ℝ)) (matrixMultiplicationPath B) q).comp
            (matrixMultiplicationPathCLM.comp L) :=
  actualCompletedDiskEndpoint_matches_original_subdivision_first_variation

end KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedHolonomyAtomHasItsActualBanachDerivative
