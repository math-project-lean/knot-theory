import KnotHolonomy.Dots.Development.HolonomyPerturbation.SmoothVariation

/-! Actual ordered second variation of the existing signed matrix Volterra
solution, and of its literal chronological product. -/
noncomputable section
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set Filter Function Topology unitInterval KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.FlatCorrespondence KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

namespace KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion

/-- Exactly the inverse in the original small Volterra solution. -/
def trueVolterraResolvent (C : MatrixCoefficientPath) : MatrixTimePath →L[ℝ] MatrixTimePath :=
  Ring.inverse (1 - matrixVolterra C)

private theorem solve_true_volterra (C : MatrixCoefficientPath) (hC : ‖C‖ < 1)
    {u v : MatrixTimePath} (h : (1 - matrixVolterra C) u = v) :
    u = trueVolterraResolvent C v := by
  have hinv := Ring.inverse_mul_cancel (1 - matrixVolterra C) (matrixVolterra_one_sub_isUnit C hC)
  calc
    u = (trueVolterraResolvent C * (1 - matrixVolterra C)) u := by
      rw [trueVolterraResolvent, hinv] <;> rfl
    _ = trueVolterraResolvent C v := by
      change trueVolterraResolvent C ((1 - matrixVolterra C) u) = _
      rw [h]

theorem actual_small_volterra_first_variation_is_one_insertion :
  ∀ (C : MatrixCoefficientPath), ‖C‖ < 1 → ∀ (H : MatrixCoefficientPath),
    fderiv ℝ matrixVolterraSolution C H =
      trueVolterraResolvent C (matrixVolterra H (matrixVolterraSolution C)) := by
  intro C hC H
  exact solve_true_volterra C hC (matrixVolterraSolution_derivative_equation C hC H)

/-- The two ordered resolvent insertions, with the original sign built into V. -/
def volterraDoubleInsertion (C H K : MatrixCoefficientPath) : MatrixTimePath :=
  let R := trueVolterraResolvent C
  let U := matrixVolterraSolution C
  R (matrixVolterra H (R (matrixVolterra K U))) +
    R (matrixVolterra K (R (matrixVolterra H U)))

theorem actual_small_volterra_second_variation_is_both_ordered_insertions :
  ∀ (C : MatrixCoefficientPath), ‖C‖ < 1 → ∀ (H : MatrixCoefficientPath),
    ∃ J : MatrixCoefficientPath →L[ℝ] MatrixTimePath,
      HasFDerivAt (fun D => fderiv ℝ matrixVolterraSolution D H) J C ∧
      ∀ K : MatrixCoefficientPath, J K = volterraDoubleInsertion C H K := by
  intro C hC H
  let U := matrixVolterraSolution
  let S : MatrixCoefficientPath → MatrixTimePath := fun D => fderiv ℝ U D H
  have hSmooth := smallVolterraSolution_contDiffAt C hC
  have hS : DifferentiableAt ℝ S C :=
    ((hSmooth.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hv : HasFDerivAt (fun D : MatrixCoefficientPath =>
      (1 : MatrixTimePath →L[ℝ] MatrixTimePath) - matrixVolterra D) (-matrixVolterra) C :=
    by
      have hv0 : HasFDerivAt (fun D : MatrixCoefficientPath => matrixVolterra D) matrixVolterra C :=
        ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixCoefficientPath)
          (F := MatrixTimePath →L[ℝ] MatrixTimePath) matrixVolterra
      exact HasFDerivAt.const_sub (𝕜 := ℝ) (E := MatrixCoefficientPath)
        (F := MatrixTimePath →L[ℝ] MatrixTimePath) hv0 (1 : MatrixTimePath →L[ℝ] MatrixTimePath)
  have hu : HasFDerivAt U (fderiv ℝ U C) C :=
    (matrixVolterraSolution_differentiableAt C hC).hasFDerivAt
  have hl : HasFDerivAt (fun D : MatrixCoefficientPath =>
      (1 - matrixVolterra D) (S D))
      ((1 - matrixVolterra C).comp (fderiv ℝ S C) + (-matrixVolterra).flip (S C)) C :=
    HasFDerivAt.clm_apply (𝕜 := ℝ) (E := MatrixCoefficientPath)
      (G := MatrixTimePath) (H := MatrixTimePath) hv hS.hasFDerivAt
  have hLin : HasFDerivAt (fun u : MatrixTimePath => matrixVolterra H u)
      (matrixVolterra H) (U C) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixTimePath) (F := MatrixTimePath) (matrixVolterra H)
  have hr : HasFDerivAt (fun D : MatrixCoefficientPath => matrixVolterra H (U D))
      ((matrixVolterra H).comp (fderiv ℝ U C)) C :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := MatrixCoefficientPath) (F := MatrixTimePath)
      (G := MatrixTimePath) C hLin hu
  have he : (fun D => (1 - matrixVolterra D) (S D)) =ᶠ[𝓝 C]
      (fun D => matrixVolterra H (U D)) := by
    filter_upwards [(continuous_norm.continuousAt (x := C)).eventually_lt
      continuousAt_const hC] with D hD
    exact matrixVolterraSolution_derivative_equation D hD H
  have hd := (hl.congr_of_eventuallyEq he.symm).unique hr
  refine ⟨fderiv ℝ S C, hS.hasFDerivAt, ?_⟩
  intro K
  have heq := DFunLike.congr_fun hd K
  change (1 - matrixVolterra C) (fderiv ℝ S C K) - matrixVolterra K (S C) =
    matrixVolterra H (fderiv ℝ U C K) at heq
  have na := solve_true_volterra C hC (sub_eq_iff_eq_add.mp heq)
  change fderiv ℝ S C K = volterraDoubleInsertion C H K
  rw [na, map_add, show S C = _ from actual_small_volterra_first_variation_is_one_insertion C hC H,
    show fderiv ℝ U C K = _ from actual_small_volterra_first_variation_is_one_insertion C hC K]
  all_goals rfl

def segmentDoubleInsertion (a h : ℝ) (B H K : MatrixCoefficientPath) : Matrix2 :=
  (volterraDoubleInsertion (operatorSegment a h B) (operatorSegment a h H)
    (operatorSegment a h K)) (1 : I)

theorem actual_segment_endpoint_second_variation_is_rescaled_double_insertion :
  ∀ (a h : ℝ) (B : MatrixCoefficientPath), |h| * ‖B‖ < 1 →
    ∀ (H : MatrixCoefficientPath),
    ∃ J : MatrixCoefficientPath →L[ℝ] Matrix2,
      HasFDerivAt (fun D => operatorSegmentEndpointDerivative a h D H) J B ∧
      ∀ K : MatrixCoefficientPath, J K = segmentDoubleInsertion a h B H K := by
  intro a h B hB H
  let L := operatorSegment a h
  let ev : MatrixTimePath →L[ℝ] Matrix2 := ContinuousMap.evalCLM ℝ (1 : I)
  obtain ⟨J, hJ, hInsert⟩ :=
    actual_small_volterra_second_variation_is_both_ordered_insertions
      (L B) (operatorSegment_norm_lt_one a h B hB) (L H)
  refine ⟨ev.comp (J.comp L), ?_, ?_⟩
  · have hL : HasFDerivAt (fun D : MatrixCoefficientPath => L D) L B :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixCoefficientPath) (F := MatrixCoefficientPath) L
    have hj : HasFDerivAt (fun D : MatrixCoefficientPath =>
        fderiv ℝ matrixVolterraSolution (L D) (L H)) (J.comp L) B :=
      HasFDerivAt.comp (𝕜 := ℝ) (E := MatrixCoefficientPath) (F := MatrixCoefficientPath)
        (G := MatrixTimePath) B hJ hL
    have hev : HasFDerivAt (fun u : MatrixTimePath => ev u) ev
        (fderiv ℝ matrixVolterraSolution (L B) (L H)) :=
      ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := MatrixTimePath) (F := Matrix2) ev
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := MatrixCoefficientPath) (F := MatrixTimePath)
      (G := Matrix2) B hev hj
  · intro K
    change (J (L K)) (1 : I) = _
    rw [hInsert (L K)] <;> rfl

private theorem matrix_product_parameter_rule
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → Matrix2} {x : X} {Df Dg : X →L[ℝ] Matrix2}
    (hf : HasFDerivAt f Df x) (hg : HasFDerivAt g Dg x) :
    ∃ J : X →L[ℝ] Matrix2, HasFDerivAt (fun y => f y * g y) J x ∧
      ∀ v, J v = f x * Dg v + Df v * g x := by
  let L : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) := matrixLeftMultiplication
  have h := (L.hasFDerivAt.comp x hf).clm_apply hg
  exact ⟨_, h, fun _ => rfl⟩

/-- Exact chronological order: the new segment is always on the left. -/
def subdivisionDoubleInsertion (h : ℝ) (B : MatrixCoefficientPath) :
    ℕ → MatrixCoefficientPath → MatrixCoefficientPath → Matrix2
  | 0, _, _ => 0
  | n+1, H, K =>
    operatorSegmentEndpoint (n*h) h B * subdivisionDoubleInsertion h B n H K +
    operatorSegmentEndpointDerivative (n*h) h B K * subdivisionEndpointDerivative h B n H +
    (operatorSegmentEndpointDerivative (n*h) h B H * subdivisionEndpointDerivative h B n K +
    segmentDoubleInsertion (n*h) h B H K * subdivisionEndpoint h B n)

theorem actual_chronological_subdivision_second_variation_is_four_ordered_terms :
  ∀ (h : ℝ) (B : MatrixCoefficientPath), |h| * ‖B‖ < 1 →
    ∀ (n : ℕ) (H : MatrixCoefficientPath),
    ∃ J : MatrixCoefficientPath →L[ℝ] Matrix2,
      HasFDerivAt (fun D => subdivisionEndpointDerivative h D n H) J B ∧
      ∀ K : MatrixCoefficientPath, J K = subdivisionDoubleInsertion h B n H K := by
  intro h B hB n H
  induction n with
  | zero =>
    exact ⟨0, hasFDerivAt_const 0 B, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨J₁, hJ₁, hJ₁eval⟩ := ih
    obtain ⟨J₂, hJ₂, hJ₂eval⟩ :=
      actual_segment_endpoint_second_variation_is_rescaled_double_insertion (n*h) h B hB H
    obtain ⟨A, hA, hAeval⟩ := matrix_product_parameter_rule (X := MatrixCoefficientPath)
      (f := operatorSegmentEndpoint (n*h) h) (g := fun Q => subdivisionEndpointDerivative h Q n H)
      (x := B) (Df := operatorSegmentEndpointDerivative (n*h) h B) (Dg := J₁)
      (operatorSegmentEndpoint_hasFDerivAt (n*h) h B hB) hJ₁
    obtain ⟨C, hC, hCeval⟩ := matrix_product_parameter_rule (X := MatrixCoefficientPath)
      (f := fun Q => operatorSegmentEndpointDerivative (n*h) h Q H)
      (g := fun Q => subdivisionEndpoint h Q n) (x := B) (Df := J₂)
      (Dg := subdivisionEndpointDerivative h B n) hJ₂
      (subdivisionEndpoint_hasFDerivAt h B hB n)
    refine ⟨A + C, hA.add hC, ?_⟩
    intro K
    rw [ContinuousLinearMap.add_apply, hAeval, hCeval, hJ₁eval, hJ₂eval]
    rw [subdivisionDoubleInsertion]

theorem same_chronological_second_insertion_accepts_swapped_directions :
  ∀ (h : ℝ) (B : MatrixCoefficientPath) (n : ℕ) (H K : MatrixCoefficientPath),
    subdivisionDoubleInsertion h B n H K = subdivisionDoubleInsertion h B n K H := by
  intro h B n H K
  induction n with
  | zero => rfl
  | succ n ih =>
    have hSeg : segmentDoubleInsertion (n*h) h B H K =
        segmentDoubleInsertion (n*h) h B K H := by
      unfold segmentDoubleInsertion volterraDoubleInsertion
      rw [add_comm]
    simp only [subdivisionDoubleInsertion, ih, hSeg]
    ac_rfl

end KnotHolonomy.ProofExecution20261113.B2822OrderedVolterraSecondInsertion
