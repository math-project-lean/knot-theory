import KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000000
set_option maxRecDepth 75000
set_option synthInstance.maxHeartbeats 2200000
set_option synthInstance.maxSize 4500
open scoped unitInterval
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open B2900ActualCommonArcPhysicalGeometry B2900ActualCommonArcTransport
open B2900ActualCommonArcDoubledMatrixSupport
open OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalSignedNativeTransportDuhamel
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open private actualNativeSU2_inverse_is_star from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private traceDualOfActualLieRead traceDualOfActualLieRead_reads_exactly
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open private shortGenerator shortGenerator_mem nativeConjugatingPath_deriv
  original_star_mul_adjoint_mem_su2 negative_half_trace_of_two_actual_coordinate_matrices
  coordinateMatrix_splits_into_the_actual_three_generators
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

namespace KnotHolonomy.ProofExecution20261113.OriginalBothTheJointAndTheIndividualSlotHaveOneSmoothConjugationLaw

private theorem selected_derivative_conjugation
    {r : ℕ} (f : AmbientClassFunction r) (mask : Fin r → Bool) (h : Fin r → SU2) (g : SU2)
    (X : Matrix2) (hX : X ∈ su2) :
    let H := fun i => (h i : Matrix2)
    let Q := fun i => (g : Matrix2) * H i * (g : Matrix2)ᴴ
    let Y := (g : Matrix2) * X * (g : Matrix2)ᴴ
    fderiv ℝ f.scalar H (fun i => if mask i then -(H i * X) else 0) =
      fderiv ℝ f.scalar Q (fun i => if mask i then -(Q i * Y) else 0) := by
  dsimp only
  let H : Fin r → Matrix2 := fun i => (h i : Matrix2)
  let Q : Fin r → Matrix2 := fun i => (g : Matrix2) * H i * (g : Matrix2)ᴴ
  let Y := (g : Matrix2) * X * (g : Matrix2)ᴴ
  let c := shortGenerator (-X)
  let hc := shortGenerator_mem (-X) (su2.neg_mem hX)
  let V := nonflatMatrixTransport c hc
  let U : ℝ → Fin r → Matrix2 := fun s i => if mask i then H i * V s else H i
  let W : ℝ → Fin r → Matrix2 := fun s i => (g : Matrix2) * U s i * (g : Matrix2)ᴴ
  let S := Icc (0:ℝ) 1
  have h0 : V 0 = 1 := nonflatMatrixTransport_initial c hc
  have hU0 : U 0 = H := by funext i; simp only [U,h0,mul_one,ite_self]
  have hW0 : W 0 = Q := by funext i; simp only [W,hU0,Q]
  have hd : HasDerivWithinAt V (-X) S 0 := nativeConjugatingPath_deriv (-X) (su2.neg_mem hX)
  have hUd : HasDerivWithinAt U (fun i => if mask i then -(H i * X) else 0) S 0 := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hh : HasDerivWithinAt (fun _ : ℝ => H i) 0 S 0 :=
      (hasDerivAt_const 0 (H i)).hasDerivWithinAt
    by_cases hi : mask i = true
    · simpa only [U,ite_eq_left hi,mul_neg,zero_mul,zero_add] using matrix_hasDerivWithinAt_mul hh hd
    · simpa only [U,ite_eq_right hi] using hh
  have hgU : (g : Matrix2)ᴴ * (g : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have hWd : HasDerivWithinAt W (fun i => if mask i then -(Q i * Y) else 0) S 0 := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have hL : HasDerivWithinAt (fun _ : ℝ => (g : Matrix2)) 0 S 0 :=
      (hasDerivAt_const 0 (g : Matrix2)).hasDerivWithinAt
    have hR : HasDerivWithinAt (fun _ : ℝ => (g : Matrix2)ᴴ) 0 S 0 :=
      (hasDerivAt_const 0 ((g : Matrix2)ᴴ)).hasDerivWithinAt
    have hh := matrix_hasDerivWithinAt_mul
      (matrix_hasDerivWithinAt_mul hL (hasDerivWithinAt_pi.mp hUd i)) hR
    apply hh.congr_deriv
    by_cases hi : mask i = true
    · simp only [ite_eq_left hi,mul_zero,zero_mul,zero_add,add_zero,mul_neg,neg_mul,Q,Y]
      congr 1
      calc
        (g : Matrix2) * (H i * X) * (g : Matrix2)ᴴ =
          (g : Matrix2) * (H i * (1 * (X * (g : Matrix2)ᴴ))) := by simp only [one_mul,mul_assoc]
        _ = _ := by
          rw [← hgU]
          simp only [mul_assoc]
    · simp only [ite_eq_right hi,mul_zero,zero_mul,zero_add]
  have hF := ((f.smooth.differentiable (by simp)).differentiableAt
     (x := U 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hUd
  have hE := ((f.smooth.differentiable (by simp)).differentiableAt
     (x := W 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hWd
  have eqOn : EqOn (fun s => f.scalar (U s)) (fun s => f.scalar (W s)) S := by
    intro s hs
    let q : SU2 := ⟨V s,nonflatMatrixTransport_mem_SU2 c hc hs⟩
    let P : Fin r → SU2 := fun i => if mask i then h i * q else h i
    have pEq : U s = fun i => (P i : Matrix2) := by
      funext i
      by_cases hi : mask i = true
      · simp only [U,P,ite_eq_left hi]; rfl
      · simp only [U,P,ite_eq_right hi]; rfl
    have qEq : W s = fun i => ((g * P i * g⁻¹ : SU2) : Matrix2) := by
      funext i
      unfold W
      rw [pEq]
      change (g : Matrix2) * (P i : Matrix2) * (g : Matrix2)ᴴ =
        (g : Matrix2) * (P i : Matrix2) * ((g⁻¹ : SU2) : Matrix2)
      rw [actualNativeSU2_inverse_is_star g]; rfl
    change f.scalar (U s) = f.scalar (W s)
    rw [pEq,qEq]
    exact (f.diagonal_invariant g P).symm
  have hz : (0:ℝ) ∈ S := by norm_num [S]
  have hdU : UniqueDiffWithinAt ℝ S 0 := (uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)) 0 hz
  have eq := (hF.derivWithin hdU).symm.trans ((hE.congr eqOn (eqOn hz)).derivWithin hdU)
  rwa [hU0,hW0] at eq

private def slotDirection {r : ℕ} (mask : Fin r → Bool) (Q : Fin r → Matrix2) :
    Matrix2 →L[ℝ] (Fin r → Matrix2) :=
  ContinuousLinearMap.pi fun i => if mask i then -(matrixLeftMultiplication (Q i)) else 0

private theorem slotDirection_apply {r : ℕ} (mask : Fin r → Bool) (Q : Fin r → Matrix2)
    (Z : Matrix2) :
    slotDirection mask Q Z = fun i => if mask i then -(Q i * Z) else 0 := by
  funext i
  by_cases hi : mask i = true
  · simp only [slotDirection,ContinuousLinearMap.pi_apply,ite_eq_left hi]; rfl
  · simp only [slotDirection,ContinuousLinearMap.pi_apply,ite_eq_right hi]; rfl

private def slotRead {r : ℕ} (F : AmbientClassFunction r) (mask : Fin r → Bool)
    (Q : Fin r → Matrix2) : Matrix2 →L[ℝ] ℝ :=
  (fderiv ℝ F.scalar Q).comp (slotDirection mask Q)

private theorem slotRead_smooth {r : ℕ} (F : AmbientClassFunction r) (mask : Fin r → Bool)
    (Z : Matrix2) : ContDiff ℝ ∞ (fun Q => slotRead F mask Q Z) := by
  have hφ : ContDiff ℝ ∞ F.scalar := F.smooth
  have hD := hφ.fderiv_right (m := ∞) (by simp)
  let T : Matrix2 →L[ℝ] Matrix2 :=
    (ContinuousLinearMap.apply ℝ Matrix2 Z).comp matrixLeftMultiplication
  have hR : ContDiff ℝ ∞ (fun Q => slotDirection mask Q Z) := by
    apply contDiff_pi.mpr
    intro i
    by_cases hi : mask i = true
    · simp only [slotDirection_apply,ite_eq_left hi]
      exact (T.contDiff.comp (contDiff_apply ℝ Matrix2 i)).neg
    · simp only [slotDirection_apply,ite_eq_right hi]
      exact contDiff_const
  exact hD.clm_apply hR

private theorem slotDual_smooth {r : ℕ} (F : AmbientClassFunction r) (mask : Fin r → Bool) :
    ContDiff ℝ ∞ (fun Q => traceDualOfActualLieRead (slotRead F mask Q)) := by
  let L := slotRead F mask
  have h0 := slotRead_smooth F mask H
  have h1 := slotRead_smooth F mask (X 1)
  have h2 := slotRead_smooth F mask (X Complex.I)
  have h : (fun x => traceDualOfActualLieRead (L x)) =
      (fun x => (L x H) • H + (L x (X 1)) • X 1 + (L x (X Complex.I)) • X Complex.I) := by
    funext x
    unfold traceDualOfActualLieRead
    rw [coordinateMatrix_splits_into_the_actual_three_generators]
    simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  rw [h]
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private theorem lieTrace_ext (A B : Matrix2) (ha : A ∈ su2) (hb : B ∈ su2)
    (he : ∀ Y : Matrix2, Y ∈ su2 →
      -actualHalfRealTrace (A * Y) = -actualHalfRealTrace (B * Y)) : A = B := by
  have hd := su2.sub_mem ha hb
  let q := matrixCoordinates (A - B)
  have hq : coordinateMatrix q = A - B := coordinateMatrix_matrixCoordinates (⟨A - B,hd⟩ : su2)
  have hz : -actualHalfRealTrace (coordinateMatrix q * coordinateMatrix q) = 0 := by
    rw [hq,sub_mul,map_sub,neg_sub,sub_eq_zero]
    exact (neg_injective (he _ hd)).symm
  rw [negative_half_trace_of_two_actual_coordinate_matrices] at hz
  have h₀ : q.1 = 0 := by nlinarith [sq_nonneg q.2.re, sq_nonneg q.2.im]
  have h₁ : q.2.re = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.im]
  have h₂ : q.2.im = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2.re]
  apply sub_eq_zero.mp
  rw [← hq,coordinateMatrix_splits_into_the_actual_three_generators,h₀,h₁,h₂]
  simp

private theorem slotRead_pullback {r : ℕ} (F : AmbientClassFunction r) (mask : Fin r → Bool)
    (h : Fin r → SU2) (g : SU2) (Y : Matrix2) (hy : Y ∈ su2) :
    let Q := fun i => (h i : Matrix2)
    slotRead F mask (fun i => (g : Matrix2) * Q i * (g : Matrix2)ᴴ) Y =
      slotRead F mask Q ((g : Matrix2)ᴴ * Y * (g : Matrix2)) := by
  have hg : (g : Matrix2) * (g : Matrix2)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have hh := selected_derivative_conjugation F mask h g _ (original_star_mul_adjoint_mem_su2 g Y hy)
  have he : (g : Matrix2) * ((g : Matrix2)ᴴ * Y * (g : Matrix2)) * (g : Matrix2)ᴴ = Y := by
    rw [← mul_assoc,← mul_assoc,hg,one_mul,mul_assoc,hg,mul_one]
  dsimp only at hh ⊢
  rw [he] at hh
  simp only [slotRead,ContinuousLinearMap.comp_apply,slotDirection_apply]
  exact hh.symm

theorem every_selected_class_derivative_has_a_smooth_lie_reading_in_the_actual_moving_frame :
  ∀ {r : ℕ} (F : AmbientClassFunction r) (mask : Fin r → Bool),
      ∃ Φ : (Fin r → Matrix2) → Matrix2,
      ContDiff ℝ ∞ Φ ∧ (∀ Q, Φ Q ∈ su2) ∧
      ∀ h : Fin r → SU2,
        let Q := fun i => (h i : Matrix2)
        (∀ g : SU2, Φ (fun i => (g : Matrix2) * Q i * (g : Matrix2)ᴴ) =
          (g : Matrix2) * Φ Q * (g : Matrix2)ᴴ) ∧
        ∀ (g : SU2) (L : Matrix2 →L[ℝ] ℝ),
          (∀ Y : Matrix2, Y ∈ su2 →
            L Y = fderiv ℝ F.scalar Q
              (fun i => if mask i then -(Q i * (((g : Matrix2)ᴴ * Y) * (g : Matrix2))) else 0)) →
          traceDualOfActualLieRead L = Φ (fun i => (g : Matrix2) * Q i * (g : Matrix2)ᴴ) := by
  intro r F mask
  let L := slotRead F mask
  let Φ := fun Q => traceDualOfActualLieRead (L Q)
  have hΦ : ∀ Q, Φ Q ∈ su2 := fun _ => coordinateMatrix_mem_su2 _
  refine ⟨Φ,slotDual_smooth F mask,hΦ,?_⟩
  intro h
  let Q := fun i => (h i : Matrix2)
  constructor
  · intro g
    have hm : (g : Matrix2) * Φ Q * (g : Matrix2)ᴴ ∈ su2 := by
      have hm' := original_star_mul_adjoint_mem_su2 g⁻¹ (Φ Q) (hΦ Q)
      rw [actualNativeSU2_inverse_is_star g] at hm'
      change (g : Matrix2)ᴴᴴ * Φ Q * (g : Matrix2)ᴴ ∈ su2 at hm'
      rwa [Matrix.conjTranspose_conjTranspose] at hm'
    apply lieTrace_ext _ _ (hΦ _) hm
    intro Y hy
    let R := fun i => (g : Matrix2) * Q i * (g : Matrix2)ᴴ
    calc
      _ = L R Y := traceDualOfActualLieRead_reads_exactly (L R) Y hy
      _ = L Q ((g : Matrix2)ᴴ * Y * (g : Matrix2)) := slotRead_pullback F mask h g Y hy
      _ = -actualHalfRealTrace (Φ Q * ((g : Matrix2)ᴴ * Y * (g : Matrix2))) :=
        (traceDualOfActualLieRead_reads_exactly (L Q) _ (original_star_mul_adjoint_mem_su2 g Y hy)).symm
      _ = _ := by
        simp only [actualHalfRealTrace_apply]
        rw [← mul_assoc (Φ Q) ((g : Matrix2)ᴴ * Y) (g : Matrix2),
          Matrix.trace_mul_comm (Φ Q * ((g : Matrix2)ᴴ * Y)) (g : Matrix2)]
        simp only [mul_assoc]
  · intro g M hM
    let R := fun i => (g : Matrix2) * Q i * (g : Matrix2)ᴴ
    have he (Y : Matrix2) (hy : Y ∈ su2) : M Y = L R Y := by
      rw [hM Y hy]
      refine Eq.trans ?_ (slotRead_pullback F mask h g Y hy).symm
      simp only [slotRead,ContinuousLinearMap.comp_apply,slotDirection_apply]
    change traceDualOfActualLieRead M = traceDualOfActualLieRead (L R)
    unfold traceDualOfActualLieRead
    rw [he H H_mem_su2,he (X 1) (X_mem_su2 1),he (X Complex.I) (X_mem_su2 Complex.I)]

end KnotHolonomy.ProofExecution20261113.OriginalBothTheJointAndTheIndividualSlotHaveOneSmoothConjugationLaw
