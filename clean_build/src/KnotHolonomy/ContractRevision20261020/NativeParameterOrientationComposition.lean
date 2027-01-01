import KnotHolonomy.ContractRevision20261020.NativeParameterOrientation

/-! Exact composition law for the same orientation pullback coefficient.
Only the genuine derivative of the parameter change contributes its
signed determinant. The formula is used off-axis for the original
integer angle map; its continuity at the axis is used only for signs. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeParameterOrientationComposition
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeParameterOrientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

theorem nativeOrientationParameterTangent_comp
    (f : Model 4 → M) (a : Model 4 → Model 4) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f (a z))
    (ha : DifferentiableAt ℝ a z) :
    nativeOrientationParameterTangent (f ∘ a) z =
      (nativeOrientationParameterTangent f (a z)).comp (fderiv ℝ a z) := by
  unfold nativeOrientationParameterTangent
  rw [mfderiv_comp z hf ha.mdifferentiableAt,mfderiv_eq_fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f (a z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (a z)).symm
        (fderiv ℝ a z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)))) =
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f (a z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (a z)).symm (fderiv ℝ a z v))
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem nativeModelTopForm_linear_change
    (Q : Model 4 [⋀^Fin 4]→L[ℝ] ℝ) (L : Model 4 →L[ℝ] Model 4) :
    Q (fun i => L (EuclideanSpace.basisFun (Fin 4) ℝ i)) =
      Q (EuclideanSpace.basisFun (Fin 4) ℝ) * L.det := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h := congrArg (fun A : Model 4 [⋀^Fin 4]→ₗ[ℝ] ℝ => A (fun i => L (b i)))
    (Q.toAlternatingMap.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply,ContinuousAlternatingMap.coe_toAlternatingMap,
    smul_eq_mul] at h
  have hd : b.det (fun i => L (b i)) = L.det := by
    simpa only [Module.Basis.det_self,mul_one,ContinuousLinearMap.det,
      ContinuousLinearMap.coe_coe,Function.comp_def] using b.det_comp L.toLinearMap b
  rw [hd] at h
  exact h

theorem nativeOrientationParameterCoefficient_comp
    (O : SmoothOrientation (n := 4) M) (f : Model 4 → M)
    (a : Model 4 → Model 4) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f (a z))
    (ha : DifferentiableAt ℝ a z) :
    nativeOrientationParameterCoefficient O (f ∘ a) z =
      nativeOrientationParameterCoefficient O f (a z) * (fderiv ℝ a z).det := by
  unfold nativeOrientationParameterCoefficient
  rw [nativeOrientationParameterTangent_comp f a z hf ha]
  let Q := (O.topForm (f (a z))).compContinuousLinearMap
    (nativeOrientationParameterTangent f (a z))
  exact nativeModelTopForm_linear_change Q (fderiv ℝ a z)

#print axioms nativeOrientationParameterTangent_comp
#print axioms nativeOrientationParameterCoefficient_comp

end KnotHolonomy.ContractRevision20261020.NativeParameterOrientationComposition
