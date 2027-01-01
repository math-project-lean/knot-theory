import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01SeamReflection
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def signedSeamReflection4 : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
  (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ).prod
    (-(ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ))

theorem signedSeamReflection4_apply (u : (Fin 3 → ℝ) × ℝ) :
    signedSeamReflection4 u = (u.1,-u.2) := rfl

theorem signedSeamReflection4_det : signedSeamReflection4.toLinearMap.det = -1 := by
  change ((LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)).prodMap
    (-(LinearMap.id : ℝ →ₗ[ℝ] ℝ))).det = -1
  rw [LinearMap.det_prodMap]
  simp

/-- Actual quotient reflection in the SAME constructed signed seam chart.
Derivative equality follows on its actual OPEN target, not by extending a
boundary identity or assuming a smooth global orientation. -/
theorem collarDoubleEuclideanSeam_reflection_derivative {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) :
    let C := collarDoubleEuclideanSeam B U ε hU e he p c
    ∀ u ∈ C.target,
      fderiv ℝ (fun v => C (reflection B (C.symm v))) u = signedSeamReflection4 := by
  let C := collarDoubleEuclideanSeam B U ε hU e he p c
  dsimp only
  intro u hu
  have hEq : (fun v => C (reflection B (C.symm v))) =ᶠ[𝓝 u] signedSeamReflection4 := by
    filter_upwards [C.open_target.mem_nhds hu] with v hv
    have h := (collarDoubleEuclideanSeam_reflection B U ε hU e he p c
      (C.symm v) (C.map_target hv)).2
    rw [C.right_inv hv] at h
    exact h
  exact (signedSeamReflection4.hasFDerivAt.congr_of_eventuallyEq hEq).fderiv

theorem collarDoubleEuclideanSeam_reflection_det {M : Type*} [TopologicalSpace M]
    (B U : Set M) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct B ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary B U ↔ z ∈ boundedHalfBoundary B ε)
    (p : B) (c : OpenPartialHomeomorph B (Fin 3 → ℝ)) :
    let C := collarDoubleEuclideanSeam B U ε hU e he p c
    ∀ u ∈ C.target,
      (fderiv ℝ (fun v => C (reflection B (C.symm v))) u).toLinearMap.det = -1 := by
  dsimp only
  intro u hu
  rw [collarDoubleEuclideanSeam_reflection_derivative B U ε hU e he p c u hu]
  exact signedSeamReflection4_det

#print axioms signedSeamReflection4_det
#print axioms collarDoubleEuclideanSeam_reflection_derivative
#print axioms collarDoubleEuclideanSeam_reflection_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
