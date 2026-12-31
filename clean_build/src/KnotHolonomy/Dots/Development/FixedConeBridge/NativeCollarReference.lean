import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarL2

/-!
Actual specialization to the unchanged native referenceConnection.
Its literal collar equality, range and smoothness are supplied by existing
geometry; no claim of global reference flatness is added here.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection

/-- The exact inverse-tube differential is the actual open-source inclusion differential. -/
theorem nativeTubeInverse_param_differential (K : Representative)
    (x : nativeTubeSourceOpen K) (v : TangentSpace sourceModel x) :
    mfderiv (𝓡 3) sourceModel (tubeInverse K) (nativeTubeParam K x)
      (mfderiv sourceModel (𝓡 3) (nativeTubeParam K) x v) =
      nativeTubeSourceDerivativeEquiv K x v := by
  have hi := (tubeInverse_contMDiffAt K (nativeTubeParam_mem_puncturedTube K x)).mdifferentiableAt
    (by simp)
  have hp := (nativeTubeParam_contMDiff K).mdifferentiable (by simp)
  have he : tubeInverse K ∘ nativeTubeParam K =
      fun y : nativeTubeSourceOpen K => (y : Source) :=
    funext (tubeInverse_nativeTubeParam K)
  have hd := congrArg
    (fun f : nativeTubeSourceOpen K → Source => mfderiv sourceModel sourceModel f x v) he
  rw [mfderiv_comp x hi (hp x)] at hd
  exact hd

/-- The existing reference has precisely the required native normal form
on its genuine positive inner collar, for every real holonomy. -/
theorem native_reference_normalForm (K : Representative) (omega : ℝ) :
    NativeCollarNormalForm K (referenceConnection K omega) omega 0 (innerRadius K) := by
  intro x hx v
  unfold nativeTubeMatrixPullback nativeTubeOneFormPullback
  rw [ContinuousLinearMap.comp_apply,
    referenceConnection_near K omega (nativeTubeParam_mem_puncturedTube K x)
      (by simpa only [tubeInverse_nativeTubeParam] using hx.le),
    nativeTubeInverse_param_differential, tubeInverse_nativeTubeParam]
  simp only [Pi.zero_apply, zero_apply, zero_smul, add_zero, smul_smul]
  congr 1
  ring

/-- For a supplied actual collar connection, its difference from the existing
reference is admitted to the unchanged native L2 carrier. All reference-side
geometric hypotheses are discharged by concrete existing source theorems. -/
theorem native_reference_difference_memL2 (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (omega : ℝ)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hRi : R ≤ innerRadius K)
    (hcollar : NativeCollarNormalForm K A omega beta R) :
    NativeMemL2 K nu z₀
      (smoothNativeField K
        (nativeDifferenceExtended K A (referenceConnection K omega)
          hA (referenceConnection_mem_su2 K omega) hreg (referenceConnection_contMDiff K omega))) := by
  exact native_sameHolonomy_difference_memL2 K hnu z₀ A (referenceConnection K omega)
    hA (referenceConnection_mem_su2 K omega) hreg (referenceConnection_contMDiff K omega)
    omega beta 0 hbeta contMDiff_const R hR hcollar
    (fun x hx v => native_reference_normalForm K omega x (hx.trans_le hRi) v)

end KnotHolonomy.Dots.Development.FixedConeBridge
