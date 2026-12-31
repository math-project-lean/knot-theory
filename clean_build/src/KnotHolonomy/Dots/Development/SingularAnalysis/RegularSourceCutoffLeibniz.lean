import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceCutoffDerivative

/-! Full physical cutoff commutator for the genuine regular-source operator,
with the actual smooth longitudinal connection retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration ReferenceConnection GaugeGeometry ManifoldConnections SU2HilbertTrace SU2OneForm

/-- Literal physical Clifford commutator on the full regular source. -/
def regularSourceCutoffCommutator (K : Representative) (L : ℝ) (F : Source → RealForm) (x : Source) : RealForm :=
  SpatialHessian.cliffordVector (regularSourceCutoffGradient K L x) (F x)

/-- Genuine scalar Leibniz formula for all four actual source rows, including
the normal axis. It uses differentiability of the actual cutoff and test. -/
theorem regularSourceRows_cutoff_product (K : Representative) {L : ℝ} (hL : 0 < L)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (F : Source → RealForm) (hF : ContMDiff sourceModel 𝓘(ℝ,RealForm) ∞ F) (x : Source) :
    regularSourceRows K beta (fun y => regularSourceCutoff L y • F y) x =
      regularSourceCutoff L x • regularSourceRows K beta F x + regularSourceCutoffCommutator K L F x := by
  have hf := (regularSourceCutoff_contMDiff hL).mdifferentiable (by simp) x
  have hd (i : Fin 3) (j : Fin 4) :
      regularSourceDerivative K beta (fun y => regularSourceCutoff L y • F y j) x i =
      regularSourceCutoff L x • regularSourceDerivative K beta (fun y => F y j) x i +
        mvfderiv sourceModel (regularSourceCutoff L) x (tubeCartesianSourceFrame K x i) • F x j := by
    have hj : MDifferentiableAt sourceModel 𝓘(ℝ,HilbertSU2) (fun y => F y j) x := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp hF).mdifferentiable (by simp) x
    simp only [regularSourceDerivative,hilbertNativeAdjointConnection_apply]
    rw [mvfderiv_fun_smul hf hj]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul]
    module
  ext j
  fin_cases j <;>
    simp [regularSourceRows,cartesianRowVector,regularSourceCutoffCommutator,
      SpatialHessian.cliffordVector,regularSourceCutoffGradient,hd,smul_add,smul_sub] <;> module

/-- Exact full physical squared norm of the actual cutoff commutator. -/
theorem regularSourceCutoffCommutator_norm_sq (K : Representative) {L : ℝ} (hL : 0 < L)
    (F : Source → RealForm) (x : Source) :
    ‖regularSourceCutoffCommutator K L F x‖ ^ 2 = regularSourcePlaneEnergy L x * ‖F x‖ ^ 2 := by
  rw [regularSourceCutoffCommutator,SpatialHessian.norm_cliffordVector_sq,
    regularSourceCutoffGradient_norm_sq K hL x]

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
