import KnotHolonomy.Dots.Development.SingularAnalysis.NativePhysicalClifford
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian

/-! Genuine smooth scalar products and native D0/D1 Leibniz identities on the
unchanged actual section carriers, before any graph or weighted-domain claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Manifold Bundle FiberBundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open SphereIntegration GaugeGeometry SU2HilbertTrace

/-- Genuine scalar multiplication on the existing native smooth one-form bundle. -/
def smoothOneFormMultiply (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) (a : ConeSmoothOneForm K HilbertSU2) :
    ConeSmoothOneForm K HilbertSU2 := ⟨fun p => f p • a p, hf.smul_section a.contMDiff⟩

@[simp] theorem smoothOneFormMultiply_apply (K : Representative) (f : Complement K → ℝ)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f) (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    smoothOneFormMultiply K f hf a p = f p • a p := rfl

/-- Actual native zero-form Leibniz identity under the genuine smooth input hypotheses. -/
theorem nativeD0_scalar_product (K : Representative)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (a : ConeSmoothSection K HilbertSU2) (p : Complement K) :
    cov (coneSmoothSectionMultiply K f hf a) p =
      f p • cov a p + (mvfderiv (𝓡 3) f p).smulRight (a p) := by
  have h := cov.isCovariantDerivativeOnUniv.leibniz a.mdifferentiableAt
    ((hf.mdifferentiable (by simp)) p)
  exact h

/-- Native exterior differentiation has the literal scalar wedge correction.
The proof evaluates its existing Koszul construction on genuine local extensions. -/
theorem nativeD1_scalar_product (K : Representative)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    nativeSmoothD1 cov (smoothOneFormMultiply K f hf a) p =
      f p • nativeSmoothD1 cov a p + scalarColoredWedge K p (mvfderiv (𝓡 3) f p) (a p) := by
  have ha := (nativeSmoothOneForm_evaluation_contMDiff a).mdifferentiable (by simp)
  have hD (v : TangentSpace (𝓡 3) p) :
      cov (fun q => f q • a q (extend (EuclideanSpace ℝ (Fin 3)) v q)) p =
        f p • cov (fun q => a q (extend (EuclideanSpace ℝ (Fin 3)) v q)) p +
          (mvfderiv (𝓡 3) f p).smulRight (a p v) := by
    have h := cov.isCovariantDerivativeOnUniv.leibniz
      (nativeOneForm_apply_mdifferentiableAt a ha
        (mdifferentiableAt_extend (𝓡 3) (EuclideanSpace ℝ (Fin 3)) v))
      ((hf.mdifferentiable (by simp)) p)
    change cov (f • (fun q => a q (extend (EuclideanSpace ℝ (Fin 3)) v q))) p = _
    simpa only [extend_apply_self] using h
  ext u v
  simp only [nativeSmoothD1_apply, nativeCovariantExteriorDerivative_apply_extend,
    smoothOneFormMultiply_apply, smul_apply, add_apply, scalarColoredWedge_apply]
  rw [hD v,hD u]
  simp only [smul_apply,add_apply,ContinuousLinearMap.smulRight_apply]
  module

/-- The actual native smooth Hodge-D1 block has the corresponding genuine product rule. -/
theorem nativeCurl_scalar_product (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (cov : CovariantDerivative (𝓡 3) HilbertSU2 (Bundle.Trivial (Complement K) HilbertSU2))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (f : Complement K → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ f)
    (a : ConeSmoothOneForm K HilbertSU2) (p : Complement K) :
    nativeSmoothHodgeD1 K hnu z₀ cov hcov (smoothOneFormMultiply K f hf a) p =
      f p • nativeSmoothHodgeD1 K hnu z₀ cov hcov a p +
        patchedConeHodgeTwo K nu z₀ p (scalarColoredWedge K p (mvfderiv (𝓡 3) f p) (a p)) := by
  rw [nativeSmoothHodgeD1_apply, nativeD1_scalar_product, nativeSmoothHodgeD1_apply]
  ext u
  simp only [patchedConeHodgeTwo_apply,add_apply,smul_apply,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
