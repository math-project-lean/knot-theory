import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16RootMetric
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16BracketDictionary
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Physical

/-- Literal ORIGINAL root operator, with no rescaling of H. -/
def originalNativeJroot : AdjointModel →L[ℝ] AdjointModel :=
  (-1/2 : ℝ) • actualBracketCLM originalNativeH

theorem originalNativeJroot_apply (a : AdjointModel) :
    originalNativeJroot a = (-1/2 : ℝ) • actualModelBracket originalNativeH a := rfl

def originalNativeLowerRootIsometry : ℂ →ₗᵢ[ℝ] AdjointModel where
  toLinearMap := nativeHilbertEquiv.symm.toLinearMap.comp lowerRootLinear
  norm_map' := originalNativeLowerRoot_norm

theorem originalNativeLowerRootIsometry_apply (a : ℂ) :
    originalNativeLowerRootIsometry a = originalNativeLowerRoot a := rfl

theorem originalNativeJroot_lower (a : ℂ) :
    originalNativeJroot (originalNativeLowerRoot a) = originalNativeLowerRoot (Complex.I*a) := by
  apply nativeHilbertEquiv.injective
  rw [originalNativeJroot_apply,map_smul,actualModelBracket_hilbert]
  simp only [originalNativeH,originalNativeLowerRoot,LinearEquiv.apply_symm_apply]
  rw [← adjoint_eq_bracketCoordinates,diagonal_adjoint_lower]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [lowerRoot,root,rootFlip]
  · apply Complex.ext <;>
      simp [lowerRoot,root,rootFlip,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem actualModelBracket_self (a : AdjointModel) : actualModelBracket a a = 0 := by
  apply Subtype.ext
  change (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model a) -
    (AdjointFiber.toEnd SU2Model a).comp (AdjointFiber.toEnd SU2Model a) = 0
  exact sub_self _

theorem originalNativeJroot_Cartan : originalNativeJroot originalNativeH = 0 := by
  rw [originalNativeJroot_apply,actualModelBracket_self,smul_zero]

theorem originalNativeLowerRoot_neg (a : ℂ) :
    originalNativeLowerRoot (-a) = -originalNativeLowerRoot a := by
  change nativeHilbertEquiv.symm (lowerRootCLM (-a)) = -nativeHilbertEquiv.symm (lowerRootCLM a)
  rw [map_neg,map_neg]

theorem originalNativeJroot_sq_lower (a : ℂ) :
    originalNativeJroot (originalNativeJroot (originalNativeLowerRoot a)) = -originalNativeLowerRoot a := by
  rw [originalNativeJroot_lower,originalNativeJroot_lower]
  rw [← mul_assoc,Complex.I_mul_I,neg_one_mul,originalNativeLowerRoot_neg]

theorem originalNativeUnitRoot_Jnorm : ‖originalNativeJroot originalNativeUnitRoot‖ = 1 := by
  change ‖originalNativeJroot (originalNativeLowerRoot 1)‖ = 1
  rw [originalNativeJroot_lower,originalNativeLowerRoot_norm,mul_one]
  exact Complex.norm_I

theorem originalNativeUnitRoot_Jorthogonal :
    inner ℝ originalNativeUnitRoot (originalNativeJroot originalNativeUnitRoot) = 0 := by
  change inner ℝ (originalNativeLowerRoot 1) (originalNativeJroot (originalNativeLowerRoot 1)) = 0
  rw [originalNativeJroot_lower,mul_one]
  change inner ℝ (originalNativeLowerRootIsometry 1) (originalNativeLowerRootIsometry Complex.I) = 0
  rw [originalNativeLowerRootIsometry.inner_map_map]
  simp

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeJroot_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeJroot_Cartan
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeJroot_sq_lower
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG16.originalNativeUnitRoot_Jorthogonal
