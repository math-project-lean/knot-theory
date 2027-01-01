import KnotHolonomy.Dots.Development.ImmersedCobordism.RealTwoFormWedge
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03RetainedExteriorDerivative
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
open KnotHolonomy.Dots.Development.ImmersedCobordism
section
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]

def complexWedge₂₂ (A B : E [⋀^Fin 2]→L[ℝ] ℂ) : E [⋀^Fin 4]→L[ℝ] ℂ := by
  let ar := Complex.reCLM.compContinuousAlternatingMap A
  let ai := Complex.imCLM.compContinuousAlternatingMap A
  let br := Complex.reCLM.compContinuousAlternatingMap B
  let bi := Complex.imCLM.compContinuousAlternatingMap B
  exact Complex.ofRealCLM.compContinuousAlternatingMap
      (realTwoFormWedge ar br - realTwoFormWedge ai bi) +
    Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap
      (realTwoFormWedge ar bi + realTwoFormWedge ai br)

theorem complexWedge₂₂_apply (A B : E [⋀^Fin 2]→L[ℝ] ℂ) (v : Fin 4 → E) :
    complexWedge₂₂ A B v =
      A ![v 0,v 1] * B ![v 2,v 3] - A ![v 0,v 2] * B ![v 1,v 3] + A ![v 0,v 3] * B ![v 1,v 2] +
        A ![v 2,v 3] * B ![v 0,v 1] - A ![v 1,v 3] * B ![v 0,v 2] + A ![v 1,v 2] * B ![v 0,v 3] := by
  unfold complexWedge₂₂
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply]
  apply Complex.ext
  · simp [realTwoFormWedge_apply,Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.smul_re]
    ring
  · simp [realTwoFormWedge_apply,Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.smul_im]
    ring

theorem complexWedge₂₂_comm (A B : E [⋀^Fin 2]→L[ℝ] ℂ) :
    complexWedge₂₂ A B = complexWedge₂₂ B A := by
  ext v
  simp only [complexWedge₂₂_apply]
  ring

theorem complexWedge₂₂_conj (A B : E [⋀^Fin 2]→L[ℝ] ℂ) :
    Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap (complexWedge₂₂ A B) =
      complexWedge₂₂
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap A)
        (Complex.conjCLE.toContinuousLinearMap.compContinuousAlternatingMap B) := by
  ext v
  change star (complexWedge₂₂ A B v) = _
  rw [complexWedge₂₂_apply,complexWedge₂₂_apply]
  simp [map_add,map_sub,map_mul]

theorem complexWedge₂₂_comp {E' : Type*} [AddCommGroup E'] [TopologicalSpace E'] [Module ℝ E']
    (A B : E [⋀^Fin 2]→L[ℝ] ℂ) (L : E' →L[ℝ] E) :
    (complexWedge₂₂ A B).compContinuousLinearMap L =
      complexWedge₂₂ (A.compContinuousLinearMap L) (B.compContinuousLinearMap L) := by
  ext v
  change complexWedge₂₂ A B (L ∘ v) = _
  rw [complexWedge₂₂_apply,complexWedge₂₂_apply]
  have H (Q : E [⋀^Fin 2]→L[ℝ] ℂ) (i j : Fin 4) :
      (Q.compContinuousLinearMap L) ![v i,v j] = Q ![L (v i),L (v j)] := by
    apply congrArg Q
    funext a
    fin_cases a <;> rfl
  simp only [H,Function.comp_apply]

end
#print axioms complexWedge₂₂_conj
#print axioms complexWedge₂₂_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
