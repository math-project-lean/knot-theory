import P053FramedMultilinearPullback

/-! Pointwise tensor descent through the actual colour and tangent
frames. The signed coefficient law and the derivative law are used in
every tensor slot; no averaging or support assumption is hidden here. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 120000
namespace P053.SignedTensorDescent
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (q : ℕ)

def physical (H : V ≃L[ℝ] W) (J : E ≃L[ℝ] E)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W :=
  H.toContinuousLinearMap.compContinuousMultilinearMap
    (a.compContinuousLinearMap (fun _ => J.symm.toContinuousLinearMap))

def localValue (H : V ≃L[ℝ] W) (J : E ≃L[ℝ] E)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V :=
  H.symm.toContinuousLinearMap.compContinuousMultilinearMap
    (a.compContinuousLinearMap (fun _ => J.toContinuousLinearMap))

theorem physical_localValue (H : V ≃L[ℝ] W) (J : E ≃L[ℝ] E)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) W) :
    physical q H J (localValue q H J a) = a := by
  apply ContinuousMultilinearMap.ext
  intro v
  change H (H.symm (a (fun j => J (J.symm (v j))))) = a v
  simp only [ContinuousLinearEquiv.apply_symm_apply]

theorem localValue_physical (H : V ≃L[ℝ] W) (J : E ≃L[ℝ] E)
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) :
    localValue q H J (physical q H J a) = a := by
  apply ContinuousMultilinearMap.ext
  intro v
  change H.symm (H (a (fun j => J.symm (J (v j))))) = a v
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem equal_of_actual_signed_slots
    (H₀ H₁ : V ≃L[ℝ] W) (J₀ J₁ D : E ≃L[ℝ] E) (rho : V ≃L[ℝ] V)
    (a₀ a₁ : ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V)
    (hcolour : ∀ v, H₁ (rho v) = H₀ v)
    (htangent : ∀ v, J₁ (D v) = J₀ v)
    (hslots : ∀ v : Fin q → E, a₁ (fun j => D (v j)) = rho (a₀ v)) :
    physical q H₁ J₁ a₁ = physical q H₀ J₀ a₀ := by
  have hinv (v : E) : J₁.symm v = D (J₀.symm v) := by
    apply J₁.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,htangent,
      ContinuousLinearEquiv.apply_symm_apply]
  apply ContinuousMultilinearMap.ext
  intro v
  change H₁ (a₁ (fun j => J₁.symm (v j))) = H₀ (a₀ (fun j => J₀.symm (v j)))
  simp_rw [hinv]
  rw [hslots,hcolour]

#print axioms physical_localValue
#print axioms localValue_physical
#print axioms equal_of_actual_signed_slots
end P053.SignedTensorDescent
