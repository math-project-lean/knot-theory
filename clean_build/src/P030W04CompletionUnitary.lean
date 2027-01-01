import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I03Exterior

/-! Exact completion of the original (-scalar, sqrt(2) SD) normalization.
The two carriers are the existing separated quotients and completions of
ordered and genuine half-exterior preinner forms. No transported replacement
norm or unrelated Hilbert carrier is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
open Set Function
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030W04Completion
open NativeFiniteJets NativeTargetJets NativeExteriorJets NativeSobolevCompletion

section QuotientTransport
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  (e : PreInnerProductSpace.Core ℝ E) (f : PreInnerProductSpace.Core ℝ F)
  (L : E →ₗ[ℝ] F) (hEnergy : ∀ a, f.inner (L a) (L a) = e.inner a a)

/-- Descent is through exactly the null relation computed from the two
original preinner forms; energy equality proves well-definedness. -/
def quotientFunction : constructedNullQuotient e → constructedNullQuotient f :=
  fun q => Quotient.liftOn q (fun a : E => constructedQuotientMap f (L a)) (by
    intro a b hab
    have heq : constructedQuotientMap e a = constructedQuotientMap e b := Quotient.sound hab
    have hzero : constructedSeminorm e (a - b) = 0 :=
      (constructedQuotientMap_eq_iff e a b).mp heq
    apply (constructedQuotientMap_eq_iff f (L a) (L b)).mpr
    have hsq : constructedSeminorm f (L (a - b)) ^ 2 = 0 := by
      rw [constructedSeminorm_sq, hEnergy, ← constructedSeminorm_sq e (a - b), hzero]
      norm_num
    have hn := sq_eq_zero_iff.mp hsq
    simpa only [map_sub] using hn)

@[simp] theorem quotientFunction_core (a : E) :
    quotientFunction e f L hEnergy (constructedQuotientMap e a) =
      constructedQuotientMap f (L a) := rfl

def quotientLinearMap : constructedNullQuotient e →ₗ[ℝ] constructedNullQuotient f where
  toFun := quotientFunction e f L hEnergy
  map_add' := by
    intro q r
    obtain ⟨a, rfl⟩ := constructedQuotientLinearMap_surjective e q
    obtain ⟨b, rfl⟩ := constructedQuotientLinearMap_surjective e r
    rw [← (constructedQuotientLinearMap e).map_add]
    change constructedQuotientMap f (L (a+b)) =
      constructedQuotientMap f (L a) + constructedQuotientMap f (L b)
    rw [map_add]
    exact (constructedQuotientLinearMap f).map_add (L a) (L b)
  map_smul' := by
    intro c q
    obtain ⟨a, rfl⟩ := constructedQuotientLinearMap_surjective e q
    rw [← (constructedQuotientLinearMap e).map_smul]
    change constructedQuotientMap f (L (c • a)) = c • constructedQuotientMap f (L a)
    rw [map_smul]
    exact (constructedQuotientLinearMap f).map_smul c (L a)

@[simp] theorem quotientLinearMap_core (a : E) :
    quotientLinearMap e f L hEnergy (constructedQuotientMap e a) =
      constructedQuotientMap f (L a) := rfl

end QuotientTransport

section QuotientEquivalence
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  (e : PreInnerProductSpace.Core ℝ E) (f : PreInnerProductSpace.Core ℝ F)
  (L : E ≃ₗ[ℝ] F) (hEnergy : ∀ a, f.inner (L a) (L a) = e.inner a a)

include hEnergy in
theorem inverse_energy (b : F) :
    e.inner (L.symm b) (L.symm b) = f.inner b b := by
  have h := hEnergy (L.symm b)
  rw [L.apply_symm_apply] at h
  exact h.symm

def quotientLinearEquiv : constructedNullQuotient e ≃ₗ[ℝ] constructedNullQuotient f where
  toFun := quotientLinearMap e f L.toLinearMap hEnergy
  invFun := quotientLinearMap f e L.symm.toLinearMap (inverse_energy e f L hEnergy)
  map_add' := (quotientLinearMap e f L.toLinearMap hEnergy).map_add
  map_smul' := (quotientLinearMap e f L.toLinearMap hEnergy).map_smul
  left_inv := by
    intro q
    obtain ⟨a, rfl⟩ := constructedQuotientLinearMap_surjective e q
    change constructedQuotientMap e (L.symm (L a)) = constructedQuotientMap e a
    rw [L.symm_apply_apply]
  right_inv := by
    intro q
    obtain ⟨b, rfl⟩ := constructedQuotientLinearMap_surjective f q
    change constructedQuotientMap f (L (L.symm b)) = constructedQuotientMap f b
    rw [L.apply_symm_apply]

def quotientLinearIsometryEquiv : constructedNullQuotient e ≃ₗᵢ[ℝ] constructedNullQuotient f where
  __ := quotientLinearEquiv e f L hEnergy
  norm_map' := by
    intro q
    obtain ⟨a, rfl⟩ := constructedQuotientLinearMap_surjective e q
    change ‖constructedQuotientMap f (L a)‖ = ‖constructedQuotientMap e a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [constructedQuotientMap_norm_sq, constructedQuotientMap_norm_sq, hEnergy]

@[simp] theorem quotientLinearIsometryEquiv_core (a : E) :
    quotientLinearIsometryEquiv e f L hEnergy (constructedQuotientMap e a) =
      constructedQuotientMap f (L a) := rfl

@[simp] theorem quotientLinearIsometryEquiv_inverse_core (b : F) :
    (quotientLinearIsometryEquiv e f L hEnergy).symm (constructedQuotientMap f b) =
      constructedQuotientMap e (L.symm b) := rfl

end QuotientEquivalence

section CompleteTransport
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Both directions are the genuine uniform completion maps. -/
def completeLinearIsometryEquiv (L : E ≃ₗᵢ[ℝ] F) :
    UniformSpace.Completion E ≃ₗᵢ[ℝ] UniformSpace.Completion F where
  toFun := L.toLinearIsometry.completion
  invFun := L.symm.toLinearIsometry.completion
  map_add' := L.toLinearIsometry.completion.map_add
  map_smul' := L.toLinearIsometry.completion.map_smul
  norm_map' := L.toLinearIsometry.completion.norm_map
  left_inv := by
    intro q
    change UniformSpace.Completion.map L.symm (UniformSpace.Completion.map L q) = q
    have h := congrFun (UniformSpace.Completion.map_comp
      L.symm.isometry.uniformContinuous L.isometry.uniformContinuous) q
    have hfun : (L.symm : F → E) ∘ (L : E → F) = id := funext L.symm_apply_apply
    rw [hfun, UniformSpace.Completion.map_id] at h
    exact h
  right_inv := by
    intro q
    change UniformSpace.Completion.map L (UniformSpace.Completion.map L.symm q) = q
    have h := congrFun (UniformSpace.Completion.map_comp
      L.isometry.uniformContinuous L.symm.isometry.uniformContinuous) q
    have hfun : (L : E → F) ∘ (L.symm : F → E) = id := funext L.apply_symm_apply
    rw [hfun, UniformSpace.Completion.map_id] at h
    exact h

@[simp] theorem completeLinearIsometryEquiv_coe (L : E ≃ₗᵢ[ℝ] F) (a : E) :
    completeLinearIsometryEquiv L (a : UniformSpace.Completion E) =
      (L a : UniformSpace.Completion F) := by
  change UniformSpace.Completion.map L (a : UniformSpace.Completion E) = _
  exact UniformSpace.Completion.map_coe L.isometry.uniformContinuous a

@[simp] theorem completeLinearIsometryEquiv_inverse_coe (L : E ≃ₗᵢ[ℝ] F) (b : F) :
    (completeLinearIsometryEquiv L).symm (b : UniformSpace.Completion F) =
      (L.symm b : UniformSpace.Completion E) := by
  change UniformSpace.Completion.map L.symm (b : UniformSpace.Completion F) = _
  exact UniformSpace.Completion.map_coe L.symm.isometry.uniformContinuous b

end CompleteTransport

section Normalization
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  (e : PreInnerProductSpace.Core ℝ E) (f : PreInnerProductSpace.Core ℝ F)

/-- The exact scalar minus and rank-two square-root factor on the same core. -/
def normalizationCoreEquiv : (E × F) ≃ₗ[ℝ] (E × F) where
  toFun := normalizeCore
  invFun p := (-p.1, (Real.sqrt 2)⁻¹ • p.2)
  map_add' := normalizeCore.map_add
  map_smul' := normalizeCore.map_smul
  left_inv := by
    intro p
    apply Prod.ext
    · exact neg_neg p.1
    · change (Real.sqrt 2)⁻¹ • (Real.sqrt 2 • p.2) = p.2
      rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_smul]
  right_inv := by
    intro p
    apply Prod.ext
    · exact neg_neg p.1
    · change Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • p.2) = p.2
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), one_smul]

theorem normalizationCoreEquiv_energy (p : E × F) :
    (genuineProductPreInner e f).inner (normalizationCoreEquiv p) (normalizationCoreEquiv p) =
      (productPreInner e f).inner p p := normalizeCore_energy e f p

/-- The isometry of the two exact computed null quotients. -/
def normalizationQuotient :
    constructedNullQuotient (productPreInner e f) ≃ₗᵢ[ℝ]
      constructedNullQuotient (genuineProductPreInner e f) :=
  quotientLinearIsometryEquiv (productPreInner e f) (genuineProductPreInner e f)
    normalizationCoreEquiv (normalizationCoreEquiv_energy e f)

/-- Completed ordered target to the exact half-exterior completion. -/
def completionNormalize :
    completedCore (productPreInner e f) ≃ₗᵢ[ℝ] completedCore (genuineProductPreInner e f) :=
  completeLinearIsometryEquiv (normalizationQuotient e f)

/-- Exact commutation with the existing original I03 core insertion. -/
theorem completionNormalize_core (p : E × F) :
    completionNormalize e f (coreInsertion (productPreInner e f) p) =
      coreInsertion (genuineProductPreInner e f) (normalizeCore p) := by
  exact completeLinearIsometryEquiv_coe (normalizationQuotient e f)
    (constructedQuotientMap (productPreInner e f) p)

theorem completionNormalize_inverse_core (p : E × F) :
    (completionNormalize e f).symm (coreInsertion (genuineProductPreInner e f) p) =
      coreInsertion (productPreInner e f) (-p.1, (Real.sqrt 2)⁻¹ • p.2) := by
  exact completeLinearIsometryEquiv_inverse_coe (normalizationQuotient e f)
    (constructedQuotientMap (genuineProductPreInner e f) p)

theorem completionNormalize_norm (p : completedCore (productPreInner e f)) :
    ‖completionNormalize e f p‖ = ‖p‖ := (completionNormalize e f).norm_map p

theorem completionNormalize_surjective : Function.Surjective (completionNormalize e f) :=
  (completionNormalize e f).surjective

#print axioms normalizationCoreEquiv
#print axioms completionNormalize
#print axioms completionNormalize_core
#print axioms completionNormalize_inverse_core
#print axioms completionNormalize_norm
end Normalization
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030W04Completion
