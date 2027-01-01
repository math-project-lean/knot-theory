import P036OriginalTargetSpace
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function
open scoped Topology
namespace KnotHolonomy.P036CompletionExtension
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (form : PreInnerProductSpace.Core ℝ E)
  (f : E →ₗ[ℝ] F) (hEnergy : ∀ x, ‖f x‖^2 = form.inner x x)

/-- Internal descent through the exact already constructed null relation.
The actual P036 caller supplies its concrete physical core map and proved energy law. -/
def quotientFunction : constructedNullQuotient form → F :=
  fun q => Quotient.liftOn q f (by
    intro a b hab
    have heq : constructedQuotientMap form a = constructedQuotientMap form b :=
      Quotient.sound hab
    have hz := (constructedQuotientMap_eq_iff form a b).mp heq
    have hfz : ‖f (a-b)‖^2 = 0 := by
      rw [hEnergy, ← constructedSeminorm_sq form (a-b), hz]
      norm_num
    have hzero : f (a-b) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hfz)
    rw [map_sub] at hzero
    exact sub_eq_zero.mp hzero)

def quotientLinear : constructedNullQuotient form →ₗ[ℝ] F where
  toFun := quotientFunction form f hEnergy
  map_add' := by
    intro q r
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective form q
    obtain ⟨b,rfl⟩ := constructedQuotientLinearMap_surjective form r
    rw [← (constructedQuotientLinearMap form).map_add]
    exact f.map_add a b
  map_smul' := by
    intro c q
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective form q
    rw [← (constructedQuotientLinearMap form).map_smul]
    exact f.map_smul c a

def quotientIsometry : constructedNullQuotient form →ₗᵢ[ℝ] F where
  __ := quotientLinear form f hEnergy
  norm_map' := by
    intro q
    obtain ⟨a,rfl⟩ := constructedQuotientLinearMap_surjective form q
    change ‖f a‖ = ‖constructedQuotientMap form a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [constructedQuotientMap_norm_sq]
    exact hEnergy a

@[simp] theorem quotientIsometry_core (x : E) :
    quotientIsometry form f hEnergy (constructedQuotientLinearMap form x) = f x := rfl

variable [CompleteSpace F]

def extension : completedCore form →ₗᵢ[ℝ] F where
  toFun := UniformSpace.Completion.extension (quotientIsometry form f hEnergy)
  map_add' := by
    intro x y
    refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
    · exact isClosed_eq
        ((UniformSpace.Completion.continuous_extension).comp (continuous_fst.add continuous_snd))
        ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
          (UniformSpace.Completion.continuous_extension.comp continuous_snd))
    · intro a b
      rw [← UniformSpace.Completion.coe_add,
        UniformSpace.Completion.extension_coe (quotientIsometry form f hEnergy).isometry.uniformContinuous,
        UniformSpace.Completion.extension_coe (quotientIsometry form f hEnergy).isometry.uniformContinuous,
        UniformSpace.Completion.extension_coe (quotientIsometry form f hEnergy).isometry.uniformContinuous]
      exact (quotientIsometry form f hEnergy).map_add a b
  map_smul' := by
    intro c x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · have hg : Continuous (UniformSpace.Completion.extension
          (quotientIsometry form f hEnergy)) := UniformSpace.Completion.continuous_extension
      have hs : Continuous (fun a : completedCore form => c • a) :=
        continuous_id.const_smul c
      exact isClosed_eq (hg.comp hs) (hg.const_smul c)
    · intro a
      rw [← UniformSpace.Completion.coe_smul,
        UniformSpace.Completion.extension_coe (quotientIsometry form f hEnergy).isometry.uniformContinuous,
        UniformSpace.Completion.extension_coe (quotientIsometry form f hEnergy).isometry.uniformContinuous]
      exact (quotientIsometry form f hEnergy).map_smul c a
  norm_map' := by
    intro x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_extension) continuous_norm
    · intro a
      change ‖UniformSpace.Completion.extension (quotientIsometry form f hEnergy)
        (a : UniformSpace.Completion (constructedNullQuotient form))‖ =
          ‖(a : UniformSpace.Completion (constructedNullQuotient form))‖
      rw [UniformSpace.Completion.extension_coe
        (quotientIsometry form f hEnergy).isometry.uniformContinuous, UniformSpace.Completion.norm_coe]
      exact (quotientIsometry form f hEnergy).norm_map a

theorem extension_core (x : E) :
    extension form f hEnergy (coreInsertion form x) = f x :=
  UniformSpace.Completion.extension_coe
    (quotientIsometry form f hEnergy).isometry.uniformContinuous
    (constructedQuotientLinearMap form x)

theorem extension_range_closed : IsClosed (Set.range (extension form f hEnergy)) :=
  (extension form f hEnergy).isometry.isClosedEmbedding.isClosed_range

theorem extension_surjective_of_dense (hd : DenseRange f) :
    Function.Surjective (extension form f hEnergy) := by
  have hsub : Set.range f ⊆ Set.range (extension form f hEnergy) := by
    rintro y ⟨x,rfl⟩
    exact ⟨coreInsertion form x,extension_core form f hEnergy x⟩
  have hclosed := closure_minimal hsub (extension_range_closed form f hEnergy)
  intro y
  exact hclosed (hd y)

#print axioms quotientIsometry
#print axioms extension
#print axioms extension_core
#print axioms extension_range_closed
#print axioms extension_surjective_of_dense
end KnotHolonomy.P036CompletionExtension

