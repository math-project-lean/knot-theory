import P030W04CompletionUnitary

/-! Exact completion of a physically prescribed core inclusion. The form is
pulled back through the literal linear inclusion, and its completion is
proved linearly isometric ONTO the closure of that core inside the unchanged
ambient I03 completion. Thus a restricted physical source is not assigned a
new, unrelated norm merely to get a density statement. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open Set Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P039SignedCompletion
open NativeFiniteJets NativeTargetJets NativeSobolevCompletion
universe u v
variable {E : Type u} {F : Type v}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (form : PreInnerProductSpace.Core ℝ F) (L : E →ₗ[ℝ] F)

/-- Literal I02 pullback through the signed full-core inclusion. -/
abbrev restrictedForm := pullbackPreInner form L

def quotientInclusion :
    constructedNullQuotient (restrictedForm form L) →ₗᵢ[ℝ] constructedNullQuotient form where
  __ := P030W04Completion.quotientLinearMap (restrictedForm form L) form L (fun _ => rfl)
  norm_map' := by
    intro q
    obtain ⟨s,rfl⟩ := constructedQuotientLinearMap_surjective (restrictedForm form L) q
    change ‖constructedQuotientMap form (L s)‖ =
      ‖constructedQuotientMap (restrictedForm form L) s‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [constructedQuotientMap_norm_sq,constructedQuotientMap_norm_sq]
    rfl

/-- Genuine I03 completion map, still into the ORIGINAL ambient completion. -/
def completedInclusion :
    completedCore (restrictedForm form L) →ₗᵢ[ℝ] completedCore form :=
  (quotientInclusion form L).completion

@[simp] theorem completedInclusion_core (s : E) :
    completedInclusion form L (coreInsertion (restrictedForm form L) s) =
      coreInsertion form (L s) := by
  exact UniformSpace.Completion.map_coe (quotientInclusion form L).isometry.uniformContinuous
    (constructedQuotientMap (restrictedForm form L) s)

/-- The closure is formed INSIDE the existing ambient Hilbert space. -/
def originalCoreClosure : Submodule ℝ (completedCore form) :=
  ((coreInsertion form).comp L).range.topologicalClosure

theorem completedInclusion_mem_closure (x : completedCore (restrictedForm form L)) :
    completedInclusion form L x ∈ originalCoreClosure form L := by
  have hcore : Set.range (coreInsertion (restrictedForm form L)) ⊆
      (completedInclusion form L) ⁻¹' (originalCoreClosure form L : Set (completedCore form)) := by
    rintro _ ⟨s,rfl⟩
    change completedInclusion form L (coreInsertion (restrictedForm form L) s) ∈
      originalCoreClosure form L
    rw [completedInclusion_core]
    exact subset_closure ⟨s,rfl⟩
  exact closure_minimal hcore
    ((((coreInsertion form).comp L).range.isClosed_topologicalClosure).preimage
      (completedInclusion form L).continuous)
    (coreInsertion_denseRange (restrictedForm form L) x)

def completedIntoOriginalClosure :
    completedCore (restrictedForm form L) →ₗᵢ[ℝ] originalCoreClosure form L where
  toFun x := ⟨completedInclusion form L x,completedInclusion_mem_closure form L x⟩
  map_add' x y := Subtype.ext ((completedInclusion form L).map_add x y)
  map_smul' r x := Subtype.ext ((completedInclusion form L).map_smul r x)
  norm_map' x := (completedInclusion form L).norm_map x

theorem completedIntoOriginalClosure_surjective :
    Surjective (completedIntoOriginalClosure form L) := by
  intro y
  have hs : Set.range ((coreInsertion form).comp L) ⊆
      Set.range (completedInclusion form L) := by
    rintro _ ⟨s,rfl⟩
    exact ⟨coreInsertion (restrictedForm form L) s,completedInclusion_core form L s⟩
  have hc : IsClosed (Set.range (completedInclusion form L)) :=
    (completedInclusion form L).isometry.isClosedEmbedding.isClosed_range
  have hy : y.val ∈ Set.range (completedInclusion form L) :=
    closure_minimal hs hc y.property
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩

/-- Linear isometry ONTO the original core closure, including the same norm,
null relation and physical core insertion. -/
def exactClosureIsometry :
    completedCore (restrictedForm form L) ≃ₗᵢ[ℝ] originalCoreClosure form L :=
  LinearIsometryEquiv.ofSurjective (completedIntoOriginalClosure form L)
    (completedIntoOriginalClosure_surjective form L)

def originalClosureInsertion : E →ₗ[ℝ] originalCoreClosure form L :=
  (exactClosureIsometry form L).toLinearMap.comp
    (coreInsertion (restrictedForm form L))

@[simp] theorem originalClosureInsertion_readback (s : E) :
    (originalClosureInsertion form L s).val = coreInsertion form (L s) :=
  completedInclusion_core form L s

theorem originalClosureInsertion_norm_sq (s : E) :
    ‖originalClosureInsertion form L s‖^2 = form.inner (L s) (L s) := by
  rw [show ‖originalClosureInsertion form L s‖ =
    ‖coreInsertion (restrictedForm form L) s‖ from
    (exactClosureIsometry form L).norm_map _]
  exact coreInsertion_norm_sq (restrictedForm form L) s

theorem originalClosureInsertion_denseRange : DenseRange (originalClosureInsertion form L) :=
  (exactClosureIsometry form L).surjective.denseRange.comp
    (coreInsertion_denseRange (restrictedForm form L))
    (exactClosureIsometry form L).continuous

#print axioms exactClosureIsometry
#print axioms originalClosureInsertion_readback
#print axioms originalClosureInsertion_norm_sq
#print axioms originalClosureInsertion_denseRange
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P039SignedCompletion
