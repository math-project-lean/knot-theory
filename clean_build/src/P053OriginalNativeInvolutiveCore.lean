import P053OriginalNativeGroupoid

/-!
An exactly involutive inverse on the unchanged raw arrow record.

The source and target contain the geometric data. Outside them, a partial
homeomorphism has two unconstrained total extensions, and the colour field
has another unconstrained total extension. The equivalence E reversibly
rearranges those extensions. On the entire actual inverse source, both the
coordinate map and colour map are exactly the ordinary physical inverse.
Applying this operation twice restores every total coordinate and colour
value, including those outside the domains. No arrow is discarded or
identified with another arrow.

This core lemma exposes E; the separate actual wrapper constructs E from
the cardinalities of the literal finite-dimensional model and colour space.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (E : Model 4 ≃ Model 4 ×
  (ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel))

/-- Reversible total extensions of the actual inverse partial homeomorphism. -/
def originalNativeInvolutiveChange (F : OriginalNativeArrow S) :
    OpenPartialHomeomorph (Model 4) (Model 4) := by
  classical
  exact {
    toFun := fun y => if y ∈ F.change.target then F.change.symm y
      else (E (F.change.symm y)).1
    invFun := fun x => if x ∈ F.change.source then F.change x
      else E.symm (F.change x, F.linear x)
    source := F.change.target
    target := F.change.source
    map_source' := by
      intro y hy
      simpa only [ite_eq_left hy] using F.change.map_target hy
    map_target' := by
      intro x hx
      simpa only [ite_eq_left hx] using F.change.map_source hx
    left_inv' := by
      intro y hy
      simp only [ite_eq_left hy, ite_eq_left (F.change.map_target hy), F.change.right_inv hy]
    right_inv' := by
      intro x hx
      simp only [ite_eq_left hx, ite_eq_left (F.change.map_source hx), F.change.left_inv hx]
    open_source := F.change.open_target
    open_target := F.change.open_source
    continuousOn_toFun := F.change.continuousOn_symm.congr (fun y hy => ite_eq_left hy)
    continuousOn_invFun := F.change.continuousOn.congr (fun x hx => ite_eq_left hx) }

/-- The ordinary inverse colour map on the full target, and reversible
bookkeeping only outside that target. -/
def originalNativeInvolutiveLinear (F : OriginalNativeArrow S) (y : Model 4) :
    ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel := by
  classical
  exact if y ∈ F.change.target then (F.linear (F.change.symm y)).symm
    else (E (F.change.symm y)).2

@[simp] theorem originalNativeInvolutiveChange_source (F : OriginalNativeArrow S) :
    (originalNativeInvolutiveChange S E F).source = F.change.target := rfl

@[simp] theorem originalNativeInvolutiveChange_target (F : OriginalNativeArrow S) :
    (originalNativeInvolutiveChange S E F).target = F.change.source := rfl

theorem originalNativeInvolutiveChange_apply (F : OriginalNativeArrow S)
    (y : Model 4) (hy : y ∈ F.change.target) :
    originalNativeInvolutiveChange S E F y = F.change.symm y := by
  classical
  exact ite_eq_left hy

theorem originalNativeInvolutiveChange_symm_apply (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    (originalNativeInvolutiveChange S E F).symm x = F.change x := by
  classical
  exact ite_eq_left hx

theorem originalNativeInvolutiveLinear_apply (F : OriginalNativeArrow S)
    (y : Model 4) (hy : y ∈ F.change.target) :
    originalNativeInvolutiveLinear S E F y = (F.linear (F.change.symm y)).symm := by
  classical
  exact ite_eq_left hy

/-- An actual arrow, retaining the exact inverse domains and physical maps. -/
def originalNativeInvolutiveInverseWith (F : OriginalNativeArrow S) : OriginalNativeArrow S where
  sourceChart := F.targetChart
  targetChart := F.sourceChart
  change := originalNativeInvolutiveChange S E F
  source_subset := F.target_subset
  target_subset := F.source_subset
  smooth := F.smooth_inverse.congr (originalNativeInvolutiveChange_apply S E F)
  smooth_inverse := F.smooth.congr (originalNativeInvolutiveChange_symm_apply S E F)
  base_agreement := by
    intro y hy
    rw [originalNativeInvolutiveChange_apply S E F y hy]
    have h := F.base_agreement (F.change.symm y) (F.change.map_target hy)
    rw [F.change.right_inv hy] at h
    exact h.symm
  linear := originalNativeInvolutiveLinear S E F
  linear_smooth := by
    apply (originalNativeInverseArrow S F).linear_smooth.congr
    intro y hy
    rw [originalNativeInvolutiveLinear_apply S E F y hy]
    rfl
  linear_inverse_smooth := by
    apply (originalNativeInverseArrow S F).linear_inverse_smooth.congr
    intro y hy
    rw [originalNativeInvolutiveLinear_apply S E F y hy]
    rfl
  actual_transition := by
    intro z w hz hw hb T
    rw [originalNativeInvolutiveLinear_apply S E F z.val hz]
    apply (originalNativeInverseArrow S F).actual_transition z w hz _ hb T
    exact hw.trans (originalNativeInvolutiveChange_apply S E F z.val hz)

/-- Extensionality includes both total coordinate functions and every total
colour value; it is stronger than equality merely on the source. -/
theorem originalNativeArrow_total_ext {F G : OriginalNativeArrow S}
    (hs : F.sourceChart = G.sourceChart) (ht : F.targetChart = G.targetChart)
    (hc : F.change = G.change) (hl : F.linear = G.linear) : F = G := by
  cases F
  cases G
  cases hs
  cases ht
  cases hc
  cases hl
  rfl

theorem originalNativeInvolutiveInverseWith_double_forward (F : OriginalNativeArrow S)
    (x : Model 4) :
    (originalNativeInvolutiveInverseWith S E
      (originalNativeInvolutiveInverseWith S E F)).change x = F.change x := by
  classical
  by_cases hx : x ∈ F.change.source
  · change (if x ∈ F.change.source then _ else _) = _
    simp only [ite_eq_left hx]
    exact originalNativeInvolutiveChange_symm_apply S E F x hx
  · change (if x ∈ F.change.source then _ else _) = _
    simp only [ite_eq_right hx]
    change (E (if x ∈ F.change.source then F.change x
      else E.symm (F.change x, F.linear x))).1 = _
    rw [ite_eq_right hx, E.apply_symm_apply]

theorem originalNativeInvolutiveInverseWith_double_backward (F : OriginalNativeArrow S)
    (y : Model 4) :
    (originalNativeInvolutiveInverseWith S E
      (originalNativeInvolutiveInverseWith S E F)).change.symm y = F.change.symm y := by
  classical
  by_cases hy : y ∈ F.change.target
  · change (if y ∈ F.change.target then _ else _) = _
    simp only [ite_eq_left hy]
    exact originalNativeInvolutiveChange_apply S E F y hy
  · change (if y ∈ F.change.target then _ else _) = _
    simp only [ite_eq_right hy]
    change E.symm ((if y ∈ F.change.target then F.change.symm y
      else (E (F.change.symm y)).1),
      (if y ∈ F.change.target then (F.linear (F.change.symm y)).symm
      else (E (F.change.symm y)).2)) = _
    simp only [ite_eq_right hy, Prod.mk.eta, E.symm_apply_apply]

theorem originalNativeInvolutiveInverseWith_double_linear (F : OriginalNativeArrow S)
    (x : Model 4) :
    (originalNativeInvolutiveInverseWith S E
      (originalNativeInvolutiveInverseWith S E F)).linear x = F.linear x := by
  classical
  by_cases hx : x ∈ F.change.source
  · change (if x ∈ F.change.source then _ else _) = _
    simp only [ite_eq_left hx]
    change (originalNativeInvolutiveLinear S E F
      ((originalNativeInvolutiveChange S E F).symm x)).symm = F.linear x
    rw [originalNativeInvolutiveChange_symm_apply S E F x hx,
      originalNativeInvolutiveLinear_apply S E F (F.change x) (F.change.map_source hx),
      F.change.left_inv hx, LinearIsometryEquiv.symm_symm]
  · change (if x ∈ F.change.source then _ else _) = _
    simp only [ite_eq_right hx]
    change (E (if x ∈ F.change.source then F.change x
      else E.symm (F.change x, F.linear x))).2 = _
    rw [ite_eq_right hx, E.apply_symm_apply]

/-- Literal record involutivity, including all off-domain total extensions. -/
theorem originalNativeInvolutiveInverseWith_involutive :
    Function.Involutive (originalNativeInvolutiveInverseWith S E) := by
  intro F
  apply originalNativeArrow_total_ext S
    (F := originalNativeInvolutiveInverseWith S E (originalNativeInvolutiveInverseWith S E F))
    (G := F) rfl rfl
  · apply OpenPartialHomeomorph.ext
    · exact originalNativeInvolutiveInverseWith_double_forward S E F
    · exact originalNativeInvolutiveInverseWith_double_backward S E F
    · rfl
  · exact funext (originalNativeInvolutiveInverseWith_double_linear S E F)

theorem originalNativeInvolutiveInverseWith_mem (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    F.change x ∈ (originalNativeInvolutiveInverseWith S E F).change.source :=
  F.change.map_source hx

theorem originalNativeInvolutiveInverseWith_apply (F : OriginalNativeArrow S)
    (x : Model 4) (hx : x ∈ F.change.source) :
    (originalNativeInvolutiveInverseWith S E F).change (F.change x) = x := by
  change originalNativeInvolutiveChange S E F (F.change x) = x
  rw [originalNativeInvolutiveChange_apply S E F (F.change x) (F.change.map_source hx)]
  exact F.change.left_inv hx

#print axioms originalNativeInvolutiveInverseWith
#print axioms originalNativeInvolutiveInverseWith_involutive
#print axioms originalNativeInvolutiveInverseWith_mem
#print axioms originalNativeInvolutiveInverseWith_apply

end KnotHolonomy.P002I02
