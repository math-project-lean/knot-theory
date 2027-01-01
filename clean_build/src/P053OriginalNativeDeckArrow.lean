import KnotHolonomy.P002I02.OriginalNativeAdjoint

/-! The literal original cyclic deck operation as an actual arrow on its
entire original chart domain. Its colour map is the already derived original
isotropy, with physical fibre readback. No new atlas law is assumed. -/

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
open KnotHolonomy.ContractRevision20261117.SourceForward0306

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- The original global linear rotation restricted to the invariant full
domain, with the actual negative group element as its inverse. -/
def originalNativeDeckChange (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) : OpenPartialHomeomorph (Model 4) (Model 4) where
  toFun := originalNativeDeck S i g
  invFun := originalNativeDeck S i (-g)
  source := originalNativeDomain S i
  target := originalNativeDomain S i
  map_source' := originalNativeDeck_mem S i g
  map_target' := originalNativeDeck_mem S i (-g)
  left_inv' := by
    intro x _
    rw [← originalNativeDeck_add, neg_add_cancel, originalNativeDeck_zero]
  right_inv' := by
    intro x _
    rw [← originalNativeDeck_add, add_neg_cancel, originalNativeDeck_zero]
  open_source := originalNativeDomain_open S i
  open_target := originalNativeDomain_open S i
  continuousOn_toFun := (originalNativeDeck S i g).continuous.continuousOn
  continuousOn_invFun := (originalNativeDeck S i (-g)).continuous.continuousOn

/-- Exact deck arrow. All singular axes are retained in the domain. -/
def originalNativeDeckArrow (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) : OriginalNativeArrow S where
  sourceChart := i
  targetChart := i
  change := originalNativeDeckChange S i g
  source_subset := subset_rfl
  target_subset := subset_rfl
  smooth := originalNativeDeck_smooth S i g
  smooth_inverse := originalNativeDeck_smooth S i (-g)
  base_agreement := fun x _ => originalNativeDeck_projection S i g x
  linear := fun _ => originalNativeColourDeck S i g
  linear_smooth := contDiffOn_const
  linear_inverse_smooth := contDiffOn_const
  actual_transition := by
    intro z w _ hw _ T
    have hw' : w = originalNativeDeckPoint S i g z := Subtype.ext hw
    subst w
    exact (originalNativeColourDeck_actual S i g z T).symm

@[simp] theorem originalNativeDeckArrow_source (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) :
    (originalNativeAtlas S).sourceChart (originalNativeDeckArrow S i g) = i := rfl

@[simp] theorem originalNativeDeckArrow_target (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) :
    (originalNativeAtlas S).targetChart (originalNativeDeckArrow S i g) = i := rfl

@[simp] theorem originalNativeDeckArrow_domain (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) :
    (originalNativeAtlas S).arrowDomain (originalNativeDeckArrow S i g) =
      (originalNativeAtlas S).domain i := rfl

@[simp] theorem originalNativeDeckArrow_apply (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4) :
    (originalNativeAtlas S).arrow (originalNativeDeckArrow S i g) x =
      (originalNativeAtlas S).deck i g x := rfl

@[simp] theorem originalNativeDeckArrow_linear (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4) :
    (originalNativeDeckArrow S i g).linear x = originalNativeColourDeck S i g := rfl

/-- The exact derivative calibration, not only pointwise coordinate equality. -/
theorem originalNativeDeckArrow_derivative (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4)
    (hx : x ∈ originalNativeDomain S i) :
    (originalNativeAtlas S).derivative (originalNativeDeckArrow S i g) x =
      (originalNativeAtlas S).deckDerivative i g x := by
  apply ContinuousLinearEquiv.ext
  funext v
  have h := originalNativeArrowDerivative_eq S (originalNativeDeckArrow S i g) x hx
  have hg := originalNativeDeck_derivative S i g x hx
  exact congrArg (fun f : Model 4 →L[ℝ] Model 4 => f v) (h.trans hg.symm)

/-- The actual native colour calibration is definitional for this arrow. -/
theorem originalNativeDeckArrow_transition (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x : Model 4) :
    (originalNativeAdjoint S).transition (originalNativeDeckArrow S i g) x =
      (originalNativeAdjoint S).deck i g := rfl

/-- Literal integer readback of both original coordinates and isotropy. -/
theorem originalNativeDeckArrow_integer (p : Completion.Surface d) (k : ℤ) (x : Model 4) :
    (originalNativeDeckArrow S (Sum.inl p) (k : ZMod nu)).change x =
      ASDAdjoint.deckCoordinates nu k x ∧
    (originalNativeDeckArrow S (Sum.inl p) (k : ZMod nu)).linear x =
      (S.atlas.charts p).isotropy k :=
  ⟨originalNativeDeckLinear_intCast nu k x, originalNativeColourDeck_intCast S p k⟩

/-- Physical fibre equality on the unchanged original deck arrow. -/
theorem originalNativeDeckArrow_actual (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (z : OriginalNativeOffAxis S i)
    (T : ASDAdjoint.Fiber S.bundle (originalNativePoint S i z)) :
    (originalNativeDeckArrow S i g).linear z.val (originalNativeFrame S i z T) =
      originalNativeFrame S i (originalNativeDeckPoint S i g z)
        ((originalNativeDeckPoint_base S i g z).symm ▸ T) :=
  (originalNativeColourDeck_actual S i g z T).symm

#print axioms originalNativeDeckChange
#print axioms originalNativeDeckArrow
#print axioms originalNativeDeckArrow_derivative
#print axioms originalNativeDeckArrow_transition
#print axioms originalNativeDeckArrow_integer
#print axioms originalNativeDeckArrow_actual

end KnotHolonomy.P002I02
