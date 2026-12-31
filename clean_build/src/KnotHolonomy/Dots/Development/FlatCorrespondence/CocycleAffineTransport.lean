import KnotHolonomy.Dots.Development.FlatCorrespondence.CocycleLocalPrimitives

/-!
# Actual affine transport of a native group cocycle

The action and chronological laws follow from the existing genuine cocycle and
native fundamental-groupoid equations. No independent path-functor carrier is
introduced. Local constancy will identify this transport with the actual cover.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance affineTransportSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

section Group
variable {G : Type} [Group G] (ρ : G →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))

/-- The genuine affine action associated to the actual native group cocycle. -/
def cocycleAffineAction (g : G) (v : su2) : su2 := adjointLinear (ρ g) v + c g

@[simp] theorem cocycleAffineAction_one (v : su2) : cocycleAffineAction ρ c 1 v = v := by
  simp [cocycleAffineAction, adjointLinear_one]

/-- The native cocycle convention gives this exact order of composition. -/
theorem cocycleAffineAction_mul (g h : G) (v : su2) :
    cocycleAffineAction ρ c (g * h) v = cocycleAffineAction ρ c g (cocycleAffineAction ρ c h v) := by
  have hc := (groupCohomology.mem_cocycles₁_iff c).mp c.property g h
  simp only [cocycleAffineAction, map_mul, adjointLinear_mul, Module.End.mul_apply, hc, map_add]
  change adjointLinear (ρ g) (adjointLinear (ρ h) v) +
    (adjointLinear (ρ g) (c h) + c g) =
    (adjointLinear (ρ g) (adjointLinear (ρ h) v) + adjointLinear (ρ g) (c h)) + c g
  exact (add_assoc _ _ _).symm

end Group

variable {M : Type} [TopologicalSpace M] {ι : Type*} {b : M}
  (C : SimplyConnectedOpenCover M ι) (p : (x : M) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup M b →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))

/-- The actual native loop identity underlying local frame transport, without
any artificial topology on the fundamental group itself. -/
theorem frameChangeLoop_transport_path (i : ι) {x y : M}
    (hx : x ∈ C.baseSet i) (hy : y ∈ C.baseSet i)
    (γ : Path x y) (hγ : ∀ t, γ t ∈ C.baseSet i) :
    frameChangeLoop (bundlePathFrame C p y) (localFrameAt p (C.simplyConnected i) y) *
      basedLoop (bundlePathFrame C p) (Path.Homotopic.Quotient.mk γ) =
    frameChangeLoop (bundlePathFrame C p x) (localFrameAt p (C.simplyConnected i) x) := by
  have hh : localFrameAt p (C.simplyConnected i) y =
      (localFrameAt p (C.simplyConnected i) x).trans (Path.Homotopic.Quotient.mk γ) := by
    rw [localFrameAt_of_mem p _ hy, localFrameAt_of_mem p _ hx]
    exact localPathFrame_append p _ hx hy γ hγ
  have hl : basedLoop (localFrameAt p (C.simplyConnected i)) (Path.Homotopic.Quotient.mk γ) = 1 := by
    unfold basedLoop
    rw [← hh, Path.Homotopic.Quotient.trans_symm]
    rfl
  have he := representationTransport_change_frames (MonoidHom.id (FundamentalGroup M b))
    (bundlePathFrame C p) (localFrameAt p (C.simplyConnected i)) (Path.Homotopic.Quotient.mk γ)
  change frameChangeLoop (bundlePathFrame C p y) (localFrameAt p (C.simplyConnected i) y) *
      basedLoop (bundlePathFrame C p) (Path.Homotopic.Quotient.mk γ) =
    basedLoop (localFrameAt p (C.simplyConnected i)) (Path.Homotopic.Quotient.mk γ) *
      frameChangeLoop (bundlePathFrame C p x) (localFrameAt p (C.simplyConnected i) x) at he
  rw [hl, one_mul] at he
  exact he

/-- Actual affine transport on genuine endpoint-relative native path classes. -/
def cocycleAffineTransport {a z : M} (γ : Path.Homotopic.Quotient a z) (v : su2) : su2 :=
  cocycleAffineAction ρ c (basedLoop (bundlePathFrame C p) γ) v

@[simp] theorem cocycleAffineTransport_refl (x : M) (v : su2) :
    cocycleAffineTransport C p ρ c (Path.Homotopic.Quotient.refl x) v = v := by
  rw [cocycleAffineTransport, basedLoop_refl, cocycleAffineAction_one]

/-- Genuine chronology is later affine transport composed on the left. -/
theorem cocycleAffineTransport_trans {a y z : M}
    (γ : Path.Homotopic.Quotient a y) (η : Path.Homotopic.Quotient y z) (v : su2) :
    cocycleAffineTransport C p ρ c (γ.trans η) v =
      cocycleAffineTransport C p ρ c η (cocycleAffineTransport C p ρ c γ v) := by
  simp only [cocycleAffineTransport, basedLoop_trans, cocycleAffineAction_mul]

/-- Actual endpoint casts do not alter the native loop or affine transport. -/
theorem cocycleAffineTransport_cast {a z a' z' : M} (γ : Path.Homotopic.Quotient a z)
    (ha : a' = a) (hz : z' = z) (v : su2) :
    cocycleAffineTransport C p ρ c (γ.cast ha hz) v = cocycleAffineTransport C p ρ c γ v := by
  subst a'; subst z'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

end KnotHolonomy.Dots.Development.FlatCorrespondence
