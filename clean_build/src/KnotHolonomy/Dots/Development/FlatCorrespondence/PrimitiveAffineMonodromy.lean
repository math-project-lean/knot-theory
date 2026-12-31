import KnotHolonomy.Dots.Development.FlatCorrespondence.AdjointDiscreteTransport

/-!
# The actual primitive covering has affine monodromy

The affine law is proved from differences of genuine native covering lifts.
The basepoint coordinate is explicitly conjugated by the full SU2 framing that
already recovers the original representation. Thus the linear action is exactly
Ad rho, with the chronological convention verified against the SU2 equality.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Bundle Filter
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance : Module ℝ su2 := (inferInstance : NormedSpace ℝ su2).toModule

@[simp] theorem adjointLinear_inv_apply_cancel (U : SU2) (v : su2) :
    adjointLinear U⁻¹ (adjointLinear U v) = v := by
  rw [← Module.End.mul_apply, ← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]
  rfl

@[simp] theorem adjointLinear_apply_inv_cancel (U : SU2) (v : su2) :
    adjointLinear U (adjointLinear U⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← adjointLinear_mul, mul_inv_cancel, adjointLinear_one]
  rfl

variable {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2)
  (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩ (adjointBundleCore C p ρ).baseSet j) =>
      primitiveShift (adjointBundleCore C p ρ) q i j x.val))

/-- Actual affine covering core over the constructed adjoint bundle. -/
def adjointPrimitiveCore : FiberBundleCore ι X (DiscretePrimitiveFiber su2) :=
  primitiveTorsorCore (adjointBundleCore C p ρ) q (adjointBundleCore_locallyConstant C p ρ) hshift

/-- Genuine native primitive-cover monodromy in distinguished coordinates. -/
def primitiveMonodromy {a z : X} (γ : Path.Homotopic.Quotient a z) (v : su2) : su2 :=
  discreteMonodromyValue (adjointPrimitiveCore C p ρ q hshift) γ v

/-- The linear part follows from actual covering-lift differences. -/
theorem primitiveMonodromy_difference_adjoint {a z : X}
    (γ : Path.Homotopic.Quotient a z) (u v : su2) :
    primitiveMonodromy C p ρ q hshift γ u - primitiveMonodromy C p ρ q hshift γ v =
      adjointLinear (representationTransport ρ (bundlePathFrame C p) γ) (u - v) := by
  exact (primitiveMonodromy_difference (adjointBundleCore C p ρ)
    (adjointBundleCore_locallyConstant C p ρ) q hshift γ u v).trans
      (adjointDiscreteMonodromy C p ρ γ (u - v))

/-- The actual affine monodromy law, derived rather than assumed. -/
theorem primitiveMonodromy_affine {a z : X} (γ : Path.Homotopic.Quotient a z) (v : su2) :
    primitiveMonodromy C p ρ q hshift γ v =
      adjointLinear (representationTransport ρ (bundlePathFrame C p) γ) v +
        primitiveMonodromy C p ρ q hshift γ 0 := by
  have h := primitiveMonodromy_difference_adjoint C p ρ q hshift γ v 0
  rw [sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

/-- Read the actual base fiber in the original representation framing. -/
def framedPrimitiveMonodromy (γ : FundamentalGroup X b) (v : su2) : su2 :=
  adjointLinear (show SU2 from representationBaseFrame C p ρ)⁻¹
    (primitiveMonodromy C p ρ q hshift γ
      (adjointLinear (show SU2 from representationBaseFrame C p ρ) v))

/-- Full SU2 recovery fixes the exact adjoint linear part in the original framing. -/
theorem baseFrame_adjoint_transport (γ : FundamentalGroup X b) (v : su2) :
    adjointLinear (show SU2 from representationBaseFrame C p ρ)⁻¹
      (adjointLinear (representationTransport ρ (bundlePathFrame C p) γ)
        (adjointLinear (show SU2 from representationBaseFrame C p ρ) v)) =
      adjointLinear (ρ γ) v := by
  have h := bundleCarry_loop_baseFrame C p ρ γ
  change representationTransport ρ (bundlePathFrame C p) γ *
    (show SU2 from representationBaseFrame C p ρ) =
    (show SU2 from representationBaseFrame C p ρ) * ρ γ at h
  rw [← Module.End.mul_apply (adjointLinear (representationTransport ρ (bundlePathFrame C p) γ)),
    ← adjointLinear_mul, h, adjointLinear_mul, Module.End.mul_apply,
    adjointLinear_inv_apply_cancel]

/-- Genuine based monodromy is affine with precisely the original Ad rho action. -/
theorem framedPrimitiveMonodromy_affine (γ : FundamentalGroup X b) (v : su2) :
    framedPrimitiveMonodromy C p ρ q hshift γ v =
      adjointLinear (ρ γ) v + framedPrimitiveMonodromy C p ρ q hshift γ 0 := by
  unfold framedPrimitiveMonodromy
  rw [primitiveMonodromy_affine, map_add, baseFrame_adjoint_transport]
  rw [map_zero]

/-- Native group multiplication agrees with composition of actual based monodromy. -/
theorem framedPrimitiveMonodromy_mul (γ η : FundamentalGroup X b) (v : su2) :
    framedPrimitiveMonodromy C p ρ q hshift (γ * η) v =
      framedPrimitiveMonodromy C p ρ q hshift γ
        (framedPrimitiveMonodromy C p ρ q hshift η v) := by
  unfold framedPrimitiveMonodromy primitiveMonodromy
  rw [FundamentalGroup.mul_def, discreteMonodromyValue_trans,
    adjointLinear_apply_inv_cancel]

@[simp] theorem framedPrimitiveMonodromy_one (v : su2) :
    framedPrimitiveMonodromy C p ρ q hshift 1 v = v := by
  unfold framedPrimitiveMonodromy primitiveMonodromy
  rw [show (1 : FundamentalGroup X b) = Path.Homotopic.Quotient.refl b from rfl,
    discreteMonodromyValue_refl, adjointLinear_inv_apply_cancel]

/-- A fixed point in the original representation framing gives an actual fixed
point of the native covering monodromy, including its actual base fiber proof. -/
theorem primitiveCover_fixed_of_framed (v : su2)
    (hv : ∀ γ : FundamentalGroup X b, framedPrimitiveMonodromy C p ρ q hshift γ v = v) :
    ∀ γ : FundamentalGroup X b,
      (discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy γ
        (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
          (adjointLinear (show SU2 from representationBaseFrame C p ρ) v)) =
      discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
        (adjointLinear (show SU2 from representationBaseFrame C p ρ) v) := by
  intro γ
  have he := congrArg (adjointLinear (show SU2 from representationBaseFrame C p ρ)) (hv γ)
  unfold framedPrimitiveMonodromy at he
  rw [adjointLinear_apply_inv_cancel] at he
  rw [← discreteFiberPoint_value (adjointPrimitiveCore C p ρ q hshift)
    ((discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy γ
      (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
        (adjointLinear (show SU2 from representationBaseFrame C p ρ) v)))]
  exact congrArg (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b) he

end KnotHolonomy.Dots.Development.FlatCorrespondence
