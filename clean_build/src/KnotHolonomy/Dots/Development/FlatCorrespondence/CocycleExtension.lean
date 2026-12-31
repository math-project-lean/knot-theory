import KnotHolonomy.Dots.Development.RepresentationDeformation.AdjointRepresentation
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2Coordinates

/-!
# The actual homogeneous extension of an existing native group cocycle

The fiber is the ordinary real normed product su2 × R. The displayed action is
constructed from the actual adjoint action and the genuine cocycle equation.
The negative sign matches the existing primitive-correction-cover convention.
This algebra alone does not assert a smooth realization of a cohomology class.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] LieRing.ofAssociativeRing
local instance cocycleExtensionSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule

variable {G : Type} [Group G] (ρ : G →* SU2) (c : groupCohomology.cocycles₁ (adjointRep ρ))

/-- The literal homogeneous real-linear extension of the native cocycle. -/
def cocycleExtensionLinear (g : G) : (su2 × ℝ) →ₗ[ℝ] (su2 × ℝ) where
  toFun z := (adjointLinear (ρ g) z.1 - z.2 • c g, z.2)
  map_add' z w := by
    apply Prod.ext
    · change adjointLinear (ρ g) (z.1 + w.1) - (z.2 + w.2) • c g =
        (adjointLinear (ρ g) z.1 - z.2 • c g) + (adjointLinear (ρ g) w.1 - w.2 • c g)
      rw [map_add, add_smul]
      abel
    · rfl
  map_smul' r z := by
    apply Prod.ext
    · change adjointLinear (ρ g) (r • z.1) - (r * z.2) • c g =
        r • (adjointLinear (ρ g) z.1 - z.2 • c g)
      rw [map_smul, smul_sub, smul_smul]
    · rfl

@[simp] theorem cocycleExtensionLinear_apply (g : G) (z : su2 × ℝ) :
    cocycleExtensionLinear ρ c g z = (adjointLinear (ρ g) z.1 - z.2 • c g, z.2) := rfl

/-- The identity law follows from the genuine cocycle's value at the group identity. -/
theorem cocycleExtensionLinear_one : cocycleExtensionLinear ρ c 1 = LinearMap.id := by
  apply LinearMap.ext
  intro z
  simp [cocycleExtensionLinear, groupCohomology.cocycles₁_map_one, adjointLinear_one]

/-- The actual native cocycle identity proves the full homogeneous action law. -/
theorem cocycleExtensionLinear_mul (g h : G) :
    cocycleExtensionLinear ρ c (g * h) =
      (cocycleExtensionLinear ρ c g).comp (cocycleExtensionLinear ρ c h) := by
  apply LinearMap.ext
  intro z
  apply Prod.ext
  · have hc := (groupCohomology.mem_cocycles₁_iff c).mp c.property g h
    change c (g * h) = adjointLinear (ρ g) (c h) + c g at hc
    change adjointLinear (ρ (g * h)) z.1 - z.2 • c (g * h) =
      adjointLinear (ρ g) (adjointLinear (ρ h) z.1 - z.2 • c h) - z.2 • c g
    rw [map_mul, adjointLinear_mul, Module.End.mul_apply, hc, smul_add, map_sub, map_smul]
    abel
  · rfl

/-- A genuine native representation on the actual homogeneous extension fiber. -/
def cocycleExtensionRepresentation : Representation ℝ G (su2 × ℝ) where
  toFun := cocycleExtensionLinear ρ c
  map_one' := cocycleExtensionLinear_one ρ c
  map_mul' := cocycleExtensionLinear_mul ρ c

/-- Its bounded operator uses the inherited finite-dimensional product norm. -/
def cocycleExtensionCLM (g : G) : (su2 × ℝ) →L[ℝ] (su2 × ℝ) :=
  (cocycleExtensionLinear ρ c g).toContinuousLinearMap

/-- The actual bounded action law, ready for native bundle transition maps. -/
theorem cocycleExtensionCLM_mul (g h : G) :
    cocycleExtensionCLM ρ c (g * h) = (cocycleExtensionCLM ρ c g).comp (cocycleExtensionCLM ρ c h) := by
  apply ContinuousLinearMap.ext
  intro z
  exact DFunLike.congr_fun (cocycleExtensionLinear_mul ρ c g h) z

/-- The homogeneous coordinate is literally preserved by every actual action. -/
@[simp] theorem cocycleExtensionCLM_snd (g : G) (z : su2 × ℝ) :
    (cocycleExtensionCLM ρ c g z).2 = z.2 := rfl

/-- The t=0 subspace has precisely the existing adjoint action. -/
theorem cocycleExtensionCLM_zero (g : G) (v : su2) :
    cocycleExtensionCLM ρ c g (v, 0) = (adjointLinear (ρ g) v, 0) := by
  change (adjointLinear (ρ g) v - (0 : ℝ) • c g, 0) = _
  rw [zero_smul, sub_zero]

/-- The t=1 affine action has the precise sign used for primitive realization. -/
theorem cocycleExtensionCLM_one (g : G) (v : su2) :
    cocycleExtensionCLM ρ c g (v, 1) = (adjointLinear (ρ g) v - c g, 1) := by
  change (adjointLinear (ρ g) v - (1 : ℝ) • c g, 1) = _
  rw [one_smul]

/-- Actual inverse group elements give a continuous-linear fiber equivalence. -/
def cocycleExtensionEquiv (g : G) : (su2 × ℝ) ≃L[ℝ] (su2 × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (cocycleExtensionCLM ρ c g) (cocycleExtensionCLM ρ c g⁻¹)
    (fun z => by
      have h := DFunLike.congr_fun (cocycleExtensionCLM_mul ρ c g⁻¹ g) z
      rw [inv_mul_cancel] at h
      change cocycleExtensionLinear ρ c 1 z = _ at h
      rw [cocycleExtensionLinear_one] at h
      exact h.symm)
    (fun z => by
      have h := DFunLike.congr_fun (cocycleExtensionCLM_mul ρ c g g⁻¹) z
      rw [mul_inv_cancel] at h
      change cocycleExtensionLinear ρ c 1 z = _ at h
      rw [cocycleExtensionLinear_one] at h
      exact h.symm)

end KnotHolonomy.Dots.Development.FlatCorrespondence
