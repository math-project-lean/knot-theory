import KnotHolonomy.Handoff20261011.BirthMeridionalCircleLift
import KnotHolonomy.Dots.Development.FlatCorrespondence.PeripheralTorusLoops

/-!
# A common peripheral primitive-cover point gives a genuine torus lift

The same native positive factor loops generate the actual torus fundamental
group.  A single meridional coboundary whose normalized cocycle vanishes on
both actual loops supplies one common affine monodromy fixed point, with its
actual base frame and whisker retained.  Native covering lifting constructs
the lift; smooth gluing is delegated to the existing pullback primitive theorem.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Function

namespace KnotHolonomy.Handoff20261011.BirthPeripheralTorusLift

open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open BirthMeridionalCircleLift
attribute [local instance] LieRing.ofAssociativeRing
local instance torusLiftSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
local instance torusLiftCircleLocallyPathConnected : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace

/-- Literal product of the native factor loop classes, with their original multiplication. -/
def torusLoopProductHom :
    (FundamentalGroup Circle (1 : Circle) × FundamentalGroup Circle (1 : Circle)) →*
      FundamentalGroup TorusSource (1, 1) where
  toFun q := Path.Homotopic.prod q.1 q.2
  map_one' := rfl
  map_mul' q r :=
    (Path.Homotopic.comp_prod_eq_prod_comp r.1 r.2 q.1 q.2).symm

/-- Every actual torus loop is an integral product of the same positive longitude and meridian. -/
theorem torus_loop_eq_peripheral_powers (γ : FundamentalGroup TorusSource (1, 1)) :
    ∃ a b : ℤ, γ = peripheralLongitudeTorusClass ^ a * peripheralMeridianTorusClass ^ b := by
  obtain ⟨a, ha⟩ := circle_loop_eq_positive_zpow (Path.Homotopic.projLeft γ)
  obtain ⟨b, hb⟩ := circle_loop_eq_positive_zpow (Path.Homotopic.projRight γ)
  refine ⟨a, b, ?_⟩
  calc
    γ = torusLoopProductHom (Path.Homotopic.projLeft γ, Path.Homotopic.projRight γ) :=
      (Path.Homotopic.prod_projLeft_projRight γ).symm
    _ = torusLoopProductHom (positiveClass ^ a, positiveClass ^ b) := by rw [ha, hb]
    _ = torusLoopProductHom
        ((positiveClass, 1) ^ a * (1, positiveClass) ^ b) := by
      congr 1
      apply Prod.ext
      · change positiveClass ^ a = positiveClass ^ a * (1 : FundamentalGroup Circle (1 : Circle)) ^ b
        rw [one_zpow, mul_one]
      · change positiveClass ^ b = (1 : FundamentalGroup Circle (1 : Circle)) ^ a * positiveClass ^ b
        rw [one_zpow, one_mul]
    _ = torusLoopProductHom (positiveClass, 1) ^ a *
        torusLoopProductHom (1, positiveClass) ^ b := by
      rw [map_mul, map_zpow, map_zpow]
    _ = peripheralLongitudeTorusClass ^ a * peripheralMeridianTorusClass ^ b := rfl

/-- One actual fiber point fixed by both genuine torus generators meets the native lift criterion. -/
theorem existsUnique_torus_lift_of_peripheral_fixed
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {projection : T → X} (hp : IsCoveringMap projection)
    (f : C(TorusSource, X)) (e : projection ⁻¹' {f (1, 1)})
    (hmu : hp.monodromy (Path.Homotopic.Quotient.map peripheralMeridianTorusClass f) e = e)
    (hell : hp.monodromy (Path.Homotopic.Quotient.map peripheralLongitudeTorusClass f) e = e) :
    ∃! lift : C(TorusSource, T), lift (1, 1) = e.val ∧ projection ∘ lift = f := by
  apply hp.existsUnique_continuousMap_lifts_of_range_le
    (f := f) (a₀ := ((1, 1) : TorusSource)) (e₀ := e.val) e.property
  rintro g ⟨γ, rfl⟩
  obtain ⟨a, b, rfl⟩ := torus_loop_eq_peripheral_powers γ
  rw [map_mul, map_zpow, map_zpow]
  exact Subgroup.mul_mem _
    (Subgroup.zpow_mem _ (loop_mem_covering_map_range_of_fixed hp e
      (Path.Homotopic.Quotient.map peripheralLongitudeTorusClass f) hell) a)
    (Subgroup.zpow_mem _ (loop_mem_covering_map_range_of_fixed hp e
      (Path.Homotopic.Quotient.map peripheralMeridianTorusClass f) hmu) b)

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  {ι : Type*} {b : X} (C : SimplyConnectedOpenCover X ι)
  (p : (x : X) → Path.Homotopic.Quotient b x)
  (ρ : FundamentalGroup X b →* SU2) (q : ι → X → su2)
  (hshift : ∀ i j, IsLocallyConstant
    (fun x : ↥((adjointBundleCore C p ρ).baseSet i ∩
      (adjointBundleCore C p ρ).baseSet j) =>
        primitiveShift (adjointBundleCore C p ρ) q i j x.val))

/-- The same coboundary value gives the specified common affine fixed point, with the genuine sign. -/
theorem primitive_framed_fixed_of_coboundary_value (Y : su2) (γ : FundamentalGroup X b)
    (h : (primitiveMonodromyCocycle C p ρ q hshift - coboundaryCocycle ρ Y) γ = 0) :
    framedPrimitiveMonodromy C p ρ q hshift γ (-Y) = -Y := by
  have he : framedPrimitiveMonodromy C p ρ q hshift γ 0 = adjointDifference (ρ γ) Y :=
    sub_eq_zero.mp h
  rw [framedPrimitiveMonodromy_affine, he, map_neg]
  change -adjointLinear (ρ γ) Y + (adjointLinear (ρ γ) Y - Y) = -Y
  abel

/-- Single-loop version retains a specified fiber point, so two constraints share the same point. -/
theorem primitive_cover_fixed_of_framed_value (v : su2) (γ : FundamentalGroup X b)
    (hv : framedPrimitiveMonodromy C p ρ q hshift γ v = v) :
    (discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy γ
      (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
        (adjointLinear (show SU2 from representationBaseFrame C p ρ) v)) =
    discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
      (adjointLinear (show SU2 from representationBaseFrame C p ρ) v) := by
  have he := congrArg (adjointLinear (show SU2 from representationBaseFrame C p ρ)) hv
  unfold framedPrimitiveMonodromy at he
  rw [adjointLinear_apply_inv_cancel] at he
  rw [← discreteFiberPoint_value (adjointPrimitiveCore C p ρ q hshift)
    ((discreteBundleCovering (adjointPrimitiveCore C p ρ q hshift)).monodromy γ
      (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b
        (adjointLinear (show SU2 from representationBaseFrame C p ρ) v)))]
  exact congrArg (discreteFiberPoint (adjointPrimitiveCore C p ρ q hshift) b) he

/-- A single normalized peripheral coboundary constructs the actual torus correction-cover lift. -/
theorem primitive_peripheral_coboundary_torus_lift
    (f : C(TorusSource, X)) (η : Path.Homotopic.Quotient b (f (1, 1))) (Y : su2)
    (hmu : (primitiveMonodromyCocycle C p ρ q hshift - coboundaryCocycle ρ Y)
      ((η.trans (Path.Homotopic.Quotient.map peripheralMeridianTorusClass f)).trans η.symm) = 0)
    (hell : (primitiveMonodromyCocycle C p ρ q hshift - coboundaryCocycle ρ Y)
      ((η.trans (Path.Homotopic.Quotient.map peripheralLongitudeTorusClass f)).trans η.symm) = 0) :
    ∃ lift : C(TorusSource, (adjointPrimitiveCore C p ρ q hshift).TotalSpace),
      (adjointPrimitiveCore C p ρ q hshift).proj ∘ lift = f := by
  let A := adjointPrimitiveCore C p ρ q hshift
  let hp := discreteBundleCovering A
  let e := discreteFiberPoint A b
    (adjointLinear (show SU2 from representationBaseFrame C p ρ) (-Y))
  have hmuFixed := primitive_cover_fixed_of_framed_value C p ρ q hshift (-Y) _
    (primitive_framed_fixed_of_coboundary_value C p ρ q hshift Y _ hmu)
  have hellFixed := primitive_cover_fixed_of_framed_value C p ρ q hshift (-Y) _
    (primitive_framed_fixed_of_coboundary_value C p ρ q hshift Y _ hell)
  have hmuAt := covering_monodromy_unwhisker_fixed hp η
    (Path.Homotopic.Quotient.map peripheralMeridianTorusClass f) e hmuFixed
  have hellAt := covering_monodromy_unwhisker_fixed hp η
    (Path.Homotopic.Quotient.map peripheralLongitudeTorusClass f) e hellFixed
  obtain ⟨lift, hlift, _⟩ :=
    existsUnique_torus_lift_of_peripheral_fixed hp f (hp.monodromy η e) hmuAt hellAt
  exact ⟨lift, hlift.2⟩

end KnotHolonomy.Handoff20261011.BirthPeripheralTorusLift
