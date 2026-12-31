import KnotHolonomy.Dots.Development.FlatCorrespondence.CoveringSection
import KnotHolonomy.Dots.Development.FlatCorrespondence.CoveringLiftedMonodromy
import KnotHolonomy.Dots.Development.FlatCorrespondence.PrimitiveMeridionalMonodromy
import KnotHolonomy.Topology.CircleFundamentalGroup

/-!
# The actual meridian constraint gives a genuine primitive-cover circle lift

The existing positive circle class generates the actual native fundamental
group. Thus one fixed point for its actual covering monodromy satisfies the
native covering lifting criterion. The final theorem applies this construction
to the already existing affine primitive covering, retaining the actual map
and explicit basepoint whisker. Smooth pullback primitive gluing is a separate
step; no smooth exactness, Hodge, or kernel result is assumed here.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology Function

namespace KnotHolonomy.Handoff20261011.BirthMeridionalCircleLift

open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
attribute [local instance] LieRing.ofAssociativeRing
local instance circleLiftSU2Module : Module ℝ su2 :=
  (inferInstance : NormedSpace ℝ su2).toModule
local instance circleLiftLocallyPathConnected : LocallyPathConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace

/-- The proved positive generator normalization gives every actual loop class,
including all negative powers, without changing the loop product convention. -/
theorem circle_loop_eq_positive_zpow (gamma : FundamentalGroup Circle (1 : Circle)) :
    ∃ n : ℤ, gamma = positiveClass ^ n := by
  refine ⟨Multiplicative.toAdd (circlePi1EquivInt gamma), ?_⟩
  apply circlePi1EquivInt.injective
  rw [map_zpow, positive_generator_normalization]
  change circlePi1EquivInt gamma = Multiplicative.ofAdd
    (Multiplicative.toAdd (circlePi1EquivInt gamma) • (1 : ℤ))
  simp

/-- An actual fixed point survives transport back through the exact supplied
whisker. This is an identity for native covering monodromy. -/
theorem covering_monodromy_unwhisker_fixed
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {projection : T → X} (hp : IsCoveringMap projection) {b x : X}
    (eta : Path.Homotopic.Quotient b x) (gamma : FundamentalGroup X x)
    (e : projection ⁻¹' {b})
    (h : hp.monodromy ((eta.trans gamma).trans eta.symm) e = e) :
    hp.monodromy gamma (hp.monodromy eta e) = hp.monodromy eta e := by
  apply (hp.monodromy_bijective eta.symm).1
  have hback : hp.monodromy eta.symm (hp.monodromy eta e) = e := by
    rw [← IsCoveringMap.monodromy_trans_apply,
      Path.Homotopic.Quotient.trans_symm, IsCoveringMap.monodromy_refl]
    rfl
  rw [hback]
  simpa only [IsCoveringMap.monodromy_trans_apply] using h

/-- The actual positive circle generator alone suffices for the full native
covering lifting criterion, because every native loop is its integral power. -/
theorem existsUnique_circle_lift_of_positive_fixed
    {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {projection : T → X} (hp : IsCoveringMap projection)
    (f : C(Circle, X)) (e : projection ⁻¹' {f 1})
    (h : hp.monodromy (Path.Homotopic.Quotient.map positiveClass f) e = e) :
    ∃! lift : C(Circle, T), lift 1 = e.val ∧ projection ∘ lift = f := by
  apply hp.existsUnique_continuousMap_lifts_of_range_le
    (f := f) (a₀ := (1 : Circle)) (e₀ := e.val) e.property
  rintro g ⟨gamma, rfl⟩
  obtain ⟨n, rfl⟩ := circle_loop_eq_positive_zpow gamma
  rw [map_zpow]
  exact Subgroup.zpow_mem _
    (loop_mem_covering_map_range_of_fixed hp e
      (Path.Homotopic.Quotient.map positiveClass f) h) n

/-- A genuine meridian cocycle condition constructs an actual continuous lift
of that exact circle map to the same native affine primitive covering. -/
theorem primitive_meridional_constraint_circle_lift
    {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {iota : Type*} {b : X} (C : SimplyConnectedOpenCover X iota)
    (p : (x : X) → Path.Homotopic.Quotient b x)
    (rho : FundamentalGroup X b →* SU2) (q : iota → X → su2)
    (hshift : ∀ i j, IsLocallyConstant
      (fun x : ↥((adjointBundleCore C p rho).baseSet i ∩
        (adjointBundleCore C p rho).baseSet j) =>
          primitiveShift (adjointBundleCore C p rho) q i j x.val))
    (f : C(Circle, X)) (eta : Path.Homotopic.Quotient b (f 1))
    (h : primitiveMonodromyCocycle C p rho q hshift ∈ meridionalCocycles rho
      ((eta.trans (Path.Homotopic.Quotient.map positiveClass f)).trans eta.symm)) :
    ∃ lift : C(Circle, (adjointPrimitiveCore C p rho q hshift).TotalSpace),
      (adjointPrimitiveCore C p rho q hshift).proj ∘ lift = f := by
  let A := adjointPrimitiveCore C p rho q hshift
  let hp := discreteBundleCovering A
  obtain ⟨e, he⟩ := (primitiveCocycle_meridional_iff_cover_fixed C p rho q hshift _).mp h
  have hpositive := covering_monodromy_unwhisker_fixed hp eta
    (Path.Homotopic.Quotient.map positiveClass f) e he
  obtain ⟨lift, hlift, huniq⟩ :=
    existsUnique_circle_lift_of_positive_fixed hp f (hp.monodromy eta e) hpositive
  exact ⟨lift, hlift.2⟩

end KnotHolonomy.Handoff20261011.BirthMeridionalCircleLift
