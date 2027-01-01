import KnotHolonomy.ContractRevision20261027.NativeActualAmbientTopologyBundle
import KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle
import Mathlib.LinearAlgebra.Isomorphisms
import KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientationBundle

/-!
Exact original SOURCE bodies, ownership group 1: Original cochains, H2 naturality and evaluation.
Every original nonimport byte, complete public type, private helper, scope,
proof, local option, sign, weight and quantifier is preserved below.
Original individual imports migrate only to their unique earlier owner.
Qualified historical owners remain external. This reassembly creates
zero new distinct mathematical declarations and has not yet passed
whole SOURCE, strict SOURCE/AUDIT/SAME_SOURCE, external restoration
or formal adoption. Creation-time comments in exact bodies are historical.
Full Thom--Euler, full03.06 and integrated6--10 remain separate obligations.
-/

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalH0_projective,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalOneCycles_retract,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalOneCycles_projective,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalAmbientTwoCycles_retract,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalBoundaryTwoCycles_retract,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalAmbientCycleFunctional_extension,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalBoundaryCycleFunctional_extension,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalTwoCycleClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalTwoCycleClass_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalRepresentsH2_iff_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalTwoCycleClass_boundary,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalCochainSubspaceExtension,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalRelativeCochain_iff_restriction_zero,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalAmbientCocycleExtension,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalAmbientTwoCochainPrimitive,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalBoundaryTwoCocyclePrimitive,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalBoundaryOneCocyclePrimitive,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality.actualOriginalRepresentsH2_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality.actualOriginalTwoCycleClass_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation.actualOriginalCocycleEvaluation,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation.actualOriginalCocycleEvaluation_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation.actualOriginalCocycleEvaluation_exceptional_expansion,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction.actualOriginalRelativeCocycleExtension,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction.actualOriginalRelativeCocyclePrimitive
  ] do
    if env.contains name then
      throwError "Existing declaration cannot be replaced: {name}"

section ExceptionalOutputGroup1ExactBody01

/-!
Actual low-degree chain splittings for the ORIGINAL ambient and boundary.

The original zero-chain class map, its proved surjectivity and its exact
boundary criterion are reused. Actual H0 is projective because the proved
singular H0 isomorphism identifies it with the coproduct of the same integer
coefficient module over the actual zeroth homotopy set. This does not assume
connectedness or nonemptiness. The resulting actual splitting makes the
original one-cycle module projective.

The final ambient and intrinsic-boundary two-cycle retractions use their
already qualified actual H1 vanishing, discharging that premise inside the
construction. Their functionals extend to the ORIGINAL integer-valued
cochains; no coefficient lift is silently substituted for the literal Z.

UNEXECUTED. This constructs chain retractions and cochain extensions only.
It does not assert that an arbitrary cycle functional kills boundaries,
compute the actual Alexander--Whitney cap pairing, supply PD or Q, or
complete normal/ambient Euler, signature or the final intersection.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalH0_projective,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalOneCycles_retract,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalOneCycles_projective,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalAmbientTwoCycles_retract,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalBoundaryTwoCycles_retract,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalAmbientCycleFunctional_extension,
    `KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting.actualOriginalBoundaryCycleFunctional_extension
  ] do
    if env.contains name then
      throwError "Actual low-chain splitting already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting

universe u

/-- Actual H0 is projective for EVERY original space, including disconnected
and empty spaces; its original singular chain complex is retained. -/
theorem actualOriginalH0_projective (X : Type u) [TopologicalSpace X] :
    Module.Projective ℤ (integralSingularHomology 0 X) := by
  letI : CategoryTheory.Projective (integralSingularCoefficients.{u}) := inferInstance
  letI : CategoryTheory.Projective (integralSingularHomology 0 X) :=
    CategoryTheory.Projective.of_iso
      ((TopCat.of X).singularHomology₀Iso integralSingularCoefficients).symm inferInstance
  exact ModuleCat.projective_of_module_projective (integralSingularHomology 0 X)

/-- Preserve the same additive map while making the actual integer-module
instances explicit; every integer action agrees with the original zsmul. -/
private def originalIntegerLinearMap {V W : Type u}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →+ W) : V →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro n v
    simpa using (map_intCast_smul f ℤ ℤ n v)

private theorem split_kernel_projective {V W : Type u}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    [Module.Projective ℤ V] (f : V →ₗ[ℤ] W) (s : W →ₗ[ℤ] V)
    (hs : f.comp s = LinearMap.id) : Module.Projective ℤ (LinearMap.ker f) := by
  have hsf (w : W) : f (s w) = w :=
    LinearMap.congr_fun hs w
  let r : V →ₗ[ℤ] LinearMap.ker f :=
    originalIntegerLinearMap
      (((LinearMap.id - s.comp f).codRestrict (LinearMap.ker f) (fun v => by
        change f (v - s (f v)) = 0
        rw [map_sub, hsf, sub_self])).toAddMonoidHom)
  let i : LinearMap.ker f →ₗ[ℤ] V :=
    originalIntegerLinearMap (LinearMap.ker f).subtype.toAddMonoidHom
  have hr : r.comp i = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change v.val - s (f v.val) = v.val
    rw [show f v.val = 0 from v.property, map_zero, sub_zero]
  exact Module.Projective.of_split i r hr

private def oneBoundaryMap (X : Type u) [TopologicalSpace X] :
    Chain 1 X →ₗ[ℤ] LinearMap.ker (integralZeroChainClass (X := X)) :=
  originalIntegerLinearMap
    ((((integralSingularChains X).d 1 0).hom.codRestrict
      (LinearMap.ker (integralZeroChainClass (X := X))) (fun c => by
        change integralZeroChainClass ((integralSingularChains X).d 1 0 c) = 0
        exact (integralZeroChainClass_eq_zero_iff _).mpr ⟨c, rfl⟩)).toAddMonoidHom)

private theorem oneBoundaryMap_surjective (X : Type u) [TopologicalSpace X] :
    Surjective (oneBoundaryMap X) := by
  intro c
  obtain ⟨b, hb⟩ := (integralZeroChainClass_eq_zero_iff c.val).mp c.property
  exact ⟨b, Subtype.ext hb⟩

/-- The ORIGINAL one-cycle module is an actual direct summand of C1.
No H1 vanishing or topology hypothesis is needed for this step. -/
theorem actualOriginalOneCycles_retract (X : Type u) [TopologicalSpace X] :
    ∃ r : Chain 1 X →ₗ[ℤ] integralSingularCycles 0 X,
      r.comp (integralSingularCycles 0 X).subtype = LinearMap.id := by
  letI := actualOriginalH0_projective X
  obtain ⟨s0, hs0⟩ := Module.projective_lifting_property
    (integralZeroChainClass (X := X)) LinearMap.id integralZeroChainClass_surjective
  letI : Module.Projective ℤ (LinearMap.ker (integralZeroChainClass (X := X))) :=
    split_kernel_projective (integralZeroChainClass (X := X)) s0 hs0
  obtain ⟨s1, hs1⟩ := Module.projective_lifting_property
    (oneBoundaryMap X) LinearMap.id (oneBoundaryMap_surjective X)
  have hds (b : LinearMap.ker (integralZeroChainClass (X := X))) :
      (integralSingularChains X).d 1 0 (s1 b) = b.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs1 b)
  let r : Chain 1 X →ₗ[ℤ] integralSingularCycles 0 X :=
    (LinearMap.id - s1.comp (oneBoundaryMap X)).codRestrict
      (integralSingularCycles 0 X) (fun c => by
        change (integralSingularChains X).d 1 0 (c - s1 (oneBoundaryMap X c)) = 0
        rw [map_sub, hds]
        exact sub_self _)
  have hr : r.comp (integralSingularCycles 0 X).subtype = LinearMap.id := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change c.val - s1 (oneBoundaryMap X c.val) = c.val
    have hc : oneBoundaryMap X c.val = 0 := Subtype.ext c.property
    rw [hc, map_zero, sub_zero]
  exact ⟨r, hr⟩

/-- Reuse that same actual retraction to obtain original one-cycle projectivity. -/
theorem actualOriginalOneCycles_projective (X : Type u) [TopologicalSpace X] :
    Module.Projective ℤ (integralSingularCycles 0 X) := by
  obtain ⟨r, hr⟩ := actualOriginalOneCycles_retract X
  exact Module.Projective.of_split (integralSingularCycles 0 X).subtype r hr

private theorem twoCycles_retract (X : Type u) [TopologicalSpace X]
    (h1 : Subsingleton (integralSingularHomology 1 X)) :
    ∃ r : Chain 2 X →ₗ[ℤ] integralSingularCycles 1 X,
      r.comp (integralSingularCycles 1 X).subtype = LinearMap.id := by
  letI := actualOriginalOneCycles_projective X
  have hd : Surjective (integralSingularBoundaryToCycles 0 X) := by
    intro c
    obtain ⟨b, hb⟩ := (integralSingularHomology_vanishing_iff 0 X).mp h1 c.val c.property
    exact ⟨b, Subtype.ext hb⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (integralSingularBoundaryToCycles 0 X) LinearMap.id hd
  have hds (b : integralSingularCycles 0 X) :
      (integralSingularChains X).d 2 1 (s b) = b.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs b)
  let r : Chain 2 X →ₗ[ℤ] integralSingularCycles 1 X :=
    (LinearMap.id - s.comp (integralSingularBoundaryToCycles 0 X)).codRestrict
      (integralSingularCycles 1 X) (fun c => by
        change (integralSingularChains X).d 2 1
          (c - s (integralSingularBoundaryToCycles 0 X c)) = 0
        rw [map_sub, hds]
        exact sub_self _)
  refine ⟨r, ?_⟩
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change c.val - s (integralSingularBoundaryToCycles 0 X c.val) = c.val
  have hc : integralSingularBoundaryToCycles 0 X c.val = 0 := Subtype.ext c.property
  rw [hc, map_zero, sub_zero]

variable {K : Representative}

/-- The actual ambient H1 supplier discharges the premise of the construction. -/
theorem actualOriginalAmbientTwoCycles_retract (d : ImmersedDisk K) :
    ∃ r : Chain 2 (GlobalBlowup d) →ₗ[ℤ] integralSingularCycles 1 (GlobalBlowup d),
      r.comp (integralSingularCycles 1 (GlobalBlowup d)).subtype = LinearMap.id :=
  twoCycles_retract (GlobalBlowup d) (actualGlobalBlowupH1_subsingleton d)

/-- The same statement for the literal intrinsic boundary, using its actual H1. -/
theorem actualOriginalBoundaryTwoCycles_retract (d : ImmersedDisk K) :
    ∃ r : Chain 2 (OriginalBoundary d) →ₗ[ℤ] integralSingularCycles 1 (OriginalBoundary d),
      r.comp (integralSingularCycles 1 (OriginalBoundary d)).subtype = LinearMap.id :=
  twoCycles_retract (OriginalBoundary d) (originalBoundaryH1ZeroGoal K d)

/-- Every original integer-valued ambient cycle functional extends to an
actual ORIGINAL cochain. Whether it kills boundaries remains explicit. -/
theorem actualOriginalAmbientCycleFunctional_extension (d : ImmersedDisk K)
    (α : integralSingularCycles 1 (GlobalBlowup d) →ₗ[ℤ] ℤ) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      φ.comp (integralSingularCycles 1 (GlobalBlowup d)).subtype = α := by
  obtain ⟨r, hr⟩ := actualOriginalAmbientTwoCycles_retract d
  refine ⟨α.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

/-- Every original integer-valued boundary cycle functional extends to an
actual cochain on the same boundary subtype. -/
theorem actualOriginalBoundaryCycleFunctional_extension (d : ImmersedDisk K)
    (α : integralSingularCycles 1 (OriginalBoundary d) →ₗ[ℤ] ℤ) :
    ∃ φ : Cochain 2 (OriginalBoundary d),
      φ.comp (integralSingularCycles 1 (OriginalBoundary d)).subtype = α := by
  obtain ⟨r, hr⟩ := actualOriginalBoundaryTwoCycles_retract d
  refine ⟨α.comp r, ?_⟩
  rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

end KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting
end
end ExceptionalOutputGroup1ExactBody01

section ExceptionalOutputGroup1ExactBody02

/-!
Interfaces for the ORIGINAL integer-valued cochains and original H2 classes.

The actual existing cycles-to-homology quotient is retained, with its additive
equivalence regarded as the unique corresponding integer-linear equivalence.
The original RepresentsH2 statement is related to that literal class map.
An actual boundary has zero class by the already qualified original AW owner.

Subspace cochain extension reuses the existing genuine singular-simplex
extension theorem. Its ULift coefficient is explicitly introduced and removed
by ULift.moduleEquiv; the final cochain codomain remains the literal integers
in the original contract. No private canonical chain retraction is re-owned.

UNEXECUTED. No cocycle extension, PD, cap-pairing matrix, Q or Euler result
is asserted by this interface alone. All spaces and degrees remain original.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualAlexanderWhitneyCycle

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalTwoCycleClass,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalTwoCycleClass_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalRepresentsH2_iff_class,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalTwoCycleClass_boundary,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalCochainSubspaceExtension,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces.actualOriginalRelativeCochain_iff_restriction_zero
  ] do
    if env.contains name then
      throwError "Actual original cochain interface already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces

universe u
variable {X : Type u} [TopologicalSpace X]

/-- The SAME additive map with the actual source and target integer-module
instances. Integer linearity follows from the original additive zsmul law. -/
private def originalIntegerLinearMap {V W : Type u}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →+ W) : V →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro n v
    simpa using (map_intCast_smul f ℤ ℤ n v)

/-- The literal original cycles/boundaries quotient followed by the original
homology equivalence; only its integer-linear structure is made explicit. -/
def actualOriginalTwoCycleClass (X : Type u) [TopologicalSpace X] :
    integralSingularCycles 1 X →ₗ[ℤ] integralSingularHomology 2 X :=
  originalIntegerLinearMap
    ((integralSingularHomologyCycleEquiv 1 X).symm.toAddMonoidHom.comp
      (LinearMap.range (integralSingularBoundaryToCycles 1 X)).mkQ.toAddMonoidHom)

theorem actualOriginalTwoCycleClass_represents (c : integralSingularCycles 1 X) :
    RepresentsH2 c.val (actualOriginalTwoCycleClass X c) := by
  refine ⟨c.property, ?_⟩
  exact (integralSingularHomologyCycleEquiv 1 X).apply_symm_apply _

theorem actualOriginalRepresentsH2_iff_class (c : Chain 2 X)
    (hc : (integralSingularChains X).d 2 1 c = 0)
    (h : integralSingularHomology 2 X) :
    RepresentsH2 c h ↔ actualOriginalTwoCycleClass X ⟨c, hc⟩ = h := by
  constructor
  · rintro ⟨hc', hh⟩
    apply (integralSingularHomologyCycleEquiv 1 X).injective
    exact ((integralSingularHomologyCycleEquiv 1 X).apply_symm_apply _).trans hh.symm
  · intro hh
    rw [← hh]
    exact actualOriginalTwoCycleClass_represents ⟨c, hc⟩

/-- Reuse the existing qualified SAME-boundary representative theorem. -/
theorem actualOriginalTwoCycleClass_boundary (b : Chain 3 X) :
    actualOriginalTwoCycleClass X (integralSingularBoundaryToCycles 1 X b) = 0 := by
  apply (actualOriginalRepresentsH2_iff_class
    (integralSingularBoundaryToCycles 1 X b).val
    (integralSingularBoundaryToCycles 1 X b).property 0).mp
  exact originalRepresentsH2_of_actual_boundary _ b rfl

/-- EVERY original subspace cochain extends, in EVERY original degree, with
the literal integer coefficient restored by the displayed linear equivalence. -/
theorem actualOriginalCochainSubspaceExtension (n : ℕ) (A : Set X)
    (ψ : Cochain n A) :
    ∃ φ : Cochain n X,
      φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = ψ := by
  let ψu : integralSingularCochain n A := ULift.moduleEquiv.symm.toLinearMap.comp ψ
  obtain ⟨φu, hφu⟩ := integralSingularCochainPullback_subspace_surjective n A ψu
  refine ⟨ULift.moduleEquiv.toLinearMap.comp φu, ?_⟩
  apply LinearMap.ext
  intro c
  have h := LinearMap.congr_fun hφu c
  change φu ((integralSingularChainMap (singularSubspaceInclusion A)).f n c) =
    ULift.up (ψ c) at h
  exact congrArg (fun z : ULift.{u} ℤ => z.down) h

/-- The original support-image definition is exactly zero restriction to
the same actual subspace chain map. -/
theorem actualOriginalRelativeCochain_iff_restriction_zero (n : ℕ) (A : Set X)
    (φ : Cochain n X) :
    RelativeCochain n A φ ↔
      φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro c
    exact h _ ⟨c, rfl⟩
  · intro h c hc
    obtain ⟨b, rfl⟩ := hc
    exact LinearMap.congr_fun h b

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
end
end ExceptionalOutputGroup1ExactBody02

section ExceptionalOutputGroup1ExactBody03

/-!
Actual original absolute cochains, with all topology premises supplied.

Every integer-linear functional on the actual ambient H2 extends to a literal
original 2-cocycle, with its value proved on EVERY original RepresentsH2 cycle.
If a literal ambient 2-cochain vanishes on its actual 2-cycles, an actual
original 1-cochain primitive is constructed. For the original intrinsic
boundary, actual H1=H2=0 supplies primitives of all actual 2-cocycles and all
actual 1-cocycles. No vanishing, splitting, homology coordinate, degree or
duality premise is added to the original ambient or boundary objects.

The private quotient factorization uses the actual original differential.
The already constructed actual chain retractions and original zero-chain
class map are reused. Final cochains take values in literal integers.

UNEXECUTED. The exact low-chain7 and interface6 owners require SOURCE PASS
before first execution. Relative adjustment, the actual cap pairing, PD/Q,
normal/ambient Euler, signature and final intersection remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientH1
open KnotHolonomy.ContractRevision20261027.NativeActualLowChainSplitting
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalAmbientCocycleExtension,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalAmbientTwoCochainPrimitive,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalBoundaryTwoCocyclePrimitive,
    `KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction.actualOriginalBoundaryOneCocyclePrimitive
  ] do
    if env.contains name then
      throwError "Actual absolute cochain construction already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction

universe u v

/-- The SAME additive map with the actual source and target integer-module
instances. Integer linearity follows from the original additive zsmul law. -/
private def originalIntegerLinearMap {V : Type u} {W : Type v}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →+ W) : V →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro n v
    simpa using (map_intCast_smul f ℤ ℤ n v)

private def factorThrough {V W : Type u}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →ₗ[ℤ] W) (hf : Surjective f) (φ : V →ₗ[ℤ] ℤ)
    (hφ : LinearMap.ker f ≤ LinearMap.ker φ) : W →ₗ[ℤ] ℤ :=
  originalIntegerLinearMap
    (((LinearMap.ker f).liftQ φ hφ).toAddMonoidHom.comp
      (f.quotKerEquivOfSurjective hf).symm.toAddMonoidHom)

private theorem factorThrough_apply {V W : Type u}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →ₗ[ℤ] W) (hf : Surjective f) (φ : V →ₗ[ℤ] ℤ)
    (hφ : LinearMap.ker f ≤ LinearMap.ker φ) (v : V) :
    factorThrough f hf φ hφ (f v) = φ v := by
  change (LinearMap.ker f).liftQ φ hφ
    ((f.quotKerEquivOfSurjective hf).symm (f v)) = φ v
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

private theorem twoPrimitive (X : Type u) [TopologicalSpace X]
    (h1 : Subsingleton (integralSingularHomology 1 X)) (φ : Cochain 2 X)
    (hzero : ∀ c : Chain 2 X, (integralSingularChains X).d 2 1 c = 0 → φ c = 0) :
    ∃ ψ : Cochain 1 X, ∀ c : Chain 2 X,
      φ c = ψ ((integralSingularChains X).d 2 1 c) := by
  let f := integralSingularBoundaryToCycles 0 X
  have hf : Surjective f := by
    intro c
    obtain ⟨b, hb⟩ := (integralSingularHomology_vanishing_iff 0 X).mp h1 c.val c.property
    exact ⟨b, Subtype.ext hb⟩
  have hker : LinearMap.ker f ≤ LinearMap.ker φ := by
    intro c hc
    apply hzero c
    exact congrArg Subtype.val (show f c = 0 from hc)
  let γ := factorThrough f hf φ hker
  obtain ⟨r, hr⟩ := actualOriginalOneCycles_retract X
  refine ⟨γ.comp r, ?_⟩
  intro c
  calc
    φ c = γ (f c) := (factorThrough_apply f hf φ hker c).symm
    _ = γ (r ((integralSingularChains X).d 2 1 c)) :=
      congrArg γ (LinearMap.congr_fun hr (f c)).symm

private theorem onePrimitive (X : Type u) [TopologicalSpace X]
    (h1 : Subsingleton (integralSingularHomology 1 X)) (ψ : Cochain 1 X)
    (hclosed : ∀ b : Chain 2 X, ψ ((integralSingularChains X).d 2 1 b) = 0) :
    ∃ θ : Cochain 0 X, ∀ c : Chain 1 X,
      ψ c = θ ((integralSingularChains X).d 1 0 c) := by
  have hzero (c : Chain 1 X) (hc : (integralSingularChains X).d 1 0 c = 0) :
      ψ c = 0 := by
    obtain ⟨b, hb⟩ := (integralSingularHomology_vanishing_iff 0 X).mp h1 c hc
    rw [← hb]
    exact hclosed b
  let q := integralZeroChainClass (X := X)
  let f : Chain 1 X →ₗ[ℤ] LinearMap.ker q :=
    originalIntegerLinearMap
      ((((integralSingularChains X).d 1 0).hom.codRestrict (LinearMap.ker q) (fun c => by
        change integralZeroChainClass ((integralSingularChains X).d 1 0 c) = 0
        exact (integralZeroChainClass_eq_zero_iff _).mpr ⟨c, rfl⟩)).toAddMonoidHom)
  have hf : Surjective f := by
    intro c
    obtain ⟨b, hb⟩ := (integralZeroChainClass_eq_zero_iff c.val).mp c.property
    exact ⟨b, Subtype.ext hb⟩
  have hker : LinearMap.ker f ≤ LinearMap.ker ψ := by
    intro c hc
    apply hzero c
    exact congrArg Subtype.val (show f c = 0 from hc)
  let γ := factorThrough f hf ψ hker
  letI := actualOriginalH0_projective X
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    q LinearMap.id integralZeroChainClass_surjective
  have hqs (a : integralSingularHomology 0 X) : q (s a) = a :=
    LinearMap.congr_fun hs a
  let p : Chain 0 X →ₗ[ℤ] LinearMap.ker q :=
    originalIntegerLinearMap
      (((LinearMap.id - s.comp q).codRestrict (LinearMap.ker q) (fun c => by
        change q (c - s (q c)) = 0
        rw [map_sub, hqs, sub_self])).toAddMonoidHom)
  have hpd (c : Chain 1 X) : p ((integralSingularChains X).d 1 0 c) = f c := by
    apply Subtype.ext
    change (integralSingularChains X).d 1 0 c -
      s (q ((integralSingularChains X).d 1 0 c)) = (integralSingularChains X).d 1 0 c
    have hq : q ((integralSingularChains X).d 1 0 c) = 0 :=
      (integralZeroChainClass_eq_zero_iff _).mpr ⟨c, rfl⟩
    rw [hq, map_zero, sub_zero]
  refine ⟨γ.comp p, ?_⟩
  intro c
  calc
    ψ c = γ (f c) := (factorThrough_apply f hf ψ hker c).symm
    _ = γ (p ((integralSingularChains X).d 1 0 c)) := congrArg γ (hpd c).symm

variable {K : Representative}

/-- Actual ambient H1 supplies the cycle retraction. This constructs an
original cocycle with the requested value on EVERY actual representing cycle. -/
theorem actualOriginalAmbientCocycleExtension (d : ImmersedDisk K)
    (α : integralSingularHomology 2 (GlobalBlowup d) →ₗ[ℤ] ℤ) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      (∀ b : Chain 3 (GlobalBlowup d),
        φ ((integralSingularChains (GlobalBlowup d)).d 3 2 b) = 0) ∧
      ∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = α h := by
  obtain ⟨r, hr⟩ := actualOriginalAmbientTwoCycles_retract d
  let φ : Cochain 2 (GlobalBlowup d) :=
    (α.comp (actualOriginalTwoCycleClass (GlobalBlowup d))).comp r
  have hvalue (c : integralSingularCycles 1 (GlobalBlowup d)) :
      φ c.val = α (actualOriginalTwoCycleClass (GlobalBlowup d) c) :=
    congrArg (fun z => α (actualOriginalTwoCycleClass (GlobalBlowup d) z))
      (LinearMap.congr_fun hr c)
  refine ⟨φ, ?_, ?_⟩
  · intro b
    have h := hvalue (integralSingularBoundaryToCycles 1 (GlobalBlowup d) b)
    rw [actualOriginalTwoCycleClass_boundary, map_zero] at h
    exact h
  · intro c h hc
    obtain ⟨hz, he⟩ := hc
    have hclass := (actualOriginalRepresentsH2_iff_class c hz h).mp ⟨hz, he⟩
    exact (hvalue ⟨c, hz⟩).trans (congrArg α hclass)

/-- Zero on the actual original cycles supplies an actual original ambient
primitive; original ambient H1 is supplied, not requested as an input. -/
theorem actualOriginalAmbientTwoCochainPrimitive (d : ImmersedDisk K)
    (φ : Cochain 2 (GlobalBlowup d))
    (hzero : ∀ c : Chain 2 (GlobalBlowup d),
      (integralSingularChains (GlobalBlowup d)).d 2 1 c = 0 → φ c = 0) :
    ∃ ψ : Cochain 1 (GlobalBlowup d), ∀ c : Chain 2 (GlobalBlowup d),
      φ c = ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 c) :=
  twoPrimitive (GlobalBlowup d) (actualGlobalBlowupH1_subsingleton d) φ hzero

/-- Both actual boundary H1 and H2 are supplied by the original qualified
owner. Every actual boundary 2-cocycle has a literal 1-cochain primitive. -/
theorem actualOriginalBoundaryTwoCocyclePrimitive (d : ImmersedDisk K)
    (φ : Cochain 2 (OriginalBoundary d))
    (hclosed : ∀ b : Chain 3 (OriginalBoundary d),
      φ ((integralSingularChains (OriginalBoundary d)).d 3 2 b) = 0) :
    ∃ ψ : Cochain 1 (OriginalBoundary d), ∀ c : Chain 2 (OriginalBoundary d),
      φ c = ψ ((integralSingularChains (OriginalBoundary d)).d 2 1 c) := by
  apply twoPrimitive (OriginalBoundary d) (originalBoundaryH1ZeroGoal K d) φ
  intro c hc
  obtain ⟨b, hb⟩ := (integralSingularHomology_vanishing_iff 1 (OriginalBoundary d)).mp
    (originalBoundaryH2ZeroGoal K d) c hc
  rw [← hb]
  exact hclosed b

/-- Actual boundary H1 and actual H0 projectivity construct the original
zero-cochain primitive needed to correct an ambient primitive relatively. -/
theorem actualOriginalBoundaryOneCocyclePrimitive (d : ImmersedDisk K)
    (ψ : Cochain 1 (OriginalBoundary d))
    (hclosed : ∀ b : Chain 2 (OriginalBoundary d),
      ψ ((integralSingularChains (OriginalBoundary d)).d 2 1 b) = 0) :
    ∃ θ : Cochain 0 (OriginalBoundary d), ∀ c : Chain 1 (OriginalBoundary d),
      ψ c = θ ((integralSingularChains (OriginalBoundary d)).d 1 0 c) :=
  onePrimitive (OriginalBoundary d) (originalBoundaryH1ZeroGoal K d) ψ hclosed

end KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction
end
end ExceptionalOutputGroup1ExactBody03

section ExceptionalOutputGroup1ExactBody04

/-!
Naturality for the ORIGINAL degree-two cycle representatives.

The qualified92 public bridge from the original categorical cycle class to
the original RepresentsH2 predicate is reused without copying its proof.
The canonical moduleHomologyClass_map supplies the SAME original homology
map on the SAME actual image chain. The only private conversion here places
an original d(2,1)-cycle in the original sc(2) kernel using the actual next
index equality; it changes no chain, coefficient, differential or homology.

Both conclusions quantify over every original continuous map of arbitrary
spaces. No ambient H1/H2, cocycle, support, local degree or duality premise is
added. The existing original interface6 owner remains external. This is a
small actual map bridge for the subsequent C_y relative-cochain construction.

UNEXECUTED. The new interface6 must first obtain SOURCE PASS. Qualified92
is the single external owner of the sphere/class bridge; SOURCE, strict,
external restoration, formal adoption and the remaining cap/PD obligations
remain separate.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory ContinuousMap
open DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
open KnotHolonomy.ContractRevision20261027.NativeActualSphereComplexOrientation

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality.actualOriginalRepresentsH2_map,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality.actualOriginalTwoCycleClass_map
  ] do
    if env.contains name then
      throwError "Original H2 naturality declaration already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

private def originalScTwoCycle (c : Chain 2 X)
    (hc : (integralSingularChains X).d 2 1 c = 0) :
    LinearMap.ker ((integralSingularChains X).sc 2).g.hom :=
  ⟨c, by
    change (integralSingularChains X).d 2 ((ComplexShape.down ℕ).next 2) c = 0
    rw [ChainComplex.next_nat_succ 1]
    exact hc⟩

private theorem originalScTwoCycle_class (c : Chain 2 X)
    (hc : (integralSingularChains X).d 2 1 c = 0)
    (h : integralSingularHomology 2 X) (hr : RepresentsH2 c h) :
    moduleHomologyClass ((integralSingularChains X).sc 2)
      (originalScTwoCycle c hc) = h := by
  have hm := originalAbsoluteTwoCycle_class_represents (originalScTwoCycle c hc)
  have hm' := (actualOriginalRepresentsH2_iff_class c hc _).mp hm
  have hr' := (actualOriginalRepresentsH2_iff_class c hc h).mp hr
  exact hm'.symm.trans hr'

/-- The SAME original two-cycle represents the image under the SAME original
homology map after applying the SAME original singular chain map. -/
theorem actualOriginalRepresentsH2_map (f : C(X, Y)) (c : Chain 2 X)
    (h : integralSingularHomology 2 X) (hc : RepresentsH2 c h) :
    RepresentsH2 ((integralSingularChainMap f).f 2 c)
      (integralSingularHomologyMap 2 f h) := by
  obtain ⟨hc0, hh⟩ := hc
  let z := originalScTwoCycle c hc0
  let φ : (integralSingularChains X).sc 2 ⟶ (integralSingularChains Y).sc 2 :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
      (ComplexShape.down ℕ) 2).map (integralSingularChainMap f)
  have hz : moduleHomologyClass ((integralSingularChains X).sc 2) z = h :=
    originalScTwoCycle_class c hc0 h ⟨hc0, hh⟩
  have hmap : integralSingularHomologyMap 2 f h =
      moduleHomologyClass ((integralSingularChains Y).sc 2) (moduleCycleMap φ z) := by
    change ShortComplex.homologyMap φ h = _
    rw [← hz]
    exact moduleHomologyClass_map φ z
  have hr := originalAbsoluteTwoCycle_class_represents (moduleCycleMap φ z)
  change RepresentsH2 ((integralSingularChainMap f).f 2 c)
    (moduleHomologyClass ((integralSingularChains Y).sc 2) (moduleCycleMap φ z)) at hr
  rw [← hmap] at hr
  exact hr

/-- The original integer-linear cycle-class map commutes with every original
continuous map. The canonical cycle map uses the literal degrees (3,2,1). -/
theorem actualOriginalTwoCycleClass_map (f : C(X, Y))
    (c : integralSingularCycles 1 X) :
    integralSingularHomologyMap 2 f (actualOriginalTwoCycleClass X c) =
      actualOriginalTwoCycleClass Y
        (moduleCycleMap
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} ℤ)
            (ComplexShape.down ℕ) 3 2 1).map (integralSingularChainMap f)) c) := by
  let z : integralSingularCycles 1 Y :=
    moduleCycleMap
      ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} ℤ)
        (ComplexShape.down ℕ) 3 2 1).map (integralSingularChainMap f)) c
  have hr := actualOriginalRepresentsH2_map f c.val (actualOriginalTwoCycleClass X c)
    (actualOriginalTwoCycleClass_represents c)
  have hz : actualOriginalTwoCycleClass Y z =
      integralSingularHomologyMap 2 f (actualOriginalTwoCycleClass X c) :=
    (actualOriginalRepresentsH2_iff_class z.val z.property _).mp hr
  exact hz.symm

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalH2Naturality
end
end ExceptionalOutputGroup1ExactBody04

section ExceptionalOutputGroup1ExactBody05

/-!
Actual evaluation of an ORIGINAL closed integer two-cochain on original H2.

Restrict the SAME given cochain to the original cycle submodule and descend
through the actual boundary range. The only cocycle equation used is its
literal value on the original d3,2 boundary. The original homology-cycle
equivalence then gives the requested integer-linear functional. The additive
composition is explicitly packaged with the original integer modules, so no
new scalar action or alternative homology group is selected.

The qualified actual exceptional basis gives the value on EVERY original
representing cycle as the finite sum of its SAME exceptional coordinates.
No new cocycle, normal disk, four-chain, cap or PD witness is chosen here.
This supplies the concrete evaluation needed to use the existing actual
relative-cochain primitive construction later; it does not assume the
missing cap matrix or assert the converse PD kernel conclusion.

UNEXECUTED. All source, strict, external restoration and adoption gates are
separate. The already proved interface and qualified topology bodies are
imported from their existing owners and are not re-owned.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open scoped BigOperators
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientExceptionalBasis

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation.actualOriginalCocycleEvaluation,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation.actualOriginalCocycleEvaluation_represents,
    `KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation.actualOriginalCocycleEvaluation_exceptional_expansion
  ] do
    if env.contains name then
      throwError "Actual original cocycle evaluation already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation

universe u v
variable {X : Type u} [TopologicalSpace X]

private def integerLinearMap {V : Type u} {W : Type v}
    [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : V →+ W) : V →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' := by
    intro n v
    simpa using (map_intCast_smul f ℤ ℤ n v)

private def cycleEvaluation (φ : Cochain 2 X) :
    integralSingularCycles 1 X →ₗ[ℤ] ℤ :=
  φ.comp (integralSingularCycles 1 X).subtype

private theorem boundaries_in_kernel (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0) :
    LinearMap.range (integralSingularBoundaryToCycles 1 X) ≤
      LinearMap.ker (cycleEvaluation φ) := by
  rintro c ⟨b, rfl⟩
  exact hφ b

/-- The actual quotient functional of the SAME given original closed cochain.
No new representative, normalization or extension is selected. -/
def actualOriginalCocycleEvaluation (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0) :
    integralSingularHomology 2 X →ₗ[ℤ] ℤ :=
  integerLinearMap
    (((LinearMap.range (integralSingularBoundaryToCycles 1 X)).liftQ
      (cycleEvaluation φ) (boundaries_in_kernel φ hφ)).toAddMonoidHom.comp
        (integralSingularHomologyCycleEquiv 1 X).toAddMonoidHom)

/-- Every original representative has exactly its original cochain value. -/
theorem actualOriginalCocycleEvaluation_represents (φ : Cochain 2 X)
    (hφ : ∀ b : Chain 3 X, φ ((integralSingularChains X).d 3 2 b) = 0)
    (c : Chain 2 X) (h : integralSingularHomology 2 X) (hc : RepresentsH2 c h) :
    actualOriginalCocycleEvaluation φ hφ h = φ c := by
  obtain ⟨hz, he⟩ := hc
  change (LinearMap.range (integralSingularBoundaryToCycles 1 X)).liftQ
    (cycleEvaluation φ) (boundaries_in_kernel φ hφ)
      ((integralSingularHomologyCycleEquiv 1 X) h) = φ c
  rw [he, Submodule.liftQ_apply]
  rfl

/-- The existing actual exceptional basis evaluates the SAME original
closed cochain on EVERY original representing cycle. The complete original
finite index, including the empty index, is retained without a rank input. -/
theorem actualOriginalCocycleEvaluation_exceptional_expansion {K : Representative}
    (d : ImmersedDisk K) (φ : Cochain 2 (GlobalBlowup d))
    (hφ : ∀ b : Chain 3 (GlobalBlowup d),
      φ ((integralSingularChains (GlobalBlowup d)).d 3 2 b) = 0)
    (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d))
    (hc : RepresentsH2 c h) :
    φ c = ∑ y : ActualDoublePoint d, actualGlobalH2ExceptionalCoordinates d h y *
      actualOriginalCocycleEvaluation φ hφ (exceptionalClass d y) := by
  have he : exceptionalCombination d (actualGlobalH2ExceptionalCoordinates d h) = h := by
    apply (actualGlobalH2ExceptionalCoordinates d).injective
    rw [actualGlobalH2ExceptionalCoordinates_combination]
  calc
    φ c = actualOriginalCocycleEvaluation φ hφ h :=
      (actualOriginalCocycleEvaluation_represents φ hφ c h hc).symm
    _ = actualOriginalCocycleEvaluation φ hφ
        (exceptionalCombination d (actualGlobalH2ExceptionalCoordinates d h)) :=
      congrArg (actualOriginalCocycleEvaluation φ hφ) he.symm
    _ = _ := by
      simp only [exceptionalCombination, map_sum, map_zsmul, Int.zsmul_eq_mul]

end KnotHolonomy.ContractRevision20261027.NativeActualOriginalCocycleEvaluation
end
end ExceptionalOutputGroup1ExactBody05

section ExceptionalOutputGroup1ExactBody06

/-!
Actual relative integer cochains on the ORIGINAL ambient and its boundary.

The absolute cocycle with a requested actual H2 functional is corrected by
the coboundary of an actual extension of its boundary primitive. This gives
the original RelativeCocycleTwo condition and keeps the value on EVERY same
original representing cycle.

For an original relative cocycle vanishing on actual cycles, its actual
ambient primitive is corrected by a zero-cochain coboundary. The actual
boundary H1 supplier constructs that boundary zero-cochain. The resulting
primitive is genuinely relative and its coboundary is exactly the SAME
original given cocycle, with the original displayed sign and differential.

UNEXECUTED. Predecessor SOURCE gates are required. These are actual cochain
constructions on the same objects, not PD: cap-zero must still be connected
to zero cycle evaluation, and the actual cap pairing/surjectivity, Q, normal
and ambient Euler, signature and final intersection remain open. The one
already constructed global4chain is not altered here.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function CategoryTheory
open DifferentialGeometry.Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.ContractRevision20261026.NativeActualBoundaryCapHomology
open KnotHolonomy.ContractRevision20261027.NativeActualOriginalCochainInterfaces
open KnotHolonomy.ContractRevision20261027.NativeActualAbsoluteCochainConstruction

run_cmd do
  let env ← Lean.getEnv
  for name in #[
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction.actualOriginalRelativeCocycleExtension,
    `KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction.actualOriginalRelativeCocyclePrimitive
  ] do
    if env.contains name then
      throwError "Actual relative cochain construction already has an owner: {name}"

namespace KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction

universe u
variable {K : Representative}

private def boundaryInclusion (d : ImmersedDisk K) (n : ℕ) :
    Chain n (OriginalBoundary d) →ₗ[ℤ] Chain n (GlobalBlowup d) :=
  ((integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).f n).hom

private theorem boundaryInclusion_d (d : ImmersedDisk K) (j i : ℕ)
    (c : Chain j (OriginalBoundary d)) :
    (integralSingularChains (GlobalBlowup d)).d j i (boundaryInclusion d j c) =
      boundaryInclusion d i ((integralSingularChains (OriginalBoundary d)).d j i c) :=
  congrArg (fun k : (integralSingularChains (OriginalBoundary d)).X j ⟶
    (integralSingularChains (GlobalBlowup d)).X i => k c)
    ((integralSingularChainMap (singularSubspaceInclusion (OriginalBoundary d))).comm j i)

private theorem original_d_squared {X : Type u} [TopologicalSpace X]
    (k j i : ℕ) (c : Chain k X) :
    (integralSingularChains X).d j i ((integralSingularChains X).d k j c) = 0 :=
  congrArg (fun f : (integralSingularChains X).X k ⟶ (integralSingularChains X).X i => f c)
    ((integralSingularChains X).d_comp_d k j i)

/-- EVERY actual ambient H2 functional is realized by a genuine original
relative cocycle, with the same value on all original cycle representatives. -/
theorem actualOriginalRelativeCocycleExtension (d : ImmersedDisk K)
    (α : integralSingularHomology 2 (GlobalBlowup d) →ₗ[ℤ] ℤ) :
    ∃ φ : Cochain 2 (GlobalBlowup d),
      RelativeCocycleTwo (OriginalBoundary d) φ ∧
      ∀ (c : Chain 2 (GlobalBlowup d)) (h : integralSingularHomology 2 (GlobalBlowup d)),
        RepresentsH2 c h → φ c = α h := by
  obtain ⟨φ0, hclosed, hvalue⟩ := actualOriginalAmbientCocycleExtension d α
  let φA : Cochain 2 (OriginalBoundary d) := φ0.comp (boundaryInclusion d 2)
  have hAclosed (b : Chain 3 (OriginalBoundary d)) :
      φA ((integralSingularChains (OriginalBoundary d)).d 3 2 b) = 0 := by
    change φ0 (boundaryInclusion d 2
      ((integralSingularChains (OriginalBoundary d)).d 3 2 b)) = 0
    rw [← boundaryInclusion_d]
    exact hclosed (boundaryInclusion d 3 b)
  obtain ⟨ψA, hψA⟩ := actualOriginalBoundaryTwoCocyclePrimitive d φA hAclosed
  obtain ⟨ψ, hψ⟩ := actualOriginalCochainSubspaceExtension 1 (OriginalBoundary d) ψA
  let φ : Cochain 2 (GlobalBlowup d) :=
    φ0 - ψ.comp ((integralSingularChains (GlobalBlowup d)).d 2 1).hom
  have hrelative : RelativeCochain 2 (OriginalBoundary d) φ := by
    apply (actualOriginalRelativeCochain_iff_restriction_zero 2 (OriginalBoundary d) φ).mpr
    apply LinearMap.ext
    intro c
    change φ0 (boundaryInclusion d 2 c) -
      ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 (boundaryInclusion d 2 c)) = 0
    rw [boundaryInclusion_d]
    have h := LinearMap.congr_fun hψ ((integralSingularChains (OriginalBoundary d)).d 2 1 c)
    change ψ (boundaryInclusion d 1
      ((integralSingularChains (OriginalBoundary d)).d 2 1 c)) =
      ψA ((integralSingularChains (OriginalBoundary d)).d 2 1 c) at h
    rw [h]
    exact sub_eq_zero.mpr (hψA c)
  refine ⟨φ, ⟨hrelative, ?_⟩, ?_⟩
  · intro b
    change φ0 ((integralSingularChains (GlobalBlowup d)).d 3 2 b) -
      ψ ((integralSingularChains (GlobalBlowup d)).d 2 1
        ((integralSingularChains (GlobalBlowup d)).d 3 2 b)) = 0
    rw [hclosed, original_d_squared, map_zero, sub_self]
  · intro c h hc
    obtain ⟨hz, he⟩ := hc
    change φ0 c - ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 c) = α h
    rw [hz, map_zero, sub_zero]
    exact hvalue c h ⟨hz, he⟩

/-- The primitive is an actual original relative 1-cochain. Only the given
cocycle and its zero cycle evaluations are inputs; every topological and
extension premise is supplied by the same original ambient/boundary. -/
theorem actualOriginalRelativeCocyclePrimitive (d : ImmersedDisk K)
    (φ : Cochain 2 (GlobalBlowup d))
    (hφ : RelativeCocycleTwo (OriginalBoundary d) φ)
    (hzero : ∀ c : Chain 2 (GlobalBlowup d),
      (integralSingularChains (GlobalBlowup d)).d 2 1 c = 0 → φ c = 0) :
    ∃ ψ : Cochain 1 (GlobalBlowup d),
      RelativeCochain 1 (OriginalBoundary d) ψ ∧
      ∀ c : Chain 2 (GlobalBlowup d),
        φ c = ψ ((integralSingularChains (GlobalBlowup d)).d 2 1 c) := by
  obtain ⟨ψ0, hψ0⟩ := actualOriginalAmbientTwoCochainPrimitive d φ hzero
  let ψA : Cochain 1 (OriginalBoundary d) := ψ0.comp (boundaryInclusion d 1)
  have hAclosed (b : Chain 2 (OriginalBoundary d)) :
      ψA ((integralSingularChains (OriginalBoundary d)).d 2 1 b) = 0 := by
    change ψ0 (boundaryInclusion d 1
      ((integralSingularChains (OriginalBoundary d)).d 2 1 b)) = 0
    rw [← boundaryInclusion_d, ← hψ0 (boundaryInclusion d 2 b)]
    exact hφ.1 _ ⟨b, rfl⟩
  obtain ⟨θA, hθA⟩ := actualOriginalBoundaryOneCocyclePrimitive d ψA hAclosed
  obtain ⟨θ, hθ⟩ := actualOriginalCochainSubspaceExtension 0 (OriginalBoundary d) θA
  let ψ : Cochain 1 (GlobalBlowup d) :=
    ψ0 - θ.comp ((integralSingularChains (GlobalBlowup d)).d 1 0).hom
  have hrelative : RelativeCochain 1 (OriginalBoundary d) ψ := by
    apply (actualOriginalRelativeCochain_iff_restriction_zero 1 (OriginalBoundary d) ψ).mpr
    apply LinearMap.ext
    intro c
    change ψ0 (boundaryInclusion d 1 c) -
      θ ((integralSingularChains (GlobalBlowup d)).d 1 0 (boundaryInclusion d 1 c)) = 0
    rw [boundaryInclusion_d]
    have h := LinearMap.congr_fun hθ ((integralSingularChains (OriginalBoundary d)).d 1 0 c)
    change θ (boundaryInclusion d 0
      ((integralSingularChains (OriginalBoundary d)).d 1 0 c)) =
      θA ((integralSingularChains (OriginalBoundary d)).d 1 0 c) at h
    rw [h]
    exact sub_eq_zero.mpr (hθA c)
  refine ⟨ψ, hrelative, ?_⟩
  intro c
  change φ c = ψ0 ((integralSingularChains (GlobalBlowup d)).d 2 1 c) -
    θ ((integralSingularChains (GlobalBlowup d)).d 1 0
      ((integralSingularChains (GlobalBlowup d)).d 2 1 c))
  rw [original_d_squared, map_zero, sub_zero]
  exact hψ0 c

end KnotHolonomy.ContractRevision20261027.NativeActualRelativeCochainConstruction
end
end ExceptionalOutputGroup1ExactBody06

