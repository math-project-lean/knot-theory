import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractibleCoverOne

/-!
# The original integral cover sequence with one split lower-degree inclusion

For the torus-cylinder cover the open sets are not contractible. The correct
input is vanishing in degree n+1 together with injectivity of the original
degree-n inclusion. These lower-degree facts make the actual absolute-to-relative
map invertible. Original open excision then identifies homology with the kernel
of the original intersection inclusion. Every map remains the native integer
singular map; no sought torus rank, basis or fundamental class is an input.

The geometric cylinder cover and its lower-degree facts are separate actual
specializations. This module proves only this general exact-sequence step.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits ContinuousMap Set Module
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
open DifferentialGeometry.Topology IntegralSingularLoopClass

variable {X : Type u} [TopologicalSpace X]

/-- Vanishing in the same degree makes the original quotient projection injective. -/
theorem absoluteToRelative_injective_of_vanishingZ (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularHomology n A)] :
    Function.Injective (integralAbsoluteToRelative n A) := by
  have hz := ModuleCat.isZero_of_subsingleton (integralSingularHomology n A)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₂ n).mono_g
    (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm

/-- Injectivity of the actual lower-degree inclusion kills the actual connecting map. -/
theorem relativeConnecting_zero_of_inclusion_injectiveZ (n : ℕ) (A : Set X)
    (hi : Function.Injective (integralSingularHomologyMap n (singularSubspaceInclusion A)))
    (r : integralRelativeHomology (n + 1) A) : integralRelativeConnecting n A r = 0 := by
  apply hi
  rw [map_zero]
  exact (integralRelative_exact_subspace n A).apply_apply_eq_zero r

/-- The original quotient projection is surjective when that lower inclusion is injective. -/
theorem absoluteToRelative_surjective_of_inclusion_injectiveZ (n : ℕ) (A : Set X)
    (hi : Function.Injective (integralSingularHomologyMap n (singularSubspaceInclusion A))) :
    Function.Surjective (integralAbsoluteToRelative (n + 1) A) := by
  intro r
  exact (integralRelative_exact_relative n A r).mp
    (relativeConnecting_zero_of_inclusion_injectiveZ n A hi r)

/-- The SAME original absolute-to-relative homology map, with its inverse proved from the pair sequence. -/
def absoluteToRelativeEquivOfVanishingZ (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularHomology (n + 1) A)]
    (hi : Function.Injective (integralSingularHomologyMap n (singularSubspaceInclusion A))) :
    HnZ (n + 1) X ≃ₗ[ℤ] integralRelativeHomology (n + 1) A :=
  LinearEquiv.ofBijective (integralAbsoluteToRelative (n + 1) A)
    ⟨absoluteToRelative_injective_of_vanishingZ (n + 1) A,
      absoluteToRelative_surjective_of_inclusion_injectiveZ n A hi⟩

@[simp] theorem absoluteToRelativeEquivOfVanishingZ_apply (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularHomology (n + 1) A)]
    (hi : Function.Injective (integralSingularHomologyMap n (singularSubspaceInclusion A)))
    (h : HnZ (n + 1) X) :
    absoluteToRelativeEquivOfVanishingZ n A hi h = integralAbsoluteToRelative (n + 1) A h := rfl

/-- Ambient upper-degree vanishing makes the actual connecting map injective. -/
theorem relativeConnecting_injective_of_vanishingZ (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularHomology (n + 1) X)] :
    Function.Injective (integralRelativeConnecting n A) := by
  have hz := ModuleCat.isZero_of_subsingleton (integralSingularHomology (n + 1) X)
  have hm := ((integralRelativeChainSequence_shortExact A).homology_exact₃
    (n + 1) n (by simp)).mono_g (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm

/-- Preserve the actual native submodule action on the actual inclusion kernel. -/
instance inclusionKernelModuleZ (n : ℕ) (A : Set X) :
    Module ℤ (LinearMap.ker (integralSingularHomologyMap n (singularSubspaceInclusion A))) :=
  (LinearMap.ker (integralSingularHomologyMap n (singularSubspaceInclusion A))).module

/-- The actual connecting map gives the actual lower-inclusion kernel, without a chosen generator. -/
def relativeConnectingKernelEquivZ (n : ℕ) (A : Set X)
    [Subsingleton (integralSingularHomology (n + 1) X)] :
    integralRelativeHomology (n + 1) A ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap n (singularSubspaceInclusion A)) :=
  (LinearEquiv.ofInjective (integralRelativeConnecting n A)
    (relativeConnecting_injective_of_vanishingZ n A)).trans
      (LinearEquiv.ofEq _ _ ((LinearMap.exact_iff.mp (integralRelative_exact_subspace n A)).symm))

/-- Original cover homology reduces to the original intersection-inclusion kernel.
Only upper-degree vanishing on each open set and the actual lower-inclusion
injectivity are assumed. The torus specialization must produce these facts. -/
def integralCoverKernelEquivZ (n : ℕ) (A B : Set X)
    [Subsingleton (integralSingularHomology (n + 1) A)]
    [Subsingleton (integralSingularHomology (n + 1) B)]
    (hi : Function.Injective (integralSingularHomologyMap n (singularSubspaceInclusion A)))
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    HnZ (n + 1) X ≃ₗ[ℤ]
      LinearMap.ker (integralSingularHomologyMap n
        (singularSubspaceInclusion (subspaceIntersection A B))) :=
  ((absoluteToRelativeEquivOfVanishingZ n A hi).trans
    (integralRelativeOpenExcisionIso (n + 1) A B hA hB hcover).symm.toLinearEquiv).trans
      (relativeConnectingKernelEquivZ n (subspaceIntersection A B))

end KnotHolonomy.Handoff20261011.IntegralHurewiczCoverKernel
