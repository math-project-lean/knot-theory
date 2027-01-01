import P053RawGlobalI13
import P053OriginalRegularNativeLift
import P053RetainedHodgeData
import GeometryStageInstances
import KnotHolonomy.P002I02.OriginalActualQuotients

/-! The retained original I02/I03 finite-jet completion and the original
I13 native distribution graph, from the actual S, original connection and
original physical measure. Only the original primitive BaseWeight is input.
No orientation agreement, norm, realization or bounded localization is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeSobolevCompletion NativePositiveWeights NativePhysicalWeakAction

namespace P053.E29RetainedI13
open KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

abbrev ordered (q : ℕ) := GG29Construction.orderedData
  (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) q
abbrev alternating := GG29Construction.alternatingData
  (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2
abbrev hodge := RetainedHodge.hodgeTwo S hS
abbrev sourceCore := ActualNativeCores.Source
  (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (ordered S 1)
abbrev targetCore := ActualNativeCores.Target
  (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) (alternating S)
  (hodge S hS) (ordered S 0)

private theorem liftComplete : RawAtlasScalarDescent.LiftComplete (originalNativeAtlas S) :=
  originalNativeAtlas_lift_complete S

local instance sdBase : AddCommGroup (ActualNativeCores.SelfDual
    (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
    (alternating S) (hodge S hS)) := inferInstance
local instance tBase : AddCommGroup (targetCore S hS) := inferInstance

@[instance_reducible] def orderedForm (q m : ℕ) : PreInnerProductSpace.Core ℝ
    (NativeCompactCore.Core (originalNativeAtlas S)
      (fun i => NativeOrdered (originalNativeAtlas S).dimension q ((OriginalNativeColour S) i))
      (ordered S q).toNativeLinearTransport) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawStageDistribution.orderedForm (liftComplete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S) (ordered S q) 1 m

@[instance_reducible] def targetForm (m : ℕ) : PreInnerProductSpace.Core ℝ (targetCore S hS) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawStageDistribution.targetForm (liftComplete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S)
    (ordered S 0) (alternating S) (ordered S 2) (hodge S hS) 1 m

variable (w : BaseWeight (originalNativeAtlas S))

def sourceRealization (m : ℕ) (u : completedCore (orderedForm S hS 1 m)) :
    SourceNativeDistributions (ordered S 1) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.sourceRealization (liftComplete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S) (ordered S 1) 1 w m u

def targetRealization (m : ℕ) (u : completedCore (targetForm S hS m)) :
    TargetNativeDistributions (ordered S 0) (alternating S) (ordered S 2) (hodge S hS) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.targetRealization (liftComplete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S)
    (ordered S 0) (alternating S) (ordered S 2) (hodge S hS) 1 w m u

abbrev SourceWeighted (m : ℕ) := PairedGraph (sourceRealization S hS w m)
abbrev TargetWeighted (m : ℕ) := PairedGraph (targetRealization S hS w m)

def sourceTransport (m : ℕ) : completedCore (orderedForm S hS 1 m) ≃ₗᵢ[ℝ] SourceWeighted S hS w m :=
  I13OriginalWeightedTransport.graphTransport (sourceRealization S hS w m)
def targetTransport (m : ℕ) : completedCore (targetForm S hS m) ≃ₗᵢ[ℝ] TargetWeighted S hS w m :=
  I13OriginalWeightedTransport.graphTransport (targetRealization S hS w m)

theorem sourceRealization_core (m : ℕ) (a t : sourceCore S) :
    (sourceRealization S hS w m (coreInsertion (orderedForm S hS 1 m) a)).val t =
      (orderedForm S hS 1 0).inner a (coreEquiv (ordered S 1).toNativeLinearTransport w t) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.sourceRealization_core (liftComplete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S) (ordered S 1) 1 w m a t

theorem targetRealization_core (m : ℕ) (a t : targetCore S hS) :
    (targetRealization S hS w m (coreInsertion (targetForm S hS m) a)).val t =
      (targetForm S hS 0).inner a (targetEquiv (ordered S 0) (alternating S) (hodge S hS) w t) := by
  letI := S.completion.ambientT2
  letI := originalFullMeasure_finiteOnCompacts S hS
  exact RawGlobalI13.targetRealization_core (liftComplete S)
    (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS) (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) (originalFullMeasure S)
    (ordered S 0) (alternating S) (ordered S 2) (hodge S hS) 1 w m a t

#print axioms orderedForm
#print axioms targetForm
#print axioms sourceRealization_core
#print axioms targetRealization_core
#print axioms sourceTransport
#print axioms targetTransport
end P053.E29RetainedI13
