import KnotHolonomy.P002I02.OriginalMeasureQuotients
import KnotHolonomy.P002I02.OriginalNativeConnection

/-!
P002/I02: the two original finite-jet null quotients on the same S.

The atlas, colour space and transport, physical metric, connection coefficients,
coefficient regularity, first covariant arrow law, and measure are all fixed by
S and hS. No analytic supplier is an argument of this module. The existing GG07
atlas-law geometry port and I01/I02 calibrated tensor/Hodge core inputs remain
explicit and typed on this exact atlas and colour transport. This module does
not construct those remaining geometry/core inputs from S.

Both insertions call the previously verified canonical quotient APIs. The
source uses globalFiniteJetPreInner. The genuine target uses the original
scalar degree-zero core at every jet order, the original alternating
Hodge-fixed subspace and J₂, and the exact scalar-plus-half-ordered-SD form.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

open Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.P002I02.OriginalActualQuotients

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

/-- The literal accepted source core on the constructed original geometry. -/
abbrev sourceCore (S : ASDSetup.Raw.{u} d nu omega)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1) :=
  ActualNativeCores.Source (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) R1

/-- The original scalar plus genuine Hodge-fixed alternating target core. -/
abbrev targetCore (S : ASDSetup.Raw.{u} d nu omega)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S)) :=
  ActualNativeCores.Target (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) Ra H R0

/-- The original alternating-to-ordered inclusion after Hodge restriction. -/
abbrev orderedSelfDualInclusion (S : ASDSetup.Raw.{u} d nu omega)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S)) :=
  LinearMap.comp (alternatingCoreToOrdered Ra R2)
    (Submodule.subtype (ActualNativeCores.selfDualSubmodule (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) Ra H))

/-- Literal original source form; all analytic data are constructed from S. -/
@[instance_reducible]
def sourceForm (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1) : PreInnerProductSpace.Core ℝ (sourceCore S R1) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact globalFiniteJetPreInner (R := R1) L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S)

/-- Literal original scalar-plus-half-ordered-SD target form. -/
@[instance_reducible]
def targetForm (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S)) : PreInnerProductSpace.Core ℝ (targetCore S R0 Ra H) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact globalExteriorFiniteJetPreInner L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S) R0 Ra R2 H

/-- The source quotient calls the existing source API with the exact same S. -/
abbrev sourceQuotient (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1) : Type :=
  OriginalMeasureQuotients.sourceQuotient S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1

/-- The genuine target quotient calls the existing exact target API. -/
abbrev targetQuotient (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S)) : Type :=
  OriginalMeasureQuotients.targetQuotient S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H

/-- Canonical source insertion; no coefficient or measure is supplied. -/
def sourceInsertion (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1) :
    sourceCore S R1 →ₗ[ℝ] sourceQuotient S hS L m R1 :=
  OriginalMeasureQuotients.sourceInsertion S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1

/-- Canonical genuine-target insertion on the original I01 target core. -/
def targetInsertion (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S)) :
    targetCore S R0 Ra H →ₗ[ℝ] targetQuotient S hS L m R0 Ra R2 H :=
  OriginalMeasureQuotients.targetInsertion S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H

/-- The unchanged finite-jet pairing field on the same physical carrier.
The tensor degree and calibrated transport are inferred from the original
core arguments. The natural number m remains the full finite-jet order. -/
abbrev pairingField (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    {q : ℕ} {R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) q}
    (s t : NativeCompactCore.Core (originalNativeAtlas S)
      (fun i => NativeOrdered (originalNativeAtlas S).dimension q (OriginalNativeColour S i))
      R.toNativeLinearTransport) : Completion.Ambient d → ℝ := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact globalJetPairingField (R := R) L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m (originalFullMeasure S) s t

variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (m : ℕ)
    (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
    (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
    (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
    (H : NativeHodgeTwoData (originalNativeAtlas S) (OriginalNativeColour S))

theorem source_norm_sq_originalMeasure (s : sourceCore S R1) :
    ‖sourceInsertion S hS L m R1 s‖ ^ 2 =
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m s s p.val ∂S.measure) :=
  OriginalMeasureQuotients.source_norm_sq_originalMeasure S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1 s

theorem target_norm_sq_originalMeasure (s : targetCore S R0 Ra H) :
    ‖targetInsertion S hS L m R0 Ra R2 H s‖ ^ 2 =
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m s.1 s.1 p.val ∂S.measure) +
        (1 / 2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m (orderedSelfDualInclusion S Ra R2 H s.2) (orderedSelfDualInclusion S Ra R2 H s.2) p.val ∂S.measure) :=
  OriginalMeasureQuotients.target_norm_sq_originalMeasure S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H s

theorem source_inner_originalMeasure (s t : sourceCore S R1) :
    inner ℝ (sourceInsertion S hS L m R1 s) (sourceInsertion S hS L m R1 t) =
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m s t p.val ∂S.measure) :=
  OriginalMeasureQuotients.source_inner_originalMeasure S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1 s t

theorem target_inner_originalMeasure (s t : targetCore S R0 Ra H) :
    inner ℝ (targetInsertion S hS L m R0 Ra R2 H s) (targetInsertion S hS L m R0 Ra R2 H t) =
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m s.1 t.1 p.val ∂S.measure) +
        (1 / 2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m (orderedSelfDualInclusion S Ra R2 H s.2) (orderedSelfDualInclusion S Ra R2 H t.2) p.val ∂S.measure) :=
  OriginalMeasureQuotients.target_inner_originalMeasure S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H s t

theorem source_eq_iff_seminorm (s t : sourceCore S R1) :
    sourceInsertion S hS L m R1 s = sourceInsertion S hS L m R1 t ↔
      constructedSeminorm (sourceForm S hS L m R1) (s - t) = 0 :=
  OriginalMeasureQuotients.source_eq_iff_seminorm S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1 s t

theorem target_eq_iff_seminorm (s t : targetCore S R0 Ra H) :
    targetInsertion S hS L m R0 Ra R2 H s = targetInsertion S hS L m R0 Ra R2 H t ↔
      constructedSeminorm (targetForm S hS L m R0 Ra R2 H) (s - t) = 0 :=
  OriginalMeasureQuotients.target_eq_iff_seminorm S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H s t

theorem source_eq_iff_originalEnergy (s t : sourceCore S R1) :
    sourceInsertion S hS L m R1 s = sourceInsertion S hS L m R1 t ↔
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m (s - t) (s - t) p.val ∂S.measure) = 0 :=
  OriginalMeasureQuotients.source_eq_iff_originalEnergy S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1 s t

theorem target_eq_iff_originalEnergy (s t : targetCore S R0 Ra H) :
    targetInsertion S hS L m R0 Ra R2 H s = targetInsertion S hS L m R0 Ra R2 H t ↔
      (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m (s - t).1 (s - t).1 p.val ∂S.measure) +
        (1 / 2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion, pairingField S hS L m (orderedSelfDualInclusion S Ra R2 H (s - t).2) (orderedSelfDualInclusion S Ra R2 H (s - t).2) p.val ∂S.measure) = 0 :=
  OriginalMeasureQuotients.target_eq_iff_originalEnergy S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H s t

theorem source_pairing_integrable_originalMeasure (s t : sourceCore S R1) :
    Integrable (fun p : ASDGeometry.Complement S.completion => pairingField S hS L m s t p.val) S.measure :=
  OriginalMeasureQuotients.source_pairing_integrable_originalMeasure S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R1 s t

theorem target_pairings_integrable_originalMeasure (s t : targetCore S R0 Ra H) :
    Integrable (fun p : ASDGeometry.Complement S.completion => pairingField S hS L m s.1 t.1 p.val) S.measure ∧
      Integrable (fun p : ASDGeometry.Complement S.completion =>
        pairingField S hS L m (orderedSelfDualInclusion S Ra R2 H s.2) (orderedSelfDualInclusion S Ra R2 H t.2) p.val) S.measure :=
  OriginalMeasureQuotients.target_pairings_integrable_originalMeasure S hS L (originalNativeConnection S hS) (originalNativeMetric S hS)
    (originalNativeConnection_colour_smooth S hS)
    (originalNativeConnection_tangent_smooth S hS)
    (originalNativeConnection_firstArrow S hS) m R0 Ra R2 H s t

#print axioms source_norm_sq_originalMeasure
#print axioms target_norm_sq_originalMeasure
#print axioms source_eq_iff_originalEnergy
#print axioms target_eq_iff_originalEnergy

end KnotHolonomy.P002I02.OriginalActualQuotients
