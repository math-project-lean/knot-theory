import KnotHolonomy.P002I02.GlobalNullQuotients
import KnotHolonomy.P002I02.OriginalNormalChartDensity

/-!
P002/I02: exact original-measure readback for both canonical null quotients.

The measure is fixed here to the literal inclusion pushforward of S.measure.
Its compact finiteness is derived from the same hS, including the original
singular axis. All displayed physical integrals use S.measure itself on the
original complement. The I01 cores, original jet order, original J₂ and
scalar-plus-half-ordered-SD form are unchanged.

This is an intermediate measure bridge. The Native geometry and coefficient
proofs remain parameters until the separate same-S realization is constructed;
these parameters must not be mistaken for a completed actual consumer.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1000000

open Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace

namespace KnotHolonomy.P002I02.OriginalMeasureQuotients

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets

universe u v
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

variable {A : NativeAtlasData (Completion.Ambient d)} (L : NativeAtlasLaws A)
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ)
  (R1 : NativeOrderedTensorData A V B 1)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)

local notation "μS" => originalFullMeasure S
local notation "Ecore" => ActualNativeCores.Source A V B R1
local notation "Fcore" => ActualNativeCores.Target A V B Ra H R0
local notation "J₂" => LinearMap.comp (alternatingCoreToOrdered Ra R2)
  (Submodule.subtype (ActualNativeCores.selfDualSubmodule A V B Ra H))
local notation "Eform" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS; globalFiniteJetPreInner (R := R1) L C g hA hΓ hCov m μS)
local notation "Fform" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS; globalExteriorFiniteJetPreInner L C g hA hΓ hCov m μS R0 Ra R2 H)
local notation "EMap" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS; sourceQuotientMap L C g hA hΓ hCov m μS R1)
local notation "FMap" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS; targetQuotientMap L C g hA hΓ hCov m μS R0 Ra R2 H)
local notation "pair" => (let originalT2 := S.completion.ambientT2;
  let originalCompact := originalFullMeasure_finiteOnCompacts S hS; globalJetPairingField L C g hA hΓ hCov m μS)

/-- The exact original source quotient, with no finite-measure input. -/
abbrev sourceQuotient := constructedNullQuotient Eform

/-- The exact original genuine-target quotient, with no finite-measure input. -/
abbrev targetQuotient := constructedNullQuotient Fform

/-- The existing source insertion, using the one original physical measure. -/
def sourceInsertion := EMap

/-- The existing genuine-target insertion, using that same measure. -/
def targetInsertion := FMap

/-- Source norm squared read literally over the original complement measure. -/
theorem source_norm_sq_originalMeasure (s : Ecore) :
    ‖EMap s‖ ^ 2 = ∫ p : ASDGeometry.Complement S.completion,
      pair s s p.val ∂S.measure := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  rw [sourceQuotientMap_norm_sq, originalFullMeasure_integral]

/-- Tensor degree zero retains every jet order m; the genuine SD term has
exactly the original factor one half and original alternating inclusion. -/
theorem target_norm_sq_originalMeasure (s : Fcore) :
    ‖FMap s‖ ^ 2 =
      (∫ p : ASDGeometry.Complement S.completion, pair s.1 s.1 p.val ∂S.measure) +
        (1 / 2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion,
          pair (J₂ s.2) (J₂ s.2) p.val ∂S.measure) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact (targetQuotientMap_norm_sq L C g hA hΓ hCov m μS R0 Ra R2 H s).trans
    (congrArg₂ (fun x y : ℝ => x + (1 / 2 : ℝ) * y)
      (originalFullMeasure_integral S (pair s.1 s.1))
      (originalFullMeasure_integral S (pair (J₂ s.2) (J₂ s.2))))

theorem source_inner_originalMeasure (s t : Ecore) :
    inner ℝ (EMap s) (EMap t) = ∫ p : ASDGeometry.Complement S.completion,
      pair s t p.val ∂S.measure := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  rw [sourceQuotientMap_inner, originalFullMeasure_integral]

theorem target_inner_originalMeasure (s t : Fcore) :
    inner ℝ (FMap s) (FMap t) =
      (∫ p : ASDGeometry.Complement S.completion, pair s.1 t.1 p.val ∂S.measure) +
        (1 / 2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion,
          pair (J₂ s.2) (J₂ t.2) p.val ∂S.measure) := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact (targetQuotientMap_inner L C g hA hΓ hCov m μS R0 Ra R2 H s t).trans
    (congrArg₂ (fun x y : ℝ => x + (1 / 2 : ℝ) * y)
      (originalFullMeasure_integral S (pair s.1 t.1))
      (originalFullMeasure_integral S (pair (J₂ s.2) (J₂ t.2))))

theorem source_eq_iff_seminorm (s t : Ecore) :
    EMap s = EMap t ↔ constructedSeminorm Eform (s - t) = 0 := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact sourceQuotientMap_eq_iff L C g hA hΓ hCov m μS R1 s t

theorem target_eq_iff_seminorm (s t : Fcore) :
    FMap s = FMap t ↔ constructedSeminorm Fform (s - t) = 0 := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact targetQuotientMap_eq_iff L C g hA hΓ hCov m μS R0 Ra R2 H s t

/-- Equality in the source quotient is exactly vanishing of the original
physical finite-jet energy of the difference, at every natural jet order. -/
theorem source_eq_iff_originalEnergy (s t : Ecore) :
    EMap s = EMap t ↔
      (∫ p : ASDGeometry.Complement S.completion,
        pair (s - t) (s - t) p.val ∂S.measure) = 0 := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  rw [sourceQuotientMap_eq_iff_energy, originalFullMeasure_integral]

/-- Equality in the genuine target quotient has the identical physical
scalar-plus-half-ordered-SD energy readback. -/
theorem target_eq_iff_originalEnergy (s t : Fcore) :
    FMap s = FMap t ↔
      (∫ p : ASDGeometry.Complement S.completion,
        pair (s - t).1 (s - t).1 p.val ∂S.measure) +
        (1 / 2 : ℝ) * (∫ p : ASDGeometry.Complement S.completion,
          pair (J₂ (s - t).2) (J₂ (s - t).2) p.val ∂S.measure) = 0 := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  refine (targetQuotientMap_eq_iff_energy L C g hA hΓ hCov m μS R0 Ra R2 H s t).trans ?_
  apply Iff.of_eq
  exact congrArg (fun x : ℝ => x = 0)
    (congrArg₂ (fun x y : ℝ => x + (1 / 2 : ℝ) * y)
      (originalFullMeasure_integral S (pair (s - t).1 (s - t).1))
      (originalFullMeasure_integral S (pair (J₂ (s - t).2) (J₂ (s - t).2))))

/-- Actual integrability is inherited from the exact finite-jet construction
and read back to S.measure; no separate integrability hypothesis is supplied. -/
theorem source_pairing_integrable_originalMeasure (s t : Ecore) :
    Integrable (fun p : ASDGeometry.Complement S.completion => pair s t p.val) S.measure := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  exact (originalFullMeasure_integrable_iff S _).mp
    (globalJetPairingField_spec L C g hA hΓ hCov m μS s t).2.2.1

theorem target_pairings_integrable_originalMeasure (s t : Fcore) :
    Integrable (fun p : ASDGeometry.Complement S.completion => pair s.1 t.1 p.val) S.measure ∧
      Integrable (fun p : ASDGeometry.Complement S.completion =>
        pair (J₂ s.2) (J₂ t.2) p.val) S.measure := by
  let := S.completion.ambientT2
  let := originalFullMeasure_finiteOnCompacts S hS
  constructor
  · exact (originalFullMeasure_integrable_iff S _).mp
      (globalJetPairingField_spec L C g hA hΓ hCov m μS s.1 t.1).2.2.1
  · exact (originalFullMeasure_integrable_iff S _).mp
      (globalJetPairingField_spec L C g hA hΓ hCov m μS (J₂ s.2) (J₂ t.2)).2.2.1

#print axioms source_norm_sq_originalMeasure
#print axioms target_norm_sq_originalMeasure
#print axioms source_eq_iff_originalEnergy
#print axioms target_eq_iff_originalEnergy

end KnotHolonomy.P002I02.OriginalMeasureQuotients
