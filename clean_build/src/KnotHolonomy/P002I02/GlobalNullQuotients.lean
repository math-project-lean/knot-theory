import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02GlobalExteriorCompletionConsumer

/-!
P002/I02: canonical null quotients of the existing global finite-jet forms.
This intermediate API retains the existing coefficient regularity, arrow law,
and local-finiteness premises. It is not the completed original-S application.
The original core, finite-jet forms, ordered contractions, and half-SD factor
are used literally; no earlier declaration or proof is replaced.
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

namespace KnotHolonomy.P002I02
open ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
  (R1 : NativeOrderedTensorData A V B 1)
  (R0 : NativeOrderedTensorData A V B 0)
  (Ra : NativeAlternatingTensorData A V B 2)
  (R2 : NativeOrderedTensorData A V B 2) (H : NativeHodgeTwoData A V)

local notation "Eform" => globalFiniteJetPreInner (R := R1) L C g hA hΓ hCov m μ
local notation "Fform" => globalExteriorFiniteJetPreInner L C g hA hΓ hCov m μ R0 Ra R2 H
local notation "Ecore" => ActualNativeCores.Source A V B R1
local notation "Fcore" => ActualNativeCores.Target A V B Ra H R0
local notation "J₂" => LinearMap.comp (alternatingCoreToOrdered Ra R2)
  (Submodule.subtype (ActualNativeCores.selfDualSubmodule A V B Ra H))

/-- Quotient by the null space of the original global source energy. -/
abbrev sourceNullQuotient := constructedNullQuotient Eform

/-- Quotient by the scalar-plus-half-ordered-SD global target energy. -/
abbrev targetNullQuotient := constructedNullQuotient Fform

/-- The original canonical quotient insertion, with its existing linearity. -/
def sourceQuotientMap : Ecore →ₗ[ℝ] sourceNullQuotient L C g hA hΓ hCov m μ R1 :=
  constructedQuotientLinearMap Eform

/-- The same canonical insertion on genuine alternating, Hodge-fixed targets. -/
def targetQuotientMap : Fcore →ₗ[ℝ] targetNullQuotient L C g hA hΓ hCov m μ R0 Ra R2 H :=
  constructedQuotientLinearMap Fform

theorem sourceQuotientMap_norm_sq (s : Ecore) :
    ‖sourceQuotientMap L C g hA hΓ hCov m μ R1 s‖ ^ 2 =
      ∫ p, globalJetPairingField L C g hA hΓ hCov m μ s s p ∂μ :=
  constructedQuotientMap_norm_sq Eform s

/-- The scalar is tensor degree zero at every finite-jet order m. -/
theorem targetQuotientMap_norm_sq (s : Fcore) :
    ‖targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H s‖ ^ 2 =
      (∫ p, globalJetPairingField L C g hA hΓ hCov m μ s.1 s.1 p ∂μ) +
        (1 / 2 : ℝ) *
          (∫ p, globalJetPairingField L C g hA hΓ hCov m μ (J₂ s.2) (J₂ s.2) p ∂μ) :=
  constructedQuotientMap_norm_sq Fform s

theorem sourceQuotientMap_eq_iff (s t : Ecore) :
    sourceQuotientMap L C g hA hΓ hCov m μ R1 s =
        sourceQuotientMap L C g hA hΓ hCov m μ R1 t ↔
      constructedSeminorm Eform (s - t) = 0 :=
  constructedQuotientMap_eq_iff Eform s t

theorem targetQuotientMap_eq_iff (s t : Fcore) :
    targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H s =
        targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H t ↔
      constructedSeminorm Fform (s - t) = 0 :=
  constructedQuotientMap_eq_iff Fform s t

theorem sourceQuotientMap_eq_iff_energy (s t : Ecore) :
    sourceQuotientMap L C g hA hΓ hCov m μ R1 s =
        sourceQuotientMap L C g hA hΓ hCov m μ R1 t ↔
      (∫ p, globalJetPairingField L C g hA hΓ hCov m μ (s - t) (s - t) p ∂μ) = 0 := by
  rw [sourceQuotientMap_eq_iff]
  change constructedSeminorm Eform (s - t) = 0 ↔ (Eform).inner (s - t) (s - t) = 0
  rw [← constructedSeminorm_sq Eform (s - t), sq_eq_zero_iff]

theorem targetQuotientMap_eq_iff_energy (s t : Fcore) :
    targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H s =
        targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H t ↔
      (∫ p, globalJetPairingField L C g hA hΓ hCov m μ
          (s - t).1 (s - t).1 p ∂μ) +
        (1 / 2 : ℝ) * (∫ p, globalJetPairingField L C g hA hΓ hCov m μ
          (J₂ (s - t).2) (J₂ (s - t).2) p ∂μ) = 0 := by
  rw [targetQuotientMap_eq_iff]
  change constructedSeminorm Fform (s - t) = 0 ↔ (Fform).inner (s - t) (s - t) = 0
  rw [← constructedSeminorm_sq Fform (s - t), sq_eq_zero_iff]

theorem sourceQuotientMap_inner (s t : Ecore) :
    inner ℝ (sourceQuotientMap L C g hA hΓ hCov m μ R1 s)
      (sourceQuotientMap L C g hA hΓ hCov m μ R1 t) =
      ∫ p, globalJetPairingField L C g hA hΓ hCov m μ s t p ∂μ :=
  constructedQuotientMap_inner Eform s t

theorem targetQuotientMap_inner (s t : Fcore) :
    inner ℝ (targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H s)
      (targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H t) =
      (∫ p, globalJetPairingField L C g hA hΓ hCov m μ s.1 t.1 p ∂μ) +
        (1 / 2 : ℝ) *
          (∫ p, globalJetPairingField L C g hA hΓ hCov m μ (J₂ s.2) (J₂ t.2) p ∂μ) :=
  constructedQuotientMap_inner Fform s t

theorem sourceQuotientMap_surjective :
    Function.Surjective (sourceQuotientMap L C g hA hΓ hCov m μ R1) :=
  constructedQuotientLinearMap_surjective Eform

theorem targetQuotientMap_surjective :
    Function.Surjective (targetQuotientMap L C g hA hΓ hCov m μ R0 Ra R2 H) :=
  constructedQuotientLinearMap_surjective Fform

end KnotHolonomy.P002I02
