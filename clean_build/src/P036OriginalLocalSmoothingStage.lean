import P036OriginalLocalSmoothingCore

/-! The actual original E03/E07 global approximant in the same fixed
compact native test stage, ready for the physical finite-jet error norm. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.P036OriginalLocalSmoothingStage
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalLocalSmoothingCore
open P036OriginalSmoothingProjection NativeCompactTestStages
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (Ro : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (i : OriginalNativeChart S) (Kc : Set (Model 4)) (hK : IsCompact Kc)
  (hKU : Kc ⊆ originalNativeDomain S i) (m : ℕ)
  (a : nativeChartStage Ra.toNativeLinearTransport i Kc)
  (rho : Model 4 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhoK : HasCompactSupport rho) (hrhoU : tsupport rho ⊆ originalNativeDomain S i) (j : ℕ)

def originalSmoothingStage :
    letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
    nativeChartStage Ra.toNativeLinearTransport i
      (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho)) := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let H := KnotHolonomy.P036OriginalNativeHodgeData.hodge S hS
  exact genuineGlobalStage S hS Ra Ro i
    (genuineDiagonal (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
      H Ra Ro i Kc hK hKU m a rho j)
    (genuineDiagonal_smooth (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
      H Ra Ro i Kc hK hKU m a rho hrho j)
    (genuineDiagonal_deck (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
      H Ra Ro (KnotHolonomy.P036OriginalNativeHodgeLawsData.laws S hS Ra)
      i Kc hK hKU m a rho j)
    (deckOrbitSupport (originalNativeAtlas S) i (tsupport rho))
    (deckOrbitSupport_compact (originalNativeAtlas S) i (tsupport rho) hrhoK hrhoU)
    (deckOrbitSupport_subset (originalNativeAtlas S) i (tsupport rho) hrhoU)
    (genuineDiagonal_tsupport (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S)
      H Ra Ro i Kc hK hKU m a rho hrhoK hrhoU j)

@[simp] theorem originalSmoothingStage_val :
    (originalSmoothingStage S hS Ra Ro i Kc hK hKU m a rho hrho hrhoK hrhoU j).val =
      (originalSmoothingCore S hS Ra Ro i Kc hK hKU m a rho hrho hrhoK hrhoU j).val := rfl

#print axioms originalSmoothingStage
#print axioms originalSmoothingStage_val
end KnotHolonomy.P036OriginalLocalSmoothingStage
