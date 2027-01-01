import PD071056ActualAmbientReindexV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056

theorem ambient_image_support (Y : TopCat.{0}) (U : Set Y)
    (K : CompactSupportIndex (TopCat.of U)) :
    (ambientSupportImage Y U K).val.val = (imageCompactSupport Y U K).val := rfl

theorem ambient_image_stage (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) :
    AmbientDiagramStage Y U q (ambientSupportImage Y U K) = AmbientOpenStage Y U q K := by
  unfold AmbientDiagramStage ambientSupportImage AmbientOpenStage
  rfl

def ambientImageStageEquiv (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) :
    AmbientOpenStage Y U q K ≃ₗ[ℚ] AmbientDiagramStage Y U q (ambientSupportImage Y U K) := by
  dsimp only [AmbientDiagramStage,ambientSupportImage,AmbientOpenStage]
  exact LinearEquiv.refl ℚ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
