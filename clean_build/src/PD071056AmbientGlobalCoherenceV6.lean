import PD071056IntrinsicImageReadbackV3
import PD071056AmbientInclusionLawsV5
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
open DG01

def ambientDiagramToGlobal (Y : TopCat.{0}) (U : Set Y) (q : ℕ) :
    ambientDiagramLimit Y U q →ₗ[ℚ] compactSupportCohomology Y coeff q := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let : DecidableEq (CompactSupportIndex Y) := supportIndexDecidableEq Y
  refine Module.DirectLimit.lift ℚ (AmbientSupportIndex Y U) (AmbientDiagramStage Y U q)
    (ambientDiagramTransition Y U q) (fun K => compactSupportOf Y coeff q K.val) ?_
  intro K L h x
  exact Module.DirectLimit.of_f (hij:=show K.val ≤ L.val from h)

theorem ambientDiagramToGlobal_of (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : AmbientSupportIndex Y U) (x : AmbientDiagramStage Y U q K) :
    ambientDiagramToGlobal Y U q (ambientDiagramOf Y U q K x) = compactSupportOf Y coeff q K.val x := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  let : DecidableEq (CompactSupportIndex Y) := supportIndexDecidableEq Y
  dsimp only [ambientDiagramToGlobal,ambientDiagramOf]
  exact Module.DirectLimit.lift_of _ _ x

theorem ambientDiagramToGlobal_image (Y : TopCat.{0}) (U : Set Y) (q : ℕ)
    (K : CompactSupportIndex (TopCat.of U)) (x : AmbientOpenStage Y U q K) :
    ambientDiagramToGlobal Y U q (ambientImageOf Y U q K x) =
      compactSupportOf Y coeff q (imageCompactSupport Y U K) x := by
  change ambientDiagramToGlobal Y U q (ambientDiagramOf Y U q (ambientSupportImage Y U K)
    ((ambientImageStageEquiv Y U q K).toLinearMap x)) = _
  exact ambientDiagramToGlobal_of Y U q (ambientSupportImage Y U K) _

theorem originalCompactExtension_diagram_factor (Y : TopCat.{0}) [T2Space Y]
    (U : Set Y) (hU : IsOpen U) (q : ℕ)
    (z : compactSupportCohomology (TopCat.of U) coeff q) :
    ambientDiagramToGlobal Y U q (intrinsicAmbientDiagramEquiv Y U hU q z) =
      compactSupportExtension Y U hU q z := by
  obtain ⟨K,x,rfl⟩ := compactSupport_representative (TopCat.of U) coeff q z
  rw [intrinsicAmbientDiagramEquiv_image,ambientDiagramToGlobal_image,compactSupportExtension_of]

theorem ambientDiagramToGlobal_inclusion (Y : TopCat.{0}) {U W : Set Y}
    (h : U ⊆ W) (q : ℕ) (z : ambientDiagramLimit Y U q) :
    ambientDiagramToGlobal Y W q (ambientOpenInclusion Y h q z) = ambientDiagramToGlobal Y U q z := by
  let : DecidableEq (AmbientSupportIndex Y U) := ambientDiagramIndexDecidableEq Y U
  obtain ⟨K,x,rfl⟩ := Module.DirectLimit.exists_of z
  change ambientDiagramToGlobal Y W q (ambientOpenInclusion Y h q (ambientDiagramOf Y U q K x)) = _
  exact (congrArg (ambientDiagramToGlobal Y W q) (ambientOpenInclusion_of Y h q K x)).trans
    ((ambientDiagramToGlobal_of Y W q (ambientSupportWeaken h K) x).trans
      (ambientDiagramToGlobal_of Y U q K x).symm)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
