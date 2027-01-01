import Native983FrameConjugation
noncomputable section
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open GC03
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
-- Exact original891SourceFrame body, with no broad signed-window imports.
def original891SourceFrame : Coord 4 ≃L[ℝ] Model 4 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
theorem original891_source_frame_coordinates (v:Coord 4) (i:Fin 4):
  original891SourceFrame v i = v i :=rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
