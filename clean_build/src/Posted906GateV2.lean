import GG05Actual894BothC0V2
import Lean.Util.CollectAxioms
open Set Function Manifold Topology
open scoped Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open GG01
#check GG04BData.ofRegistered
#check incoming773LiftPoint_projection
example {α β γ:Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
  (s:α→β) (op:IsOpenEmbedding s) (_t:α→γ) (q:α):
   ∃J:OpenPartialHomeomorph α β, (J:α→β)=s ∧ J.symm (s q)=q := by
    let _:Nonempty α:=⟨q⟩
    let J:=op.toOpenPartialHomeomorph s
    exact ⟨J,rfl,J.left_inv (mem_univ q)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open Lean Elab Command Meta
run_cmd do
 let env ← getEnv
 for (n,ci) in env.constants.toList do
   let s:=n.toString
   if (s.endsWith "postedOriginalParameterSmoothAt" || s.endsWith "actualRetainedParamHasFullDerivative" || s.endsWith "actualOriginalSidePoint_smooth" || s.endsWith "actualOriginalSidePoint_openEmbedding" || s.endsWith "originalCollarAmbient" || s.endsWith "originalRetainedNormalParameter_actualDet" || s.endsWith "normalUniformizingCoordinates_contDiffAt" || s.endsWith "originalSphereTimeFrame" || s.endsWith "physicalFourVolume" || s.endsWith "originalProductCover_det" || s.endsWith "originalAttachmentIncomingCapFrame_negative" || s.endsWith "uniformizingMap") then
     let ty ← liftTermElabM <| ppExpr ci.type
     logInfo m!"ORIGINAL_AVAILABLE {n}: {ty}"
