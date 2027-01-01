import P043RotationRankOneCore
import P043AlternatingTwoProjection

/-! The bounded alternating projection acts on the unchanged native
core. On genuine two-form input it is exactly the identity in every slot. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 160000
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAlternatingCore
open P043AlternatingTwoProjection
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (V : A.Chart→Type v) [∀ i,NormedAddCommGroup (V i)] [∀ i,InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (Ro : NativeOrderedTensorData A V B 2)
  (Ra : NativeAlternatingTensorData A V B 2)
local notation "OC" => NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension 2 (V i)) Ro.toNativeLinearTransport
local notation "AC" => NativeCompactCore.Core A (fun i=>NativeAlternating A.dimension 2 (V i)) Ra.toNativeLinearTransport

theorem projection_transport {E W Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : E [×2]→L[ℝ]W) (U : E [×2]→L[ℝ]Z) (L : E→L[ℝ]E) (Q : W→L[ℝ]Z)
    (h : ∀v,U v=Q (T (fun j=>L (v j)))) (v : Fin 2→E) :
    project U v=Q (project T (fun j=>L (v j))) := by
  rw [project_apply,project_apply,h,h,map_smul,map_sub]
  rfl

def core (s : OC) : AC := by
  let K := (NativeCompactCore.core_compactlySupported s).choose
  have hK := (NativeCompactCore.core_compactlySupported s).choose_spec.1
  have hzero := (NativeCompactCore.core_compactlySupported s).choose_spec.2
  refine NativeCompactCore.ofFamily (fun i z=>continuousLinear (s.val i z))
    (fun i=>(continuousLinear (E:=A.Model) (V:=V i)).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s i)) ?_ K hK ?_ ?_
  · constructor
    · intro i k z hz
      apply ContinuousAlternatingMap.ext
      intro v
      rw [Ra.deck_apply i k z hz]
      exact projection_transport (s.val i z) (s.val i (A.deck i k z))
        (A.deckDerivative i k z).symm.toContinuousLinearMap
        (B.deck i k).toContinuousLinearMap
        (fun u=>(congrArg (fun T=>T u) ((NativeCompactCore.core_compatible s).1 i k z hz)).trans
          (Ro.deck_apply i k z hz (s.val i z) u)) v
    · intro a z hz
      apply ContinuousAlternatingMap.ext
      intro v
      rw [Ra.overlap_apply a z hz]
      exact projection_transport (s.val (A.sourceChart a) z) (s.val (A.targetChart a) (A.arrow a z))
        (A.derivative a z).symm.toContinuousLinearMap
        (B.transition a z).toContinuousLinearMap
        (fun u=>(congrArg (fun T=>T u) ((NativeCompactCore.core_compatible s).2 a z hz)).trans
          (Ro.overlap_apply a z hz (s.val (A.sourceChart a) z) u)) v
  · intro i z hz hp
    rw [hzero i z hz hp,map_zero]
  · intro i z hz
    change continuousLinear (s.val i z)=0
    rw [s.property.2.2.2 i z hz,map_zero]

theorem core_read (s : OC) (i : A.Chart) (z : A.Model) :
    (core A V B Ro Ra s).val i z=project (s.val i z) := rfl

theorem core_exact (s : OC)
    (hs : ∀i z,∃T : NativeAlternating A.dimension 2 (V i),T.toContinuousMultilinearMap=s.val i z) :
    NativeTargetJets.alternatingCoreToOrdered Ra Ro (core A V B Ro Ra s)=s := by
  apply NativeCompactCore.ext
  intro i z
  obtain ⟨T,hT⟩ := hs i z
  change (project (s.val i z)).toContinuousMultilinearMap=s.val i z
  rw [←hT,project_alternating]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationAlternatingCore
