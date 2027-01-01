import NativePacketOrdered
import P026AlternatingProjection

/-! The same original-packet construction for the genuine alternating
2-tensor, before imposing its original metric self-duality equation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
open GG29Construction P026TensorAllSlots
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable (A : NativeAtlasData M)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (B : NativeAdjointData A F)

theorem alternating_germ_of_colour (hB : GermLocal A F (colourTransport A F B)) (q : ℕ) :
    GermLocal A (fun i => NativeAlternating A.dimension q (F i)) (alternatingData A F B q).toNativeLinearTransport := by
  intro i j a b x ha hb he
  have hd := derivative_germ_eq A a b x ha hb he
  have hc := hB a b x ha hb he
  apply ContinuousLinearMap.ext
  intro T
  apply ContinuousAlternatingMap.ext
  intro w
  have hv := congrArg (fun f : F i →L[ℝ] F j => f (T (fun k => (A.derivative a.val x).symm (w k)))) hc
  simpa only [Arrow.hom_apply,cast_alternating_apply,alternatingData,alternatingTransport_apply,
    ContinuousLinearEquiv.coe_coe,colourTransport,hd] using hv

theorem alternating_two_overlap_smooth (a : A.Arrow) :
    ContDiffOn ℝ ∞ ((alternatingData A F B 2).overlap a) (A.arrowDomain a) := by
  letI := B.finiteDimensional (A.sourceChart a)
  letI := B.finiteDimensional (A.targetChart a)
  letI := alternating_finiteDimensional A F B 2 (A.sourceChart a)
  apply contDiffOn_clm_apply.mpr
  intro T
  apply P026ArrowCurvature.alternating_smooth_of_multilinear
  have hh := (ordered_overlap_smooth A F B 2 a).clm_apply
    (contDiffOn_const (c := T.toContinuousMultilinearMap))
  convert hh using 1
  funext x
  ext w
  rfl

#print axioms alternating_germ_of_colour
#print axioms alternating_two_overlap_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
