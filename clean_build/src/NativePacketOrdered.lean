import NativePacketGlue
import P026TensorSmooth

/-! The compact-packet transport lemmas apply to the literal calibrated
ordered tensors of every finite degree. -/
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
variable {M : Type u} [TopologicalSpace M]
variable (A : NativeAtlasData M)
variable (F : A.Chart → Type v) [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
variable (B : NativeAdjointData A F)

def colourTransport : NativeLinearTransport A F where
  deck i g _ := (B.deck i g).toContinuousLinearMap
  overlap a z := (B.transition a z).toContinuousLinearMap

theorem derivative_germ_eq {i j : A.Chart} (a b : Arrow A i j) (x : A.Model)
    (ha : x ∈ a.dom) (hb : x ∈ b.dom) (he : a.map =ᶠ[𝓝 x] b.map) :
    A.derivative a.val x = A.derivative b.val x := by
  apply ContinuousLinearEquiv.ext
  funext v
  have h := (arrowDerivative_eq_fderiv A a.val x ha).trans
    (he.fderiv_eq.trans (arrowDerivative_eq_fderiv A b.val x hb).symm)
  exact congrArg (fun f : A.Model →L[ℝ] A.Model => f v) h

variable [T2Space M]
theorem ordered_germ_of_colour (hB : GermLocal A F (colourTransport A F B)) (q : ℕ) :
    GermLocal A (fun i => NativeOrdered A.dimension q (F i)) (orderedData A F B q).toNativeLinearTransport := by
  intro i j a b x ha hb he
  have hd := derivative_germ_eq A a b x ha hb he
  have hc := hB a b x ha hb he
  apply ContinuousLinearMap.ext
  intro T
  apply ContinuousMultilinearMap.ext
  intro w
  have hv := congrArg (fun f : F i →L[ℝ] F j => f (T (fun k => (A.derivative a.val x).symm (w k)))) hc
  simpa only [Arrow.hom_apply,cast_ordered_apply,orderedData,orderedTransport_apply,
    ContinuousLinearEquiv.coe_coe,colourTransport,hd] using hv

theorem arrowDerivative_smooth (a : A.Arrow) :
    ContDiffOn ℝ ∞ (fun x => (A.derivative a x).toContinuousLinearMap) (A.arrowDomain a) := by
  have h := (A.arrow_smooth a).fderiv_of_isOpen (A.arrowDomain_open a) (m := ∞) (by simp)
  apply h.congr
  intro x hx
  exact arrowDerivative_eq_fderiv A a x hx

theorem inverseArrowDerivative_smooth (a : A.Arrow) :
    ContDiffOn ℝ ∞ (fun x => (A.derivative a x).symm.toContinuousLinearMap) (A.arrowDomain a) := by
  intro x hx
  have h := (contDiffAt_map_inverse (A.derivative a x)).comp x
    ((arrowDerivative_smooth A a).contDiffAt ((A.arrowDomain_open a).mem_nhds hx))
  apply h.contDiffWithinAt.congr
  · intro y _
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.inverse_equiv]
  · dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.inverse_equiv]

theorem ordered_overlap_smooth (q : ℕ) (a : A.Arrow) :
    ContDiffOn ℝ ∞ ((orderedData A F B q).overlap a) (A.arrowDomain a) := by
  letI := B.finiteDimensional (A.sourceChart a)
  letI := ordered_finiteDimensional A F B q (A.sourceChart a)
  apply contDiffOn_clm_apply.mpr
  intro T x hx
  apply ContDiffAt.contDiffWithinAt
  apply tensor_smoothAt_of_apply q
  intro w
  have hD := (inverseArrowDerivative_smooth A a).contDiffAt ((A.arrowDomain_open a).mem_nhds hx)
  have hB := (B.transition_smooth a).contDiffAt ((A.arrowDomain_open a).mem_nhds hx)
  exact hB.clm_apply (tensor_apply_smoothAt q (fun _ => T)
    (fun y k => (A.derivative a y).symm (w k)) x contDiffAt_const
    (fun k => hD.clm_apply contDiffAt_const))

#print axioms ordered_germ_of_colour
#print axioms ordered_overlap_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacket
