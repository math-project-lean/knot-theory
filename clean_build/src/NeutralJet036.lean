import NeutralBundle036
import KnotHolonomy.P002I02.NativeFirstArrowFromCoefficients
import P026NativeLCOperator

noncomputable section
open Set
open Function
open Filter
open Topology
open MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace
namespace Knot036.Trivial
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 11500
universe u v
variable {M : Type u} [TopologicalSpace M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
local notation "C" => Geometry.GG37.nativeColour A V B

open KnotHolonomy.P002I02

def silent (A : NativeAtlasData M) (V : A.Chart → Type v)
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (g : NativeMetricData A) : LocalConnectionCoefficients A V where
  coefficient := fun _ _ => 0
  christoffel := P026LC.nativeLC A g

theorem tangent_chart_deriv (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    (A.derivative a z).toContinuousLinearMap = fderiv ℝ (A.arrow a) z := by
  exact (A.derivative_eq a z hz).trans (fderivWithin_of_isOpen (A.arrowDomain_open a) hz)

theorem silent_tangent (g : NativeMetricData A) : PrimitiveTangentArrowLaw (silent A V g) := by
  intro a x hx u w
  have h : (fun z => (A.derivative a z).toContinuousLinearMap) =ᶠ[𝓝 x]
      fderiv ℝ (A.arrow a) := by
    filter_upwards [(A.arrowDomain_open a).mem_nhds hx] with z hz
    exact tangent_chart_deriv a z hz
  have he := h.fderiv_eq (𝕜:=ℝ)
  change fderiv ℝ (fun y => (A.derivative a y).toContinuousLinearMap) x u w +
    P026LC.nativeLC A g (A.targetChart a) (A.arrow a x)
      ((A.derivative a x).toContinuousLinearMap u) ((A.derivative a x).toContinuousLinearMap w) =
      (A.derivative a x).toContinuousLinearMap (P026LC.nativeLC A g (A.sourceChart a) x u w)
  rw [he,tangent_chart_deriv a x hx]
  exact (P026LC.nativeLC_change A g a x hx u w).symm

theorem silent_colour (g : NativeMetricData A) :
    PrimitiveColourArrowLaw (neutral B) (silent A V g) := by
  intro a x hx u w
  simp only [neutral,silent,fderiv_const_apply, ContinuousLinearMap.zero_apply,
    map_zero,add_zero]

theorem silent_first [T2Space M] (g : NativeMetricData A) :
    ActualFirstCovariantArrowLaw (neutral B) (silent A V g) :=
  actual_first_covariant_arrow_of_primitive_laws _ _ (silent_colour B g) (silent_tangent g)
#print axioms silent
#print axioms tangent_chart_deriv
#print axioms silent_tangent
#print axioms silent_colour
#print axioms silent_first
end Knot036.Trivial
end
