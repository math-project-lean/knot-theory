import NaturalLine
import CovariantFlat036
import ScalarDescent036

noncomputable section
open Set
open Filter
open Topology
open Function
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets
open NativeTargetJets
open NativeInvariantSmoothing
open NativeExteriorJets
open KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart
open Knot036.Trivial
open GG29Construction
open P053E28

universe u v


variable {M : Type u} [TopologicalSpace M] [hM : T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V)
  (R0 : NativeOrderedTensorData A V (neutral B) 0)
  (R1 : NativeOrderedTensorData A V (neutral B) 1)
  (s : ActualNativeCores.Scalar A V (neutral B) R0)
  (t : ActualNativeCores.Source A V (neutral B) R1)

private theorem gradient_scalar_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (fun y : A.Model => s.val i y Fin.elim0) (A.domain i) := by
  have h := (continuousMultilinearCurryFin0 ℝ A.Model (V i)).contDiff.comp_contDiffOn
    (NativeCompactCore.core_smooth s i)
  apply h.congr
  intro y _
  exact congrArg (fun q : Fin 0 → A.Model => s.val i y q) (Subsingleton.elim _ 0)

variable (h : ∀ i z, z ∈ A.domain i → ∀ v,
  t.val i z ![v] = fderiv ℝ (fun y => s.val i y Fin.elim0) z v)

include h

theorem gradient_alt (g : NativeMetricData A) (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i)
    (hsym : ∀ u v, P026LC.nativeLC A g i z u v = P026LC.nativeLC A g i z v u) :
    realAlternationLinear A.dimension 2 (V i)
      (orderedCovariantTensor (silent A V g) i (t.val i) z) = 0 := by
  let F : A.Model → V i := fun y => s.val i y Fin.elim0
  let P : NativeOrdered A.dimension 1 (V i) →L[ℝ] A.Model →L[ℝ] V i := Knot036.Cutoff.asLine
  have hNear := (A.domain_open i).mem_nhds hz
  have hF : ContDiffAt ℝ ∞ F z := (gradient_scalar_smooth B R0 s i).contDiffAt hNear
  have hT : DifferentiableAt ℝ (t.val i) z :=
    ((NativeCompactCore.core_smooth t i).contDiffAt hNear).differentiableAt (by simp)
  have hRead : (fun y => P (t.val i y)) =ᶠ[𝓝 z] fderiv ℝ F := by
    filter_upwards [hNear] with y hy
    apply ContinuousLinearMap.ext
    intro v
    exact (Knot036.Cutoff.asLine_apply (t.val i y) v).trans (h i y hy v)
  have hDiff : fderiv ℝ (fderiv ℝ F) z = P.comp (fderiv ℝ (t.val i) z) :=
    hRead.fderiv_eq.symm.trans (P.hasFDerivAt.comp z hT.hasFDerivAt).fderiv
  have hSlot (w v : A.Model) :
      fderiv ℝ (t.val i) z w ![v] = fderiv ℝ (fderiv ℝ F) z w v := by
    calc
      _ = P (fderiv ℝ (t.val i) z w) v := (Knot036.Cutoff.asLine_apply _ _).symm
      _ = _ := congrArg (fun D : A.Model →L[ℝ] A.Model →L[ℝ] V i => D w v) hDiff.symm
  apply ContinuousAlternatingMap.ext
  intro q
  have hq : (![q 0, q 1] : Fin 2 → A.Model) = q := by
    funext j
    fin_cases j <;> rfl
  rw [← hq]
  change realAlternationLinear A.dimension 2 (V i)
    (orderedCovariantTensor (silent A V g) i (t.val i) z) ![q 0, q 1] = 0
  rw [alt_flat g i (t.val i) z hsym, hSlot, hSlot]
  exact sub_eq_zero.mpr (hF.isSymmSndFDerivAt (by simp) (q 0) (q 1))

include hM in
theorem gradient_colour (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) (v : A.Model) :
    fderiv ℝ (nativeValue B R0 s i) z v =
      Geometry.GG37.nativeColour A V B i (t.val i z ![v]) := by
  let F : A.Model → V i := fun y => s.val i y Fin.elim0
  let C := (Geometry.GG37.nativeColour A V B i).toContinuousLinearEquiv.toContinuousLinearMap
  have hF : DifferentiableAt ℝ F z :=
    ((gradient_scalar_smooth B R0 s i).contDiffAt
      ((A.domain_open i).mem_nhds hz)).differentiableAt (by simp)
  have hDiff : fderiv ℝ (nativeValue B R0 s i) z = C.comp (fderiv ℝ F z) :=
    (C.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  exact (congrArg (fun D : A.Model →L[ℝ] RGB => D v) hDiff).trans
    (congrArg C (h i z hz v).symm)

#print axioms gradient_alt
#print axioms gradient_colour

end Knot036.Coh

end
