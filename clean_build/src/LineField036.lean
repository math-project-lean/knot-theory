import NaturalLine
import CovariantFlat036
noncomputable section
open Set
open Filter
open Topology
open Function
open MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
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

universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]

open Knot036.Cutoff
def asField (i : A.Chart) (s : A.Model → NativeOrdered A.dimension 1 (V i)) :
    A.Model → A.Model →L[ℝ] V i := fun z => asLine (s z)

theorem line_cov (g : NativeMetricData A) (i : A.Chart)
    (s : A.Model → NativeOrdered A.dimension 1 (V i)) (z : A.Model)
    (hs : DifferentiableAt ℝ s z) (u v : A.Model) :
    orderedCovariantTensor (silent A V g) i s z ![u, v] =
      fderiv ℝ (asField (V:=V) i s) z u v -
        asField (V:=V) i s z (P026LC.nativeLC A g i z u v) := by
  have he : fderiv ℝ (asField (V:=V) i s) z = asLine.comp (fderiv ℝ s z) :=
    ((asLine (E:=A.Model) (V:=V i)).hasFDerivAt.comp z hs.hasFDerivAt).fderiv
  rw [he,cov_flat (V:=V) g i s z,ContinuousLinearMap.comp_apply,asLine_apply]
  exact congrArg (fun x => fderiv ℝ s z u ![v] - x) (asLine_apply _ _).symm

theorem line_support (i : A.Chart) (s : A.Model → NativeOrdered A.dimension 1 (V i)) :
    tsupport (asField (V:=V) i s) ⊆ tsupport s := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  exact subset_tsupport _ (fun he => hz (by simp [asField,he]))

theorem line_smooth (i : A.Chart) (s : A.Model → NativeOrdered A.dimension 1 (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) :
    ContDiffOn ℝ ∞ (asField (V:=V) i s) (A.domain i) :=
  (asLine (E:=A.Model) (V:=V i)).contDiff.comp_contDiffOn hs

theorem scalar_smooth (i : A.Chart) (s : A.Model → NativeOrdered A.dimension 0 (V i))
    (hs : ContDiffOn ℝ ∞ s (A.domain i)) :
    ContDiffOn ℝ ∞ (fun z => s z Fin.elim0) (A.domain i) := by
  have h := (continuousMultilinearCurryFin0 ℝ A.Model (V i)).contDiff.comp_contDiffOn hs
  apply h.congr
  intro z _
  exact congrArg (fun q : Fin 0 → A.Model => s z q) (Subsingleton.elim _ 0)

#print axioms line_cov
#print axioms line_support
#print axioms line_smooth
#print axioms scalar_smooth
end Knot036.Coh
end
