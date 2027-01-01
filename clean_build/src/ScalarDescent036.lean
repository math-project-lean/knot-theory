import NeutralBundle036
import PhysicalBlocks
import Portion036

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
open Knot036.Chart
open Knot036.Trivial
open GG29Construction

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {V : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  (B : NativeAdjointData A V) (R0 : NativeOrderedTensorData A V (neutral B) 0)
  (s : ActualNativeCores.Scalar A V (neutral B) R0)

local notation "C" => Geometry.GG37.nativeColour A V B

def nativeValue (i : A.Chart) (z : A.Model) : RGB :=
  (C i) (s.val i z Fin.elim0)

theorem nativeValue_smooth (i : A.Chart) :
    ContDiffOn ℝ ∞ (nativeValue B R0 s i) (A.domain i) := by
  have hZero : ContDiffOn ℝ ∞ (fun z : A.Model => s.val i z Fin.elim0) (A.domain i) := by
    have h := (continuousMultilinearCurryFin0 ℝ A.Model (V i)).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s i)
    apply h.congr
    intro z _
    exact congrArg (fun q : Fin 0 → A.Model => s.val i z q) (Subsingleton.elim _ 0)
  exact (C i).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hZero

private theorem nativeValue_arrow (a : A.Arrow) (z : A.Model) (hz : z ∈ A.arrowDomain a) :
    nativeValue B R0 s (A.sourceChart a) z =
      nativeValue B R0 s (A.targetChart a) (A.arrow a z) := by
  have hCore : s.val (A.targetChart a) (A.arrow a z) =
      R0.overlap a z (s.val (A.sourceChart a) z) :=
    (NativeCompactCore.core_compatible s).2 a z hz
  have hEval :=
    congrArg (fun t : NativeOrdered A.dimension 0 (V (A.targetChart a)) => t Fin.elim0) hCore
  change s.val (A.targetChart a) (A.arrow a z) Fin.elim0 =
    (R0.overlap a z (s.val (A.sourceChart a) z)) Fin.elim0 at hEval
  rw [R0.overlap_apply a z hz] at hEval
  have hSlots : (fun j : Fin 0 => (A.derivative a z).symm (Fin.elim0 j)) =
      (Fin.elim0 : Fin 0 → A.Model) :=
    funext fun j => Fin.elim0 j
  rw [hSlots] at hEval
  unfold nativeValue
  rw [hEval]
  exact (colour_read B (A.sourceChart a) (A.targetChart a)
    (s.val (A.sourceChart a) z Fin.elim0)).symm

private theorem nativeValue_same_fibre (L : NativeAtlasLaws A)
    (i j : A.Chart) (z y : A.Model) (hz : z ∈ A.domain i) (hy : y ∈ A.domain j)
    (h : A.projection i z = A.projection j y) :
    nativeValue B R0 s i z = nativeValue B R0 s j y := by
  obtain ⟨a, hi, hj, ha, hArrow⟩ := L.lift_complete i j z y hz hy h
  subst i
  subst j
  subst y
  exact nativeValue_arrow B R0 s a z ha

theorem scalar_descent (L : NativeAtlasLaws A) (hM : PreconnectedSpace M)
    (hd : ∀ i z, z ∈ A.domain i → fderiv ℝ (nativeValue B R0 s i) z = 0) :
    ∃ c : RGB, ∀ i z, z ∈ A.domain i → nativeValue B R0 s i z = c := by
  letI : PreconnectedSpace M := hM
  choose i₀ z₀ hz₀ hproj using A.covers
  let g (p : M) : RGB := nativeValue B R0 s (i₀ p) (z₀ p)
  have hRead (i : A.Chart) (z : A.Model) (hz : z ∈ A.domain i) :
      g (A.projection i z) = nativeValue B R0 s i z :=
    nativeValue_same_fibre B R0 s L (i₀ (A.projection i z)) i
      (z₀ (A.projection i z)) z (hz₀ (A.projection i z)) hz (hproj (A.projection i z))
  have hLocal : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_exists_open g).2
    intro p
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp (A.domain_open (i₀ p)) (z₀ p) (hz₀ p)
    let U := Metric.ball (z₀ p) r
    let F := nativeValue B R0 s (i₀ p)
    have hCenter : z₀ p ∈ U := Metric.mem_ball_self hr
    have hDiff (y : A.Model) (hy : y ∈ U) : DifferentiableAt ℝ F y :=
      ((nativeValue_smooth B R0 s (i₀ p)).contDiffAt
        ((A.domain_open (i₀ p)).mem_nhds (hBall hy))).differentiableAt (by simp)
    have hBound (y : A.Model) (hy : y ∈ U) : ‖fderiv ℝ F y‖ ≤ (0 : ℝ) := by
      change ‖fderiv ℝ (nativeValue B R0 s (i₀ p)) y‖ ≤ 0
      rw [hd (i₀ p) y (hBall hy)]
      simp
    refine ⟨A.projection (i₀ p) '' U,
      A.projection_open (i₀ p) U Metric.isOpen_ball hBall, ⟨z₀ p, hCenter, hproj p⟩, ?_⟩
    rintro q ⟨y, hy, rfl⟩
    have hNorm : ‖F y - F (z₀ p)‖ ≤ 0 := by
      simpa only [zero_mul] using
        (convex_ball (z₀ p) r).norm_image_sub_le_of_norm_fderiv_le hDiff hBound hCenter hy
    exact (hRead (i₀ p) y (hBall hy)).trans (sub_eq_zero.mp (norm_le_zero_iff.mp hNorm))
  obtain ⟨c, hc⟩ := hLocal.exists_eq_const
  refine ⟨c, fun i z hz => (hRead i z hz).symm.trans (congrFun hc (A.projection i z))⟩

#print axioms nativeValue
#print axioms nativeValue_smooth
#print axioms scalar_descent
end Knot036.Coh
end
