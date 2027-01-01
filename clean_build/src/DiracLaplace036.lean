import LaplaceTravel
import DiracZero036
import OrderedCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set
open Filter
open Topology
open MeasureTheory
open scoped ContDiff BigOperators
namespace Knot036.Chart
open Gaussian

open scoped Matrix Kronecker
open KnotHolonomy.ContractRevision20261117.SourceForward0306


variable {W : Set Plane} {A a : FirstMatrix} {G : MetricArray} {Γ : TangentConn}
  {C D : FibreConn}

theorem dirac_laplace (h : scalarSecond A a G W) (ht : symmetricConn Γ W)
    (hp : parallelSymbol a C D Γ W) (hW : IsOpen W) (h0 : (0 : Plane) ∈ W)
    (ha : ∀ k, ContDiffOn ℝ ∞ (a k) W) (hC : ContDiffOn ℝ ∞ C W)
    (hg : standardMetric G) :
    laplaceData A (diracTerm A D) a (diracTerm a C) G (geometricDrift G Γ)
      C (symbolPotential A a C) W := by
  refine ⟨h,dirac_first h ht hp,?_⟩
  have hd := dirac_zero h ht hp h0
    (fun k => ((ha k).contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp))
    ((hC.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp))
  rw [curvature_contraction h h0 hg C, Finset.sum_add_distrib] at hd
  unfold scalarValue
  rw [hd]
  abel

theorem drift_smooth (h : ∀ j k, ContDiffOn ℝ ∞ (G j k) W)
    (ht : ContDiffOn ℝ ∞ Γ W) (k : Fin 4) : ContDiffOn ℝ ∞ (geometricDrift G Γ k) W := by
  have hc (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => christ Γ x i j k) W := by
    exact (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((ht.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  exact ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => (h i j).mul (hc i j)))

theorem frame_metric_smooth {r : Plane → TangentMat} (hr : ContDiffOn ℝ ∞ r W) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (frameMetric r i j) W := by
  have he (k l : Fin 4) : ContDiffOn ℝ ∞ (fun x => r x (unit l) k) W :=
    (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hr.clm_apply contDiffOn_const)
  exact ContDiffOn.sum (fun k _ => (he i k).mul (he j k))

theorem frame_symbol_smooth {r : Plane → TangentMat} (hr : ContDiffOn ℝ ∞ r W)
    (σ : Fin 4 → FlatOp) (k : Fin 4) : ContDiffOn ℝ ∞ (frameSymbol σ r k) W := by
  have he (l : Fin 4) : ContDiffOn ℝ ∞ (fun x => r x (unit l) k) W :=
    (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hr.clm_apply contDiffOn_const)
  exact ContDiffOn.sum (fun j _ => (he j).smul contDiffOn_const)

theorem frame_metric_standard {r : Plane → TangentMat} (hr : r 0 = 1) :
    standardMetric (frameMetric r) := by
  intro j k
  unfold frameMetric
  rw [Fintype.sum_eq_single j]
  · simp [hr,unit,EuclideanSpace.single_apply,eq_comm]
  · intro l hl
    simp [hr,unit,EuclideanSpace.single_apply,Ne.symm hl]

theorem frame_symbol_standard {r : Plane → TangentMat} (hr : r 0 = 1) (σ : Fin 4 → FlatOp)
    (j : Fin 4) : frameSymbol σ r j 0 = σ j := by
  unfold frameSymbol
  rw [Fintype.sum_eq_single j]
  · simp only [hr, ContinuousLinearMap.one_apply,unit,EuclideanSpace.single_apply,ite_true]
    exact one_smul ℝ (σ j)
  · intro l hl
    simp only [hr, ContinuousLinearMap.one_apply,unit,EuclideanSpace.single_apply, if_neg (Ne.symm hl)]
    exact zero_smul ℝ (σ l)
#print axioms dirac_laplace
#print axioms drift_smooth
#print axioms frame_metric_smooth
#print axioms frame_symbol_smooth
#print axioms frame_metric_standard
#print axioms frame_symbol_standard
end Knot036.Chart
end
