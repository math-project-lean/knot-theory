import KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
import KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Bundle Manifold Module NormedSpace
open scoped BigOperators Topology ContDiff Manifold Matrix InnerProductSpace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.ChartSmoothMetricFrame
open KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul
open KnotHolonomy.ProofExecution20261113.LeviCivitaSmooth
run_cmd do let err ← IO.getStderr; err.putStrLn "B40:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.LocalMetricFrame
universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

def frameField (g : SmoothMetric (n := n) M) (a : M) (i : Fin n) :
    VectorField (n := n) (M := M) := fun q =>
  ∑ j : Fin n, (ChartSmoothMetricFrame.frameCoeff g a ((extChartAt (𝓡 n) a) q) i j) •
    nativeChartCoordinateField (𝓡 n) a (EuclideanSpace.basisFun (Fin n) ℝ j) q

theorem frameField_full_value (g : SmoothMetric (n := n) M) (a : M) :
    frameField g a = (fun (i : Fin n) (q : M) => ∑ j : Fin n,
      (ChartSmoothMetricFrame.frameCoeff g a ((extChartAt (𝓡 n) a) q) i j) •
      nativeChartCoordinateField (𝓡 n) a (EuclideanSpace.basisFun (Fin n) ℝ j) q) := rfl

theorem frameField_inverseChart (g : SmoothMetric (n := n) M) (a : M)
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    frameField g a i ((extChartAt (𝓡 n) a).symm z) =
      ChartSmoothMetricFrame.nativeFrame g a z i := by
  simp only [frameField, ChartSmoothMetricFrame.nativeFrame,
    (extChartAt (𝓡 n) a).right_inv hz]
  apply Finset.sum_congr rfl
  intro j hj
  rw [nativeChartCoordinateField_inverseChart (𝓡 n) a _ hz]
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B40:FRAME:NOT_PASS"; err.flush

theorem frameField_contMDiffOn (g : SmoothMetric (n := n) M) (a : M) (i : Fin n) :
    ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
      (fun q => (⟨q, frameField g a i q⟩ : TangentBundle (𝓡 n) M))
      (extChartAt (𝓡 n) a).source := by
  unfold frameField
  apply ContMDiffOn.sum_section
  intro j hj
  apply ContMDiffOn.smul_section
  · have he : ContMDiffOn (𝓡 n) 𝓘(ℝ, Model n) ∞ (extChartAt (𝓡 n) a)
        (extChartAt (𝓡 n) a).source := by
      simpa only [extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := a))
    exact (frameCoeff_entry_smooth g a i j).contMDiffOn.comp he
      (fun q hq => (extChartAt (𝓡 n) a).map_source hq)
  · intro q hq
    exact (coordinateField_smoothAt a _ hq).contMDiffWithinAt

theorem frameField_pair (g : SmoothMetric (n := n) M) (a : M) (q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (i j : Fin n) :
    g.tensor q (frameField g a i q) (frameField g a j q) = if i = j then (1 : ℝ) else 0 := by
  have hz := (extChartAt (𝓡 n) a).map_source hq
  have h := nativeFrame_pair g a ((extChartAt (𝓡 n) a) q) hz i j
  rw [← frameField_inverseChart g a _ hz i, ← frameField_inverseChart g a _ hz j,
    (extChartAt (𝓡 n) a).left_inv hq] at h
  exact h

theorem frameField_expansion (g : SmoothMetric (n := n) M) (a : M) (q : M)
    (hq : q ∈ (extChartAt (𝓡 n) a).source) (v : TangentSpace (𝓡 n) q) :
    v = ∑ i : Fin n, (g.tensor q v (frameField g a i q)) • frameField g a i q := by
  have hz := (extChartAt (𝓡 n) a).map_source hq
  have heq : (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) q) = q :=
    (extChartAt (𝓡 n) a).left_inv hq
  generalize hp : (extChartAt (𝓡 n) a) q = z at hz heq
  cases heq
  let b := physicalONB g a z hz
  let w := (PhysicalTangent.toNative g ((extChartAt (𝓡 n) a).symm z)).symm v
  have h := congrArg (PhysicalTangent.toNative g ((extChartAt (𝓡 n) a).symm z))
    (b.sum_repr' w)
  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply] at h
  apply h.symm.trans
  apply Finset.sum_congr rfl
  intro i hi
  have hb : b i = physicalFrame g a z i := congrFun (physicalONB_full_value g a z hz) i
  rw [hb, physicalFrame, LinearEquiv.apply_symm_apply,
    ← frameField_inverseChart g a z hz i]
  congr 1
  simp only [PhysicalTangent.inner_eq_g, PhysicalTangent.toNative_symm_apply]
  exact g.symmetric _ _ _

run_cmd do let err ← IO.getStderr; err.putStrLn "B40:EXPANSION:NOT_PASS"; err.flush

def correctionCoefficient (g : SmoothMetric (n := n) M) (a : M)
    (i j l : Fin n) (q : M) : ℝ :=
  g.tensor q (leviCivitaFormula g (frameField g a j) (frameField g a i) q)
    (frameField g a l q)

theorem correctionCoefficient_full_value (g : SmoothMetric (n := n) M) (a : M) :
    correctionCoefficient g a = (fun (i j l : Fin n) (q : M) =>
      g.tensor q (leviCivitaFormula g (frameField g a j) (frameField g a i) q)
        (frameField g a l q)) := rfl

theorem correctionCoefficient_contMDiffOn (g : SmoothMetric (n := n) M) (a : M)
    (i j l : Fin n) : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (correctionCoefficient g a i j l)
      (extChartAt (𝓡 n) a).source := by
  apply metric_pairing_contMDiffOn g _ (isOpen_extChartAt_source (I := 𝓡 n) a)
  · exact leviCivitaFormula_contMDiffOn g _ (isOpen_extChartAt_source (I := 𝓡 n) a)
      (frameField g a i) (frameField g a j) (frameField_contMDiffOn g a i)
      (frameField_contMDiffOn g a j)
  · exact frameField_contMDiffOn g a l

run_cmd do let err ← IO.getStderr; err.putStrLn "B40:LC:NOT_PASS"; err.flush

theorem correctionCoefficient_chart_contDiffOn (g : SmoothMetric (n := n) M) (a : M)
    (i j l : Fin n) : ContDiffOn ℝ ∞
      (fun z : Model n => correctionCoefficient g a i j l ((extChartAt (𝓡 n) a).symm z))
      (extChartAt (𝓡 n) a).target := by
  apply ContMDiffOn.contDiffOn
  exact (correctionCoefficient_contMDiffOn g a i j l).comp
    (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a)
    (fun z hz => (extChartAt (𝓡 n) a).map_target hz)

run_cmd do let err ← IO.getStderr; err.putStrLn "B40:CHART:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B40:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.LocalMetricFrame
