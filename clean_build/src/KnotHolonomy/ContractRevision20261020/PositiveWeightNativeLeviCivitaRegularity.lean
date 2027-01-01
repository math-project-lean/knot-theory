import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeKoszul
import KnotHolonomy.ContractRevision20261020.NativeChristoffelSmoothness
import KnotHolonomy.ContractRevision20261020.NativeFixedChartFields

/-!
Local smoothness of the ORIGINAL varying-chart Levi-Civita formula. The
intrinsic Koszul scalars are evaluated on genuine fixed-chart fields and
inverted using the same original metric matrix. This gives actual smooth
coordinates for the same original tangent field on every open smooth domain.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : SmoothMetric (n := n) M)

theorem nativeMetricPair_fixedChartField (a : M)
    (V : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (k : Fin n) :
    g.tensor ((extChartAt (𝓡 n) a).symm z)
        (V ((extChartAt (𝓡 n) a).symm z))
        (nativeFixedChartField a k ((extChartAt (𝓡 n) a).symm z)) =
      ∑ i : Fin n, chartMetric g a z i k * chartVector a V z i := by
  rw [nativeFixedChartField_on_chart a z hz k, vector_eq_chartFrame_sum a V z hz]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change chartVector a V z i * chartMetric g a z i k = _
  ring

/-- Every actual tangent field is recovered from its metric pairings with
the same fixed chart fields through the actual inverse chart metric. -/
theorem nativeVector_fixedChart_metric_recovery (a : M)
    (V : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i : Fin n) :
    chartVector a V z i =
      ∑ k : Fin n, (chartMetric g a z)⁻¹ i k *
        g.tensor ((extChartAt (𝓡 n) a).symm z)
          (V ((extChartAt (𝓡 n) a).symm z))
          (nativeFixedChartField a k ((extChartAt (𝓡 n) a).symm z)) := by
  let B := chartMetric g a z
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g a z hz).ne'
  have hinv (j : Fin n) : (∑ k : Fin n, B⁻¹ i k * B k j) = if i = j then 1 else 0 := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
      (Matrix.nonsing_inv_mul B hu)
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  symm
  calc
    _ = ∑ k : Fin n, ∑ j : Fin n, B⁻¹ i k * (B j k * chartVector a V z j) := by
      simp only [nativeMetricPair_fixedChartField g a V z hz, Finset.mul_sum, B]
    _ = ∑ j : Fin n, (∑ k : Fin n, B⁻¹ i k * B k j) * chartVector a V z j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      change (chartMetric g a z)⁻¹ i k * (chartMetric g a z j k * chartVector a V z j) = _
      rw [chartMetric_symmetric g a z j k]
      ring
    _ = chartVector a V z i := by simp [hinv]

/-- An exact fixed-chart coordinate formula for the ORIGINAL LC field,
expressed through the intrinsic Koszul scalar and the SAME inverse metric. -/
theorem nativeLeviCivita_fixedChart_coordinate (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (X Y : VectorField (n := n) (M := M))
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) (i : Fin n) :
    chartVector a (leviCivitaFormula g Y X) z i =
      ∑ k : Fin n, (chartMetric g a z)⁻¹ i k *
        ((1 / 2 : ℝ) * nativeKoszulScalar g X Y (nativeFixedChartField a k)
          ((extChartAt (𝓡 n) a).symm z)) := by
  have hx : (extChartAt (𝓡 n) a).symm z ∈
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  rw [nativeVector_fixedChart_metric_recovery g a (leviCivitaFormula g Y X) z hz i]
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  have h := nativeLeviCivita_koszul g ((extChartAt (𝓡 n) a).symm z)
    X Y (nativeFixedChartField a k) hX hY
    (nativeFixedChartField_contMDiffAt a k _ hx)
  linarith

/-- On an actual open domain carrying the actual C∞ fields, the ORIGINAL
varying-chart formula is a genuine C∞ tangent-bundle section. -/
theorem nativeLeviCivita_contMDiffAt_of_open
    (X Y : VectorField (n := n) (M := M)) (U : Set M) (hU : IsOpen U)
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U)
    (q : M) (hq : q ∈ U) :
    ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, leviCivitaFormula g Y X x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) q := by
  let e := extChartAt (𝓡 n) q
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hqt : q ∈ et.baseSet := mem_baseSet_trivializationAt _ _ q
  have hbase : e.symm (e q) = q := extChartAt_to_inv (I := 𝓡 n) q
  have hzq : e q ∈ e.target := mem_extChartAt_target q
  have hXq := (hX q hq).contMDiffAt (hU.mem_nhds hq)
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  let C : Model n → Model n := fun z =>
    ∑ i : Fin n, (∑ k : Fin n, (chartMetric g q z)⁻¹ i k *
      ((1 / 2 : ℝ) * nativeKoszulScalar g X Y (nativeFixedChartField q k) (e.symm z))) •
        EuclideanSpace.basisFun (Fin n) ℝ i
  have hinv : ContMDiffAt 𝓘(ℝ, Model n) (𝓡 n) ∞ e.symm (e q) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) q hzq).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hzq)
  have hC : ContDiffAt ℝ ∞ C (e q) := by
    apply ContDiffAt.sum
    intro i hi
    apply ContDiffAt.smul_const
    apply ContDiffAt.sum
    intro k hk
    have hG := (nativeInverseChartMetricCoefficient_contDiffOn g q i k).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hzq)
    have hK := nativeKoszulScalar_contMDiffAt g X Y (nativeFixedChartField q k) q
      hXq hYq (nativeFixedChartField_contMDiffAt q k q hqt)
    have hK' : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞
        (nativeKoszulScalar g X Y (nativeFixedChartField q k)) (e.symm (e q)) := by
      rw [hbase]
      exact hK
    have hcoord := (hK'.comp (e q) hinv).contDiffAt
    exact hG.mul (contDiffAt_const.mul hcoord)
  apply (et.contMDiffAt_section_iff hqt).mpr
  have hchart : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ e q := contMDiffAt_extChartAt
  apply (hC.contMDiffAt.comp q hchart).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq, extChartAt_source_mem_nhds (I := 𝓡 n) q]
    with r hrU hre
  have hz : e r ∈ e.target := e.map_source hre
  have hbr : e.symm (e r) = r := e.left_inv hre
  have hXr : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (e.symm (e r)) := by
    rw [hbr]
    exact (hX r hrU).contMDiffAt (hU.mem_nhds hrU)
  have hYr : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) (e.symm (e r)) := by
    rw [hbr]
    exact (hY r hrU).contMDiffAt (hU.mem_nhds hrU)
  have hvec : C (e r) = chartVector q (leviCivitaFormula g Y X) (e r) := by
    calc
      _ = ∑ i : Fin n, chartVector q (leviCivitaFormula g Y X) (e r) i •
          EuclideanSpace.basisFun (Fin n) ℝ i := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact (nativeLeviCivita_fixedChart_coordinate g q (e r) hz X Y hXr hYr i).symm
      _ = _ := by
        simpa only [EuclideanSpace.basisFun_repr] using
          (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
            (chartVector q (leviCivitaFormula g Y X) (e r))
  have hcoord := chartVector_eq_native_coordinates q (leviCivitaFormula g Y X) (e r) hz
  rw [hbr] at hcoord
  change (et ⟨r, leviCivitaFormula g Y X r⟩).2 = C (e r)
  exact hcoord.symm.trans hvec.symm

theorem nativeLeviCivita_contMDiffOn
    (X Y : VectorField (n := n) (M := M)) (U : Set M) (hU : IsOpen U)
    (hX : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U)
    (hY : ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) U) :
    ContMDiffOn (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, leviCivitaFormula g Y X x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) U := by
  intro q hq
  exact (nativeLeviCivita_contMDiffAt_of_open g X Y U hU hX hY q hq).contMDiffWithinAt

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
