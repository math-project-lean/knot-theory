import KnotHolonomy.ContractRevision20261020.PositiveWeightChartMetric
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeContractions
import KnotHolonomy.ContractRevision20261020.NativeChartLieBracket

/-!
The original metric evaluated on original vector fields is computed in one
fixed actual chart and proved smooth there. These identities are used to
characterize the varying-chart original Levi-Civita formula intrinsically.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Every actual vector has its actual chart push-forward coordinates in the
actual inverse-chart frame, throughout that fixed chart target. -/
theorem vector_eq_chartFrame_sum (a : M)
    (X : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    X ((extChartAt (𝓡 n) a).symm z) =
      ∑ i : Fin n, chartVector a X z i • chartFrame a z i := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  let x := (extChartAt (𝓡 n) a).symm z
  have hx : x ∈ e.baseSet := by
    simpa only [x, e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  have hw : (∑ i : Fin n, chartVector a X z i • EuclideanSpace.basisFun (Fin n) ℝ i) =
      chartVector a X z := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (chartVector a X z)
  symm
  calc
    (∑ i : Fin n, chartVector a X z i • chartFrame a z i) =
        e.symmL ℝ x (∑ i : Fin n, chartVector a X z i • EuclideanSpace.basisFun (Fin n) ℝ i) := by
      simp only [map_sum, map_smul, chartFrame_eq_native_symmL a z hz]
      rfl
    _ = e.symmL ℝ x (chartVector a X z) := congrArg (e.symmL ℝ x) hw
    _ = X x := by
      rw [chartVector_eq_native_coordinates a X z hz, e.symmL_apply (R := ℝ) hx]
      exact (e.continuousLinearEquivAt ℝ x hx).symm_apply_apply (X x)

variable (g : SmoothMetric (n := n) M)

theorem nativeMetricPair_chartExpression (a : M)
    (X Y : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    g.tensor ((extChartAt (𝓡 n) a).symm z)
      (X ((extChartAt (𝓡 n) a).symm z)) (Y ((extChartAt (𝓡 n) a).symm z)) =
      ∑ i : Fin n, ∑ j : Fin n,
        chartMetric g a z i j * chartVector a X z i * chartVector a Y z j := by
  rw [vector_eq_chartFrame_sum a X z hz, vector_eq_chartFrame_sum a Y z hz]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change chartVector a Y z j * (chartVector a X z i * chartMetric g a z i j) = _
  ring

/-- Smoothness of the actual original coordinate vector on the fixed chart,
deduced from genuine bundle-section smoothness of the original vector field. -/
theorem chartVector_contDiffAt (a : M)
    (X : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) :
    ContDiffAt ℝ ∞ (chartVector a X) z := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hx : (extChartAt (𝓡 n) a).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) a).map_target hz
  have hc := (e.contMDiffAt_section_iff hx).mp hX
  have hinv :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) a hz).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)
  have h := (hc.comp z hinv).contDiffAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_target (I := 𝓡 n) a).mem_nhds hz] with w hw
  exact chartVector_eq_native_coordinates a X w hw

theorem chartVector_component_contDiffAt (a : M)
    (X : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun w => chartVector a X w i) z := by
  have h := (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)).contDiff.contDiffAt.comp z
    (chartVector_contDiffAt a X z hz hX)
  simpa only [Function.comp_def, innerSL_apply_apply, EuclideanSpace.basisFun_inner] using h

theorem nativeMetricPair_coordinate_contDiffAt (a : M)
    (X Y : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z))
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) a).symm z)) :
    ContDiffAt ℝ ∞
      (fun w => ∑ i : Fin n, ∑ j : Fin n,
        chartMetric g a w i j * chartVector a X w i * chartVector a Y w j) z := by
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact (((g.coefficients_smooth a i j).contDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)).mul
      (chartVector_component_contDiffAt a X z hz hX i)).mul
        (chartVector_component_contDiffAt a Y z hz hY j)

/-- The original metric pairing is genuinely smooth on actual local vector
fields. The proof uses the original metric's fixed-chart smoothness field. -/
theorem nativeMetricPair_contMDiffAt
    (X Y : VectorField (n := n) (M := M)) (q : M)
    (hX : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => g.tensor x (X x) (Y x)) q := by
  have hz : (extChartAt (𝓡 n) q) q ∈ (extChartAt (𝓡 n) q).target :=
    (extChartAt (𝓡 n) q).map_source (mem_extChartAt_source q)
  have hX' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, X x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    simpa only [extChartAt_to_inv] using hX
  have hY' : ContMDiffAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n)) ∞
      (fun x => (⟨x, Y x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))
      ((extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) q)) := by
    simpa only [extChartAt_to_inv] using hY
  have h := (nativeMetricPair_coordinate_contDiffAt g q X Y _ hz hX' hY').contMDiffAt.comp q
    (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞))
  apply h.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) q] with x hx
  have he := nativeMetricPair_chartExpression g q X Y ((extChartAt (𝓡 n) q) x)
    ((extChartAt (𝓡 n) q).map_source hx)
  have hix : (extChartAt (𝓡 n) q).symm ((extChartAt (𝓡 n) q) x) = x :=
    (extChartAt (𝓡 n) q).left_inv hx
  rw [hix] at he
  exact he

/-- Lowering the output index of the ORIGINAL Christoffel formula gives its
literal metric derivative formula. This uses the proven inverse of the same
actual coordinate metric and no supplied Levi-Civita connection. -/
theorem nativeChristoffel_lower (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j k : Fin n) :
    (∑ out : Fin n, chartMetric g a z k out * christoffel g a z out i j) =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun y => chartMetric g a y k j) z
            (EuclideanSpace.basisFun (Fin n) ℝ i) +
         fderiv ℝ (fun y => chartMetric g a y i k) z
            (EuclideanSpace.basisFun (Fin n) ℝ j) -
         fderiv ℝ (fun y => chartMetric g a y i j) z
            (EuclideanSpace.basisFun (Fin n) ℝ k)) := by
  let B := chartMetric g a z
  let H : Fin n → ℝ := fun l =>
    fderiv ℝ (fun y => chartMetric g a y l j) z (EuclideanSpace.basisFun (Fin n) ℝ i) +
    fderiv ℝ (fun y => chartMetric g a y i l) z (EuclideanSpace.basisFun (Fin n) ℝ j) -
    fderiv ℝ (fun y => chartMetric g a y i j) z (EuclideanSpace.basisFun (Fin n) ℝ l)
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr (actualChartMetric_det_pos g a z hz).ne'
  have hi (l : Fin n) : (∑ out : Fin n, B k out * B⁻¹ out l) = if k = l then 1 else 0 := by
    have h := congrArg (fun C : Matrix (Fin n) (Fin n) ℝ => C k l)
      (Matrix.mul_nonsing_inv B hu)
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  change (∑ out : Fin n, B k out * ((1 / 2 : ℝ) * ∑ l : Fin n, B⁻¹ out l * H l)) =
    (1 / 2 : ℝ) * H k
  calc
    _ = (1 / 2 : ℝ) * ∑ out : Fin n, ∑ l : Fin n, (B k out * B⁻¹ out l) * H l := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro out hout
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = (1 / 2 : ℝ) * ∑ l : Fin n, (∑ out : Fin n, B k out * B⁻¹ out l) * H l := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = (1 / 2 : ℝ) * H k := by simp [hi]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
