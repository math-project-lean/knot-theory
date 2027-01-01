import KnotHolonomy.ContractRevision20261020.PositiveWeightSmoothTensor
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The ORIGINAL chartFrame and FiberBundle.extend are identified inside
their actual common chart. These are native tangent-fiber identities, not
substitute frames or assumptions about the smooth tensor under study. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The literal inverse-chart derivative defining the old frame equals the
inverse of the literal native tangent-bundle trivialization. -/
theorem chartFrame_eq_native_symmL (q : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) (i : Fin n) :
    chartFrame q z i =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q).symmL ℝ
        ((extChartAt (𝓡 n) q).symm z) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  have hx : (extChartAt (𝓡 n) q).symm z ∈ (chartAt (Model n) q).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) q).map_target hz
  have h := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := q) hx
  rw [(extChartAt (𝓡 n) q).right_inv hz] at h
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  rw [chartFrame, h]
  rfl

/-- In its actual native chart, the old local extension is a fixed finite
linear combination of the old coordinate frame. -/
theorem native_extend_eq_sum_chartFrame (q : M) (v : TangentSpace (𝓡 n) q)
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    FiberBundle.extend (Model n) v ((extChartAt (𝓡 n) q).symm z) =
      ∑ i : Fin n,
        (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨q, v⟩).2 i •
          chartFrame q z i := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  let w : Model n := (e ⟨q, v⟩).2
  have hx : (extChartAt (𝓡 n) q).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz
  have hw : (∑ i : Fin n, w i • EuclideanSpace.basisFun (Fin n) ℝ i) = w := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  change e.symm ((extChartAt (𝓡 n) q).symm z) w = _
  rw [← e.symmL_apply (R := ℝ) hx w]
  conv_lhs => rw [← hw]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chartFrame_eq_native_symmL q z hz i]

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
