import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFrames
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! Exact chart identities for the ORIGINAL Levi-Civita formula.  The native
local extensions have constant coordinates in the very chart used by the
formula, and symmetry of the GIVEN metric makes its Christoffel correction
symmetric. No tangent frame or connection is replaced. -/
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

/-- The original chart push-forward is exactly the original tangent-bundle
trivialization on its actual chart target. -/
theorem chartVector_eq_native_coordinates (q : M)
    (X : VectorField (n := n) (M := M)) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    chartVector q X z =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q
        ⟨(extChartAt (𝓡 n) q).symm z, X ((extChartAt (𝓡 n) q).symm z)⟩).2 := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hx : (extChartAt (𝓡 n) q).symm z ∈ (chartAt (Model n) q).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) q).map_target hz
  have hb : (extChartAt (𝓡 n) q).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using hx
  change mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) q)
    ((extChartAt (𝓡 n) q).symm z) (X ((extChartAt (𝓡 n) q).symm z)) = _
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n) hx]
  exact e.continuousLinearMapAt_apply_of_mem ℝ hb _

/-- The literal native local extension has constant coordinates in the
literal chart used to compute the old covariant jet. -/
theorem chartVector_native_extend (q : M) (v : TangentSpace (𝓡 n) q)
    (z : Model n) (hz : z ∈ (extChartAt (𝓡 n) q).target) :
    chartVector q (FiberBundle.extend (Model n) v) z =
      (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨q, v⟩).2 := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  have hb : (extChartAt (𝓡 n) q).symm z ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt (𝓡 n) q).map_target hz
  rw [chartVector_eq_native_coordinates q _ z hz]
  change (e ⟨(extChartAt (𝓡 n) q).symm z,
    e.symm ((extChartAt (𝓡 n) q).symm z) ((e ⟨q, v⟩).2)⟩).2 = _
  have h := congrArg (fun pair : M × Model n => pair.2)
    (e.apply_mk_symm hb ((e ⟨q, v⟩).2))
  exact h

/-- Hence the coordinate derivative of the same extension vanishes at q. -/
theorem chartVector_native_extend_fderiv_zero (q : M) (v : TangentSpace (𝓡 n) q) :
    fderiv ℝ (chartVector q (FiberBundle.extend (Model n) v))
      ((extChartAt (𝓡 n) q) q) = 0 := by
  have heq : chartVector q (FiberBundle.extend (Model n) v) =ᶠ[
      𝓝 ((extChartAt (𝓡 n) q) q)]
      (fun _ => (trivializationAt (Model n) (TangentSpace (𝓡 n)) q ⟨q, v⟩).2) :=
    Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhds q)
      (fun z hz => chartVector_native_extend q v z hz)
  exact heq.fderiv_eq.trans (fderiv_const_apply _)

theorem chartMetric_symmetric (g : SmoothMetric (n := n) M)
    (q : M) (z : Model n) (i j : Fin n) :
    chartMetric g q z i j = chartMetric g q z j i :=
  g.symmetric _ _ _

/-- Symmetry of the actual metric gives the actual Christoffel symmetry,
without presupposing a bundled Levi-Civita connection. -/
theorem christoffel_symmetric (g : SmoothMetric (n := n) M)
    (q : M) (z : Model n) (out i j : Fin n) :
    christoffel g q z out i j = christoffel g q z out j i := by
  have hfunc (r s : Fin n) :
      (fun y => chartMetric g q y r s) = (fun y => chartMetric g q y s r) :=
    funext (fun y => chartMetric_symmetric g q y r s)
  unfold christoffel
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have h1 : fderiv ℝ (fun y => chartMetric g q y l j) z
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      fderiv ℝ (fun y => chartMetric g q y j l) z
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by rw [hfunc l j]
  have h2 : fderiv ℝ (fun y => chartMetric g q y i l) z
      (EuclideanSpace.basisFun (Fin n) ℝ j) =
      fderiv ℝ (fun y => chartMetric g q y l i) z
        (EuclideanSpace.basisFun (Fin n) ℝ j) := by rw [hfunc i l]
  have h3 : fderiv ℝ (fun y => chartMetric g q y i j) z
      (EuclideanSpace.basisFun (Fin n) ℝ l) =
      fderiv ℝ (fun y => chartMetric g q y j i) z
        (EuclideanSpace.basisFun (Fin n) ℝ l) := by rw [hfunc i j]
  rw [h1, h2, h3]
  ring

/-- The ORIGINAL Levi-Civita correction is symmetric on the ORIGINAL native
extensions of the two point values. This is the exact correction occurring
in the original first jet, so it cancels in its antisymmetrization. -/
theorem leviCivitaFormula_native_extensions_swap (g : SmoothMetric (n := n) M)
    (q : M) (v w : TangentSpace (𝓡 n) q) :
    leviCivitaFormula g (FiberBundle.extend (Model n) v)
      (FiberBundle.extend (Model n) w) q =
    leviCivitaFormula g (FiberBundle.extend (Model n) w)
      (FiberBundle.extend (Model n) v) q := by
  classical
  unfold leviCivitaFormula
  simp only [chartVector_native_extend_fderiv_zero, ContinuousLinearMap.zero_apply,
    WithLp.ofLp_zero, Pi.zero_apply, zero_add]
  apply Finset.sum_congr rfl
  intro out hout
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [christoffel_symmetric g q ((extChartAt (𝓡 n) q) q) out j i]
  ring

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
