import KnotHolonomy.ContractRevision20261020.NativeFixedChartFields
import KnotHolonomy.ContractRevision20261020.NativeChartLieBracket

/-!
The original fixed-chart coordinate fields are actual pullbacks of the
constant coordinate fields. Naturality of the original manifold bracket
therefore proves their commutation throughout the original fixed chart.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The pullback uses the inverse of the actual derivative of the same
fixed chart, and agrees with the literal original fixed-chart field. -/
theorem nativeFixedChartField_mpullback (a x : M)
    (hx : x ∈ (extChartAt (𝓡 n) a).source) (i : Fin n) :
    _root_.VectorField.mpullback (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) a)
      (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) x = nativeFixedChartField a i x := by
  change (mfderiv (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) a) x).inverse
    (EuclideanSpace.basisFun (Fin n) ℝ i) = nativeFixedChartField a i x
  apply (isInvertible_mfderiv_extChartAt (I := 𝓡 n) hx).inverse_apply_eq.mpr
  have hc := nativeFixedChartField_coordinates a ((extChartAt (𝓡 n) a) x)
    ((extChartAt (𝓡 n) a).map_source hx) i
  have hbase : (extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) x) = x :=
    (extChartAt (𝓡 n) a).left_inv hx
  unfold chartVector at hc
  rw [hbase] at hc
  exact hc.symm

/-- Same-field germ equality, on the actual source neighborhood. -/
theorem nativeFixedChartField_mpullback_eventuallyEq (a x : M)
    (hx : x ∈ (extChartAt (𝓡 n) a).source) (i : Fin n) :
    _root_.VectorField.mpullback (𝓡 n) 𝓘(ℝ, Model n) (extChartAt (𝓡 n) a)
      (fun _ => EuclideanSpace.basisFun (Fin n) ℝ i) =ᶠ[𝓝 x] nativeFixedChartField a i := by
  filter_upwards [extChartAt_source_mem_nhds' hx] with y hy
  exact nativeFixedChartField_mpullback a y hy i

set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- The original manifold bracket of the two genuine fixed-chart fields
vanishes at every actual point of that same chart source. -/
theorem nativeFixedChartField_mlieBracket_zero (a x : M)
    (hx : x ∈ (extChartAt (𝓡 n) a).source) (i j : Fin n) :
    _root_.VectorField.mlieBracket (𝓡 n)
      (nativeFixedChartField a i) (nativeFixedChartField a j) x = 0 := by
  letI nativeFixedBracketSecondSmoothness : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : IsManifold (𝓡 n) 2 M)
  let C (k : Fin n) : (z : Model n) → TangentSpace 𝓘(ℝ, Model n) z :=
    fun _ => EuclideanSpace.basisFun (Fin n) ℝ k
  have hC (k : Fin n) :
      ContMDiffAt 𝓘(ℝ, Model n) (𝓘(ℝ, Model n).prod 𝓘(ℝ, Model n)) ∞
        (fun z => (⟨z, C k z⟩ : TotalSpace (Model n) (TangentSpace 𝓘(ℝ, Model n))))
        ((extChartAt (𝓡 n) a) x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hbracket : _root_.VectorField.mlieBracket 𝓘(ℝ, Model n) (C i) (C j) = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin,
      _root_.VectorField.lieBracketWithin_univ]
    funext z
    simp only [_root_.VectorField.lieBracket, C, fderiv_const_apply,
      ContinuousLinearMap.zero_apply, sub_self, Pi.zero_apply]
  have hchart : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n) ∞ (extChartAt (𝓡 n) a) x :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hx)
  have hnatural := _root_.VectorField.mpullback_mlieBracket
    (I := 𝓡 n) (I' := 𝓘(ℝ, Model n))
    ((hC i).mdifferentiableAt (by simp)) ((hC j).mdifferentiableAt (by simp))
    hchart (by simp)
  have hsame := (nativeFixedChartField_mpullback_eventuallyEq a x hx i).mlieBracket_vectorField_eq
    (nativeFixedChartField_mpullback_eventuallyEq a x hx j)
  rw [hbracket, _root_.VectorField.mpullback_zero] at hnatural
  exact hsame.symm.trans hnatural.symm

theorem nativeFixedChartField_mlieBracket_on_chart (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) (i j : Fin n) :
    _root_.VectorField.mlieBracket (𝓡 n)
      (nativeFixedChartField a i) (nativeFixedChartField a j)
        ((extChartAt (𝓡 n) a).symm z) = 0 :=
  nativeFixedChartField_mlieBracket_zero a _ ((extChartAt (𝓡 n) a).map_target hz) i j

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
