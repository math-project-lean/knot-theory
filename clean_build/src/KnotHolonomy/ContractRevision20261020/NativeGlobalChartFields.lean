import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeFixedChartBracket
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Genuine global smooth vector fields equal to one original coordinate
frame on a neighborhood. The common bump preserves one common chart for
all directions and all subsequent native Cartan evaluations. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open NativeCovariantCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- One actual smooth coordinate family, extended globally with a common
bump and unchanged throughout a common neighborhood of the center. -/
theorem exists_globalFixedChartFields (q : M) :
    ∃ X : Fin n → VectorField (n := n) (M := M),
      (∀ i, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,Model n)) ∞
        (fun x => (⟨x, X i x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n))))) ∧
      ∀ᶠ x in 𝓝 q, ∀ i, X i x = nativeFixedChartField q i x := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) q
  obtain ⟨ψ, _, hψ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) q).mem_iff.mp
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt (Model n)
        (TangentSpace (𝓡 n)) q))
  refine ⟨fun i => (ψ : M → ℝ) • nativeFixedChartField q i, ?_, ?_⟩
  · intro i
    exact ψ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hψ
      (nativeFixedChartField_contMDiffOn q i)
  · filter_upwards [ψ.eventuallyEq_one] with x hx
    intro i
    simp only [Pi.smul_apply', hx, Pi.one_apply, one_smul]

/-- The original bracket of the same two extended fields is zero at the
center because both agree there as germs with the actual coordinate fields. -/
theorem globalFixedChartFields_bracket_zero (q : M)
    (X : Fin n → VectorField (n := n) (M := M))
    (hX : ∀ᶠ x in 𝓝 q, ∀ i, X i x = nativeFixedChartField q i x)
    (i j : Fin n) : _root_.VectorField.mlieBracket (𝓡 n) (X i) (X j) q = 0 := by
  have hi : X i =ᶠ[𝓝 q] nativeFixedChartField q i := by
    filter_upwards [hX] with x hx
    exact hx i
  have hj : X j =ᶠ[𝓝 q] nativeFixedChartField q j := by
    filter_upwards [hX] with x hx
    exact hx j
  exact (hi.mlieBracket_vectorField_eq hj).trans
    (nativeFixedChartField_mlieBracket_zero q q (mem_extChartAt_source q) i j)

/-- Literal inverse-chart basis expansion of every actual tangent vector.
Only the original chart differential appears as its scalar coefficients. -/
theorem tangent_eq_sum_fixedChartFields (a x : M)
    (hx : x ∈ (extChartAt (𝓡 n) a).source) (v : TangentSpace (𝓡 n) x) :
    v = ∑ i : Fin n,
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 n) a x))
        (mfderiv (𝓡 n) 𝓘(ℝ,Model n) (extChartAt (𝓡 n) a) x v)) i •
        nativeFixedChartField a i x := by
  let e := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  have hxb : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  have hxc : x ∈ (chartAt (Model n) a).source := by
    simpa only [extChartAt_source] using hx
  let c : Model n :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt (𝓡 n) a x))
      (mfderiv (𝓡 n) 𝓘(ℝ,Model n) (extChartAt (𝓡 n) a) x v)
  have hc : e.continuousLinearMapAt ℝ x v = c := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 n) hxc]
    rfl
  have hb : (∑ i : Fin n, c i • EuclideanSpace.basisFun (Fin n) ℝ i) = c := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr c
  calc
    v = e.symmL ℝ x (e.continuousLinearMapAt ℝ x v) :=
      (e.symmL_continuousLinearMapAt hxb v).symm
    _ = e.symmL ℝ x c := congrArg (e.symmL ℝ x) hc
    _ = e.symmL ℝ x (∑ i : Fin n, c i • EuclideanSpace.basisFun (Fin n) ℝ i) :=
      congrArg (e.symmL ℝ x) hb.symm
    _ = ∑ i : Fin n, c i • nativeFixedChartField a i x := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      congr 1
      rw [e.symmL_apply (R := ℝ) hxb]
      rfl

#print axioms exists_globalFixedChartFields
#print axioms globalFixedChartFields_bracket_zero
#print axioms tangent_eq_sum_fixedChartFields

end KnotHolonomy.ContractRevision20261020.NativeGlobalChartFields
