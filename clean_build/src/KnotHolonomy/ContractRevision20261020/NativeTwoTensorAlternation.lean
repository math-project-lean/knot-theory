import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorAssembly
import KnotHolonomy.ContractRevision20261020.NativeWeakCurvatureConstruction

/-! The continuous half-antisymmetrization in the original real tensor
fibers. It fixes every original alternating two-form exactly and commutes
with the genuine tangent/fiber chart maps. This lets tensor reconstruction
produce one original TwoForm, while retaining the same physical class. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev CovariantWeakSobolev
open NativeFixedChartTensorAssembly NativeWeakCurvatureConstruction

section Algebra
variable {X W : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def nativeTwoModelAlternation
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) W) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) W :=
  (1/2 : ℝ) • (B - B.domDomCongr (Equiv.swap 0 1))

def nativeAlternatingProjection
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) W) : X [⋀^Fin 2]→L[ℝ] W where
  toContinuousMultilinearMap := nativeTwoModelAlternation B
  map_eq_zero_of_eq' v i j h hne := by
    have h01 := fin_two_equal_coordinates v i j h hne
    have hswap : v ∘ Equiv.swap (0 : Fin 2) 1 = v := by
      funext k
      fin_cases k <;> simp [h01]
    change (1/2 : ℝ) • (B v - B (v ∘ Equiv.swap (0 : Fin 2) 1)) = 0
    rw [hswap,sub_self,smul_zero]

theorem nativeAlternatingProjection_apply
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) W) (v : Fin 2 → X) :
    nativeAlternatingProjection B v =
      (1/2 : ℝ) • (B v - B (v ∘ Equiv.swap (0 : Fin 2) 1)) := rfl

theorem nativeAlternatingProjection_fixes (A : X [⋀^Fin 2]→L[ℝ] W) :
    nativeAlternatingProjection A.toContinuousMultilinearMap = A := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [nativeAlternatingProjection_apply]
  change (1/2 : ℝ) • (A v - A (v ∘ Equiv.swap (0 : Fin 2) 1)) = A v
  have hswap : A (v ∘ Equiv.swap (0 : Fin 2) 1) = -A v := by
    simpa only [ContinuousAlternatingMap.coe_toAlternatingMap] using
      A.toAlternatingMap.map_swap v (show (0 : Fin 2) ≠ 1 by decide)
  rw [hswap,sub_neg_eq_add,
    ← two_smul ℝ (A v),smul_smul]
  norm_num

end Algebra

section Model
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem nativeTwoModelAlternation_continuous :
    Continuous (nativeTwoModelAlternation (X := X) (W := W)) := by
  change Continuous (fun B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) W =>
    (1/2 : ℝ) • (B - B.domDomCongr (Equiv.swap 0 1)))
  exact (continuous_id.sub
    (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ X W (Equiv.swap (0 : Fin 2) 1)).continuous).const_smul
      (1/2 : ℝ)

end Model

section Chart
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

theorem nativeFixedChartModelTensor_alternation
    (T : Tensor (n := n) (V := V) 2) (a x : M) :
    nativeFixedChartModelTensor F (V := V) a
      (fun y => (nativeAlternatingProjection (T y)).toContinuousMultilinearMap) x =
        nativeTwoModelAlternation (nativeFixedChartModelTensor F a T x) := by
  let e := trivializationAt F V a
  let et := trivializationAt (Model n) (TangentSpace (𝓡 n)) a
  apply ContinuousMultilinearMap.ext
  intro v
  change e.continuousLinearMapAt ℝ x
      ((1/2 : ℝ) • (T x (fun j => et.symmL ℝ x (v j)) -
        T x ((fun j => et.symmL ℝ x (v j)) ∘ Equiv.swap (0 : Fin 2) 1))) =
    (1/2 : ℝ) • (e.continuousLinearMapAt ℝ x (T x (fun j => et.symmL ℝ x (v j))) -
      e.continuousLinearMapAt ℝ x
        (T x (fun j => et.symmL ℝ x ((v ∘ Equiv.swap (0 : Fin 2) 1) j))))
  rw [map_smul,map_sub]
  rfl

theorem nativeFixedChartModelTensor_alternation_continuousOn
    (T : Tensor (n := n) (V := V) 2) (a : M) (U : Set M)
    (hT : ContinuousOn (nativeFixedChartModelTensor F a T) U) :
    ContinuousOn (nativeFixedChartModelTensor F (V := V) a
      (fun y => (nativeAlternatingProjection (T y)).toContinuousMultilinearMap)) U := by
  apply (nativeTwoModelAlternation_continuous.comp_continuousOn hT).congr
  exact fun x hx => nativeFixedChartModelTensor_alternation F T a x

end Chart

#print axioms nativeAlternatingProjection_fixes
#print axioms nativeFixedChartModelTensor_alternation
#print axioms nativeFixedChartModelTensor_alternation_continuousOn

end KnotHolonomy.ContractRevision20261020.NativeTwoTensorAlternation
