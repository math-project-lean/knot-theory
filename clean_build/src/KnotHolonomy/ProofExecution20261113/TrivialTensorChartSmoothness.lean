import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Mathlib.Topology.VectorBundle.Constructions

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "TRIVIAL_TENSOR_CHART:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
universe u v
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [hM : IsManifold (𝓡 n) ∞ M]
variable (F : Type v) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {p : ℕ}
include hM

abbrev NativeTensor := Tensor (n := n) (V := Bundle.Trivial M F) p

theorem original_smooth_iff_chart (T : NativeTensor (n := n) (M := M) F (p := p)) :
    SmoothTensor F T ↔
      ∀ (a : M) (β : Fin p → Fin n),
        ContDiffOn ℝ ∞ (fun z : Model n =>
          T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (β j)))
          ((extChartAt (𝓡 n) a).target) := by
  have ht (a : M) : trivializationAt F (Bundle.Trivial M F) a =
      Bundle.Trivial.trivialization M F := Bundle.Trivial.eq_trivialization M F _
  simp only [SmoothTensor, ht, Bundle.Trivial.trivialization, Bundle.Trivial.homeomorphProd,
    TotalSpace.toProd, Set.preimage_univ, Set.inter_univ]
  rfl

run_cmd Lean.logInfo "TRIVIAL_TENSOR_CHART:CRITERION_NOT_PASS"

def smoothNativeTensor : Submodule ℝ (NativeTensor (n := n) (M := M) F (p := p)) where
  carrier := {T | SmoothTensor F T}
  zero_mem' := by
    apply (original_smooth_iff_chart F 0).2
    intro a β
    simpa only [Pi.zero_apply, zero_apply] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model n => (0 : F))
      ((extChartAt (𝓡 n) a).target))
  add_mem' := by
    intro T S hT hS
    apply (original_smooth_iff_chart F (T + S)).2
    intro a β
    simpa only [Pi.add_apply, add_apply] using ((original_smooth_iff_chart F T).1 hT a β).add
      ((original_smooth_iff_chart F S).1 hS a β)
  smul_mem' := by
    intro c T hT
    apply (original_smooth_iff_chart F (c • T)).2
    intro a β
    simpa only [Pi.smul_apply, smul_apply] using (((original_smooth_iff_chart F T).1 hT a β).const_smul c)

theorem smoothNativeTensor_carrier :
    (smoothNativeTensor (n := n) (M := M) (p := p) F : Set
      (NativeTensor (n := n) (M := M) F (p := p))) = {T | SmoothTensor F T} := rfl

theorem smoothNativeTensor_mem (T : NativeTensor (n := n) (M := M) F (p := p)) :
    T ∈ smoothNativeTensor (n := n) (M := M) (p := p) F ↔ SmoothTensor F T := Iff.rfl

def inclusionMap : smoothNativeTensor (n := n) (M := M) (p := p) F →ₗ[ℝ]
    NativeTensor (n := n) (M := M) F (p := p) :=
  (smoothNativeTensor (n := n) (M := M) (p := p) F).subtype

theorem inclusionMap_full_value :
    ⇑(inclusionMap (n := n) (M := M) (p := p) F) = fun T => T.val := rfl

theorem inclusionMap_member (T : smoothNativeTensor (n := n) (M := M) (p := p) F) :
    SmoothTensor F (inclusionMap F T) := T.property

end KnotHolonomy.ProofExecution20261113.TrivialTensorChartSmoothness
run_cmd Lean.logInfo "TRIVIAL_TENSOR_CHART:SOURCE_EOF_NOT_PASS"
