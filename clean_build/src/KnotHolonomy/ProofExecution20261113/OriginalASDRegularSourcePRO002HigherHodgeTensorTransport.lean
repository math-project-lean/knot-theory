import KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherNativeOrientation
import Mathlib.LinearAlgebra.Multilinear.Basis

noncomputable section
open Set Filter Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeTensorTransport

open OriginalASDRegularSourcePRO002HigherHodgeFrame
open OriginalASDRegularSourcePRO002HigherHodgeConnectionAction
open OriginalASDRegularSourcePRO002HigherHodgeAlgebra
open private lastSlots lastSlots_apply update_append_left evaluate_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace
open private antisymmetricPart antisymmetricPart_read from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open private native_hodge_on_metricFrame preferredOrientationSign from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference

/-- Evaluation at the unchanged final two vectors is multilinear in the
original derivative prefix. No basis or chart selector is differentiated. -/
def samePrefixEvaluation
    {V W : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {p : ℕ} (T : V [×p+2]→L[ℝ] W) (y : Fin 2 → V) :
    MultilinearMap ℝ (fun _ : Fin p => V) W where
  toFun x := T (Fin.append x y)
  map_update_add' {dec} x i v w := by
    have hdec : dec = instDecidableEqFin p := Subsingleton.elim _ _
    cases hdec
    classical
    simpa only [update_append_left] using
      T.map_update_add (Fin.append x y) (Fin.castAdd 2 i) v w
  map_update_smul' {dec} x i c v := by
    have hdec : dec = instDecidableEqFin p := Subsingleton.elim _ _
    cases hdec
    classical
    simpa only [update_append_left] using
      T.map_update_smul (Fin.append x y) (Fin.castAdd 2 i) c v

/-- Equality of the actual signed rows on a basis extends to every original
prefix vector, while the two final basis slots are kept in their order. -/
theorem same_basis_rows_extend_to_every_prefix
    {V W : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {p : ℕ} (b : Module.Basis (Fin 4) ℝ V) (s : ℝ)
    (T U : V [×p+2]→L[ℝ] W)
    (h : ∀ (β : Fin p → Fin 4) (i j : Fin 4),
      U (Fin.append (fun r => b (β r)) ![b i,b j]) =
        projectedLinear s (fun k l => T (Fin.append (fun r => b (β r)) ![b k,b l])) i j) :
    ∀ (x : Fin p → V) (i j : Fin 4),
      U (Fin.append x ![b i,b j]) =
        projectedLinear s (fun k l => T (Fin.append x ![b k,b l])) i j := by
  let E := MultilinearMap ℝ (fun _ : Fin p => V) W
  let R : Fin 4 → Fin 4 → E := fun k l => samePrefixEvaluation T ![b k,b l]
  let ev (x : Fin p → V) : E →ₗ[ℝ] W := {
    toFun := fun f => f x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hmap (i j : Fin 4) : samePrefixEvaluation U ![b i,b j] =
      projectedLinear s R i j := by
    apply Module.Basis.ext_multilinear (fun _ : Fin p => b)
    intro β
    calc
      samePrefixEvaluation U ![b i,b j] (fun r => b (β r)) =
          projectedLinear s (fun k l => R k l (fun r => b (β r))) i j := h β i j
      _ = (projectedLinear s R i j) (fun r => b (β r)) :=
        (real_linear_coefficient_action_commutes_with_projected_rows
          (ev (fun r => b (β r))) s R i j).symm
  intro x i j
  calc
    U (Fin.append x ![b i,b j]) = (projectedLinear s R i j) x :=
      congrArg (fun f : E => f x) (hmap i j)
    _ = projectedLinear s (fun k l => T (Fin.append x ![b k,b l])) i j :=
      real_linear_coefficient_action_commutes_with_projected_rows (ev x) s R i j

/-- The existing physical self-dual projection applied to the existing
antisymmetric part of one original two-slot tensor. -/
def samePhysicalLastProjection
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : TangentSpace (𝓡 4) q [×2]→L[ℝ] F) :
    TangentSpace (𝓡 4) q [×2]→L[ℝ] F :=
  ((1 / 2 : ℝ) • (antisymmetricPart T +
    ASDGeometry.hodgeAt G g q (antisymmetricPart T))).toContinuousMultilinearMap

theorem samePhysicalLastProjection_anchored_value
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (hq : q ∈ (extChartAt (𝓡 4) a).source)
      {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [×2]→L[ℝ] F) (i j : Fin 4),
      let e := fun k => LocalMetricFrame.frameField g a k q
      samePhysicalLastProjection G g q T ![e i,e j] =
        projectedLinear (if 0 < ASDGeometry.orientationForm G q e then 1 else -1)
          (fun k l => T ![e k,e l]) i j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hq F _ _ T i j e
  have hs := same_physical_hodge_on_anchored_frame_all_slots G g a q hq
    (antisymmetricPart T) i j
  dsimp only at hs
  change ((1 / 2 : ℝ) • (antisymmetricPart T +
    ASDGeometry.hodgeAt G g q (antisymmetricPart T))) ![e i,e j] = _
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
  rw [hs, projectedLinear_value]
  simp only [antisymmetricPart_read, antisymmetricRow]
  rfl

theorem samePhysicalLastProjection_original_CFC_value
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [×2]→L[ℝ] F) (i j : Fin 4),
      let e := CovariantSobolev.metricFrame g q
      samePhysicalLastProjection G g q T ![e i,e j] =
        projectedLinear (preferredOrientationSign G q) (fun k l => T ![e k,e l]) i j := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ T i j e
  have hs := native_hodge_on_metricFrame G g q (antisymmetricPart T) i j
  change ((1 / 2 : ℝ) • (antisymmetricPart T +
    ASDGeometry.hodgeAt G g q (antisymmetricPart T))) ![e i,e j] = _
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
  rw [hs, projectedLinear_value]
  simp only [antisymmetricPart_read, antisymmetricRow]
  rfl

/-- The anchored row identity is an equality of the original physical
last-two-slot tensors. It therefore applies to the distinct preferred CFC
frame without asserting equality of the two frames or any frame measurability. -/
theorem same_anchored_rows_determine_original_physical_last_slots
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (a q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (hq : q ∈ (extChartAt (𝓡 4) a).source)
      {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (p : ℕ) (T U : TangentSpace (𝓡 4) q [×p+2]→L[ℝ] F),
      let e := fun k => LocalMetricFrame.frameField g a k q
      (∀ (β : Fin p → Fin 4) (i j : Fin 4),
        U (fun t => e (Fin.append β ![i,j] t)) =
          projectedLinear (if 0 < ASDGeometry.orientationForm G q e then 1 else -1)
            (fun k l => T (fun t => e (Fin.append β ![k,l] t))) i j) →
      ∀ x : Fin p → TangentSpace (𝓡 4) q,
        lastSlots U x = samePhysicalLastProjection G g q (lastSlots T x) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hq F _ _ p T U e hRows x
  let b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      (anchoredFrameEquiv g a q hq).toLinearEquiv
  have hb (i : Fin 4) : b i = e i := by
    simpa [b, e] using anchoredFrameEquiv_axis g a q hq i
  have hpair (i j : Fin 4) : (fun t : Fin 2 => e (![i,j] t)) = ![e i,e j] := by
    funext t
    fin_cases t <;> rfl
  have hBasis (β : Fin p → Fin 4) (i j : Fin 4) :
      U (Fin.append (fun r => b (β r)) ![b i,b j]) =
        projectedLinear (if 0 < ASDGeometry.orientationForm G q e then 1 else -1)
          (fun k l => T (Fin.append (fun r => b (β r)) ![b k,b l])) i j := by
    simpa only [evaluate_append, hpair, hb] using hRows β i j
  have hPrefix := same_basis_rows_extend_to_every_prefix b
    (if 0 < ASDGeometry.orientationForm G q e then 1 else -1) T U hBasis
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin 2 => b)
  intro v
  have hv : (fun t : Fin 2 => b (v t)) = ![e (v 0),e (v 1)] := by
    funext t
    fin_cases t <;> exact hb _
  change lastSlots U x (fun t => b (v t)) =
    samePhysicalLastProjection G g q (lastSlots T x) (fun t => b (v t))
  rw [hv, samePhysicalLastProjection_anchored_value G g a q hq]
  simpa only [lastSlots_apply, hb] using hPrefix x (v 0) (v 1)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeTensorTransport
