import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeCoreTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisBracket
universe u

/-- The actual orbifold chart's own unitary frame preserves the original
adjoint commutator. This uses only its given frame-conjugation identity,
without a preferred-frame measurable read or any inverse. -/
theorem same_actual_orbifold_frame_preserves_the_original_adjoint_commutator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) {nu : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E nu omega)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
    (x y : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint nu C.chart z)) :
    C.fiberIsometry z (originalAdjointCommutator (E.Fiber
      (ASDAdjoint.coverPoint nu C.chart z)) x y) =
      originalModelCommutatorBilinear (C.fiberIsometry z x) (C.fiberIsometry z y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let U := C.unitaryFrame z
  let L := C.fiberIsometry z
  have hL (T : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint nu C.chart z))
      (v : ASDSectors.SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd _ (L T) v =
        U (ASDAdjoint.AdjointFiber.toEnd _ T (U.symm v)) := by
    exact DFunLike.congr_fun (C.frame_conjugation z T) v
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _
      (L (originalAdjointCommutator (E.Fiber (ASDAdjoint.coverPoint nu C.chart z)) x y)) =
    ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear (L x) (L y))
  rw [originalModelCommutatorBilinear_full_value]
  apply ContinuousLinearMap.ext
  intro v
  change ASDAdjoint.AdjointFiber.toEnd _
      (L (originalAdjointCommutator (E.Fiber (ASDAdjoint.coverPoint nu C.chart z)) x y)) v =
    ASDAdjoint.AdjointFiber.toEnd _ (L x) (ASDAdjoint.AdjointFiber.toEnd _ (L y) v) -
      ASDAdjoint.AdjointFiber.toEnd _ (L y) (ASDAdjoint.AdjointFiber.toEnd _ (L x) v)
  simp only [hL, LinearIsometryEquiv.symm_apply_apply]
  change U (ASDAdjoint.AdjointFiber.toEnd _ x
      (ASDAdjoint.AdjointFiber.toEnd _ y (U.symm v)) -
    ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x (U.symm v))) = _
  exact map_sub U _ _

/-- The literal full-cover rank-two read of the original connection bracket
block is the same model bracket of the two literal original rank-one reads.
The actual cover tangent and chart fiber isometry are retained. -/
theorem same_actual_full_cover_rank_one_bracket_has_its_literal_model_read
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) {nu : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E nu omega) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ (a b : ASDAdjoint.CovariantTensor E 1) (block : ASDAdjoint.CovariantTensor E 2),
      (∀ (q : ASDGeometry.Complement G)
          (v w : Fin 1 → TangentSpace (𝓡 4) q),
        block q (Fin.append v w) =
          originalAdjointCommutator (E.Fiber q) (a q v) (b q w)) →
      ∀ (z : ASDAdjoint.OffAxisSource (G := G) nu C.chart)
        (v w : Fin 1 → Model 4),
        actualOriginalNativeTensorRawCoverRead E C 2 block z.val (Fin.append v w) =
          originalModelCommutatorBilinear
            (actualOriginalNativeTensorRawCoverRead E C 1 a z.val v)
            (actualOriginalNativeTensorRawCoverRead E C 1 b z.val w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a b block hBlock z v w
  rw [actual_original_native_tensor_raw_cover_read_apply,
    actual_original_native_tensor_raw_cover_read_apply,
    actual_original_native_tensor_raw_cover_read_apply]
  have hInputs :
      (fun i : Fin 2 => ASDAdjoint.coverTangent nu C.chart z (Fin.append v w i)) =
        Fin.append (fun i : Fin 1 => ASDAdjoint.coverTangent nu C.chart z (v i))
          (fun i : Fin 1 => ASDAdjoint.coverTangent nu C.chart z (w i)) := by
    funext i
    fin_cases i <;> rfl
  rw [hInputs, hBlock]
  exact same_actual_orbifold_frame_preserves_the_original_adjoint_commutator E C z _ _

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisBracket
