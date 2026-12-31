import KnotHolonomy.ProofExecution20261113.OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
import KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open private entries_from_fiber_action from
  KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
set_option maxRecDepth 56000
set_option maxHeartbeats 85000000
set_option synthInstance.maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalOneFixedFrameChangeTransfersTheActualPairLimitsThroughTheFullMetricHodgeProjection

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Determine the model matrix in C by testing the transported value on C w.
The input t is an element of the original fiber at q. -/
private theorem change_actual_read
    (S : ASDSetup.Raw.{u} disk ν omega) (q : NativeP S)
    (B C : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (σ : ASDAdjoint.AdjointModel ≃ₗᵢ[ℝ] ASDAdjoint.AdjointModel)
    (hσ : ∀ v x, ASDAdjoint.AdjointFiber.toEnd SU2Model (σ v) (C (B.symm x)) =
      C (B.symm (ASDAdjoint.AdjointFiber.toEnd SU2Model v x)))
    (T : Matrix2 →L[ℝ] Matrix2)
    (hT : ∀ v, T (matrixRead v) = matrixRead (σ v))
    (t : ASDAdjoint.Fiber S.bundle q) :
    T (ASDAdjoint.modelMatrix
        (AdjointUnitaryConjugation.adjointConjugation S.bundle q B t)) =
      ASDAdjoint.modelMatrix
        (AdjointUnitaryConjugation.adjointConjugation S.bundle q C t) := by
  let b := AdjointUnitaryConjugation.adjointConjugation S.bundle q B t
  have hfull : ASDAdjoint.AdjointFiber.toEnd SU2Model b =
      ASDAdjoint.conjugateInFrame S.bundle q B t :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value S.bundle q B) t
  have hb (w : S.bundle.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model b (B w) =
        B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t w) := by
    rw [hfull]
    change B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t (B.symm (B w))) = _
    rw [B.symm_apply_apply]
  have hc (w : S.bundle.Fiber q) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (σ b) (C w) =
        C (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t w) := by
    have hw := hσ b (B w)
    rw [B.symm_apply_apply, hb w, B.symm_apply_apply] at hw
    exact hw
  exact (hT b).trans (entries_from_fiber_action S q C t (σ b) hc).symm

/-- Undo one fixed change of frame. Only the two constant matrix factors
are pulled out of the limit. The two gauge sequences may both vary. -/
private theorem return_to_first_frame
    (A : Matrix2) (hA : star A * A = 1)
    (T : Matrix2 →L[ℝ] Matrix2)
    (hT : ∀ M, T M = A * M * star A)
    (hmul : ∀ M N, T (M * N) = T M * T N)
    (U K : ℕ → SU2) (hK : ∀ n, T (U n : Matrix2) = (K n : Matrix2))
    (P Q : ℕ → Matrix2) (hPQ : ∀ n, T (P n) = Q n)
    (h : CauchySeq (fun n => (K n : Matrix2) * Q n * star (K n : Matrix2))) :
    CauchySeq (fun n => (U n : Matrix2) * P n * star (U n : Matrix2)) := by
  have hstar (M : Matrix2) : T (star M) = star (T M) := by
    rw [hT, hT]
    simp only [star_mul, star_star, mul_assoc]
  have recover (M : Matrix2) : star A * T M * A = M := by
    calc
      star A * T M * A = (star A * A) * M * (star A * A) := by
        rw [hT]
        simp only [mul_assoc]
      _ = M := by rw [hA, one_mul, mul_one]
  let X (n : ℕ) := (U n : Matrix2) * P n * star (U n : Matrix2)
  let Y (n : ℕ) := (K n : Matrix2) * Q n * star (K n : Matrix2)
  have hXY (n : ℕ) : T (X n) = Y n := by
    dsimp only [X, Y]
    rw [hmul, hmul, hstar, hK n, hPQ n]
  have hback : X = fun n => star A * Y n * A := by
    funext n
    rw [← hXY n, recover]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (show CauchySeq Y from h)
  have hleft : Tendsto (fun _ : ℕ => star A) atTop (𝓝 (star A)) :=
    tendsto_const_nhds
  have hright : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun n => star A * Y n * A) atTop (𝓝 (star A * y * A)) :=
    (hleft.mul hy).mul hright
  change CauchySeq X
  rw [hback]
  exact hlim.cauchySeq

/-- The reading at a fixed index is real linear on the entire adjoint
fiber. Both multiplication factors belong to that same index. -/
private theorem linear_read_in_first_frame
    (S : ASDSetup.Raw.{u} disk ν omega) (q : NativeP S)
    (B : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model) (U : ℕ → SU2) :
    ∃ L : ℕ → ASDAdjoint.Fiber S.bundle q →ₗ[ℝ] Matrix2,
      ∀ n t, L n t = (U n : Matrix2) * ASDAdjoint.modelMatrix
        (AdjointUnitaryConjugation.adjointConjugation S.bundle q B t) *
          star (U n : Matrix2) := by
  let R := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let M : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 :=
    { toFun := ASDAdjoint.modelMatrix
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  let J (g : SU2) : Matrix2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun A => (g : Matrix2) * A * star (g : Matrix2)
      map_add' := by
        intro A B'
        change (g : Matrix2) * (A + B') * star (g : Matrix2) =
          (g : Matrix2) * A * star (g : Matrix2) +
          (g : Matrix2) * B' * star (g : Matrix2)
        rw [mul_add, add_mul]
      map_smul' := by
        intro r A
        change (g : Matrix2) * (r • A) * star (g : Matrix2) =
          r • ((g : Matrix2) * A * star (g : Matrix2))
        rw [mul_smul_comm, smul_mul_assoc] }
  let b := AdjointUnitaryConjugation.adjointConjugation S.bundle q B
  exact ⟨fun n => (J (U n)).comp (M.comp b.toLinearEquiv.toLinearMap),
    fun _ _ => rfl⟩

/-- Pointwise convergence of matrix readings passes through the signed
volume coefficient, the complementary pairs and both inverse Gram factors. -/
private theorem hodge_pair_cauchy
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : ℕ → (TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F))
    (L : ℕ → F →ₗ[ℝ] Matrix2)
    (h : ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
      CauchySeq (fun n => L n (W n v)))
    (v : Fin 2 → TangentSpace (𝓡 4) q) :
    CauchySeq (fun n => L n (((1 / 2 : ℝ) •
      (W n + ASDGeometry.hodgeAt G g q (W n))) v)) := by
  let P := Fin 2 → TangentSpace (𝓡 4) q
  let X (n : ℕ) (w : P) := L n (W n w)
  have hpoint (w : P) : ∃ y, Tendsto (fun n => X n w) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (h w)
  choose Y hY using hpoint
  let pair (k l : Fin 4) : P :=
    ![ASDGeometry.tangentFrame G q k, ASDGeometry.tangentFrame G q l]
  let gram := (ASDGeometry.metricGram G g q)⁻¹
  let raised (Z : P → Matrix2) (i j : Fin 4) :=
    ∑ k : Fin 4, ∑ l : Fin 4,
      (gram i k * gram j l) • Z (pair k l)
  have hr (i j : Fin 4) :
      Tendsto (fun n => raised (X n) i j) atTop (𝓝 (raised Y i j)) := by
    unfold raised
    apply tendsto_finsetSum
    intro k _
    apply tendsto_finsetSum
    intro l _
    exact (hY (pair k l)).const_smul (gram i k * gram j l)
  let volume := ASDGeometry.volumeCoefficient G g q
  let first (k : Fin 6) := ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)
  let second (k : Fin 6) := ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)
  let coeff (k : Fin 6) := ASDGeometry.twoFormBasis G q k v
  let H (Z : P → Matrix2) :=
    ∑ k : Fin 6, coeff k • (volume • raised Z (first k) (second k))
  have hh : Tendsto (fun n => H (X n)) atTop (𝓝 (H Y)) := by
    unfold H
    apply tendsto_finsetSum
    intro k _
    exact ((hr (first k) (second k)).const_smul volume).const_smul (coeff k)
  have hplus :
      Tendsto (fun n => (1 / 2 : ℝ) • (X n v + H (X n)))
        atTop (𝓝 ((1 / 2 : ℝ) • (Y v + H Y))) :=
    ((hY v).add hh).const_smul (1 / 2 : ℝ)
  have expand :
      (fun n => L n (((1 / 2 : ℝ) •
        (W n + ASDGeometry.hodgeAt G g q (W n))) v)) =
      fun n => (1 / 2 : ℝ) • (X n v + H (X n)) := by
    funext n
    simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      map_smul, map_add, map_sum, H, coeff, volume, raised, first, second, gram, X, pair]
  rw [expand]
  exact hplus.cauchySeq

theorem a_single_special_unitary_reading_in_the_second_frame_suffices_for_all_actual_self_dual_pair_limits :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (q : NativeP S) (B C : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (U : ℕ → SU2),
      ∃ K : ℕ → SU2,
        (∀ n w, op (K n : Matrix2) (C w) = C (B.symm (op (U n : Matrix2) (B w)))) ∧
        ∀ W : ℕ → ASDClosedGraph.TwoForm E,
          (∀ v : Fin 2 → TangentSpace (𝓡 4) q,
            CauchySeq (fun n => (K n : Matrix2) * ASDAdjoint.modelMatrix
              (AdjointUnitaryConjugation.adjointConjugation E q C (W n q v)) * star (K n : Matrix2))) →
          ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
            CauchySeq (fun n => (U n : Matrix2) * ASDAdjoint.modelMatrix
              (AdjointUnitaryConjugation.adjointConjugation E q B (plus (W n) q v)) * star (U n : Matrix2)) := by
  intro Knot disk ν omega S E op plus q B C U
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let D : SU2Model ≃ₗᵢ[ℂ] SU2Model := B.symm.trans C
  let A := op.symm D.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hA, _, _, _, σ, T, Φ, hσ, hT, hop, _, hread, hΦ, hmul⟩ :=
    each_unitary_identification_transports_the_actual_adjoint_matrix_and_all_special_unitary_values D
  let K (n : ℕ) := Φ (U n)
  have hK (n : ℕ) : T (U n : Matrix2) = (K n : Matrix2) := hΦ (U n)
  have hDC (w : E.Fiber q) : D (B w) = C w := by
    change C (B.symm (B w)) = C w
    rw [B.symm_apply_apply]
  refine ⟨K, ?_, ?_⟩
  · intro n w
    have hx : op (T (U n : Matrix2)) (D (B w)) =
        D (op (U n : Matrix2) (B w)) := hop (U n : Matrix2) (B w)
    rw [hK n, hDC w] at hx
    exact hx
  intro W hW v
  let P (w : Fin 2 → TangentSpace (𝓡 4) q) (n : ℕ) :=
    ASDAdjoint.modelMatrix
      (AdjointUnitaryConjugation.adjointConjugation E q B (W n q w))
  let Q (w : Fin 2 → TangentSpace (𝓡 4) q) (n : ℕ) :=
    ASDAdjoint.modelMatrix
      (AdjointUnitaryConjugation.adjointConjugation E q C (W n q w))
  have hPQ (w : Fin 2 → TangentSpace (𝓡 4) q) (n : ℕ) :
      T (P w n) = Q w n :=
    change_actual_read S q B C σ hσ T hread (W n q w)
  obtain ⟨L, hL⟩ := linear_read_in_first_frame S q B U
  have hfirst (w : Fin 2 → TangentSpace (𝓡 4) q) :
      CauchySeq (fun n => L n (W n q w)) := by
    simp only [hL]
    exact return_to_first_frame A hA T hT hmul U K hK (P w) (Q w) (hPQ w) (hW w)
  have hprojected : CauchySeq (fun n => L n (plus (W n) q v)) :=
    hodge_pair_cauchy S.completion S.metricData.metric q
      (F := ASDAdjoint.Fiber E q) (fun n => W n q) L hfirst v
  simp only [hL] at hprojected
  exact hprojected

end KnotHolonomy.ProofExecution20261113.OriginalOneFixedFrameChangeTransfersTheActualPairLimitsThroughTheFullMetricHodgeProjection
