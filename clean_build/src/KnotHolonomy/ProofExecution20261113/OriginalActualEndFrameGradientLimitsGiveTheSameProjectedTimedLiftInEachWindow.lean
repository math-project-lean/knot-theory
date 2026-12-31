import KnotHolonomy.ProofExecution20261113.OriginalOneFixedFrameChangeTransfersTheActualPairLimitsThroughTheFullMetricHodgeProjection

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

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalOneFixedFrameChangeTransfersTheActualPairLimitsThroughTheFullMetricHodgeProjection
set_option maxRecDepth 56000
set_option maxHeartbeats 90000000
set_option synthInstance.maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalActualEndFrameGradientLimitsGiveTheSameProjectedTimedLiftInEachWindow

universe u

private theorem end_unitary_read {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    let q := ASDGeometry.endPoint G side p hp
    ∃ U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model, ∀ z, ASDReference.endCoefficient E side q z = U z := by
  let := G.ambientCharts
  let := G.ambientManifold
  let q := ASDGeometry.endPoint G side p hp
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  let e := if side then E.outer else E.inner
  let : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  have hBase : q.val ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  let c := e.continuousLinearEquivAt ℂ q.val hBase
  have hNorm (w : SU2Model) : ‖c.symm w‖ = ‖w‖ := by
    rw [show c.symm w = e.symmL ℂ q.val w from
      congrFun (e.symm_continuousLinearEquivAt_eq hBase) w]
    have hInner : inner ℂ (e.symmL ℂ q.val w) (e.symmL ℂ q.val w) = inner ℂ w w := by
      cases side
      · exact E.inner_unitary pe w w
      · exact E.outer_unitary pe w w
    have hSq := congrArg (RCLike.re (K := ℂ)) hInner
    rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at hSq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hSq
  let U : SU2Model ≃ₗᵢ[ℂ] E.Fiber q := ⟨c.symm.toLinearEquiv, hNorm⟩
  refine ⟨U.symm, ?_⟩
  intro z
  change _ = c z
  rw [Trivialization.continuousLinearEquivAt_apply]
  cases side <;> rfl

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- A coefficient formula for the action on vectors determines the two
columns in the original orthonormal basis of the model. -/
private theorem matrix_from_end_coefficients
    (S : ASDSetup.Raw.{u} disk ν omega)
    (q : NativeP S) (C : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (t : ASDAdjoint.Fiber S.bundle q) (M : Matrix2)
    (h : ∀ z, C (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t z) =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * C z j)) :
    ASDAdjoint.modelMatrix
      (AdjointUnitaryConjugation.adjointConjugation S.bundle q C t) = M := by
  let b := AdjointUnitaryConjugation.adjointConjugation S.bundle q C t
  have hfull : ASDAdjoint.AdjointFiber.toEnd SU2Model b =
      ASDAdjoint.conjugateInFrame S.bundle q C t :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value S.bundle q C) t
  have hact (x : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model b x =
        WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * x j) := by
    rw [hfull]
    change C (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t (C.symm x)) = _
    rw [h, C.apply_symm_apply]
  funext i j
  let x := EuclideanSpace.basisFun (Fin 2) ℂ j
  have hi : ASDAdjoint.AdjointFiber.toEnd SU2Model b x i =
      ∑ l : Fin 2, M i l * x l :=
    congrArg (fun y : SU2Model => y i) (hact x)
  change ASDAdjoint.AdjointFiber.toEnd SU2Model b x i = M i j
  rw [hi]
  simp [x, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- Both members of any ordered tangent pair have preimages under the
same actual end differential. No restriction on their time components. -/
private theorem actual_pair_preimages
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
    (v : Fin 2 → TangentSpace (𝓡 4) (ASDGeometry.endPoint S.completion side p hp)) :
    ∃ x y : TangentSpace Completion.ambientEndModel p,
      v = ![ASDGeometry.endVector S.completion side p hp x,
            ASDGeometry.endVector S.completion side p hp y] := by
  obtain ⟨e, he⟩ := original_actual_endVector_is_continuous_linear_equivalence
    S.completion side p hp
  have restore (i : Fin 2) :
      ASDGeometry.endVector S.completion side p hp (e.symm (v i)) = v i :=
    (he (e.symm (v i))).symm.trans (e.apply_symm_apply (v i))
  refine ⟨e.symm (v 0), e.symm (v 1), ?_⟩
  rw [restore 0, restore 1]
  funext i
  fin_cases i <;> rfl

/-- Conjugate both terms at index n by K n before taking their limits.
The velocity multiplying the first term belongs to the other argument. -/
private theorem cauchy_signed_wedge
    (K : ℕ → SU2) (x y : ℝ) (X Y : ℕ → Matrix2)
    (hX : CauchySeq (fun n => (K n : Matrix2) * X n * star (K n : Matrix2)))
    (hY : CauchySeq (fun n => (K n : Matrix2) * Y n * star (K n : Matrix2))) :
    CauchySeq (fun n => (K n : Matrix2) *
      (x • ((2 * Real.pi^2) • Y n) - y • ((2 * Real.pi^2) • X n)) *
      star (K n : Matrix2)) := by
  let J (n : ℕ) (M : Matrix2) := (K n : Matrix2) * M * star (K n : Matrix2)
  have hsub (n : ℕ) (M N : Matrix2) : J n (M - N) = J n M - J n N := by
    unfold J
    rw [mul_sub, sub_mul]
  have hscalar (n : ℕ) (r : ℝ) (M : Matrix2) : J n (r • M) = r • J n M := by
    unfold J
    rw [mul_smul_comm, smul_mul_assoc]
  let c : ℝ := 2 * Real.pi^2
  have expand :
      (fun n => J n (x • (c • Y n) - y • (c • X n))) =
        fun n => x • (c • J n (Y n)) - y • (c • J n (X n)) := by
    funext n
    rw [hsub, hscalar, hscalar, hscalar, hscalar]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
    (show CauchySeq (fun n => J n (X n)) from hX)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (show CauchySeq (fun n => J n (Y n)) from hY)
  have hleft : Tendsto (fun n => x • (c • J n (Y n))) atTop (𝓝 (x • (c • b))) :=
    (hb.const_smul c).const_smul x
  have hright : Tendsto (fun n => y • (c • J n (X n))) atTop (𝓝 (y • (c • a))) :=
    (ha.const_smul c).const_smul y
  change CauchySeq (fun n => J n (x • (c • Y n) - y • (c • X n)))
  rw [expand]
  exact (hleft.sub hright).cauchySeq

/-- Evaluate the timed lift on its prescribed pair. The same endpoint
unitary reads the output vector and the input vector in the action law. -/
private theorem original_wedge_matrix
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    let q := ASDGeometry.endPoint S.completion side p hp
    let y := ASDGeometry.endBoundaryPoint S.completion side p hp
    ∀ (C : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (_ : ∀ z, ASDReference.endCoefficient S.bundle side q z = C z)
      («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
      (path : Bool → ℝ → Perturbation) (a : ActualCore S)
      (R : EndRestrictionOutput S (coreConnection S a))
      (W : ASDClosedGraph.TwoForm S.bundle),
      actualTimedLift S «Π₀» V path (coreConnection S a) R W →
      ∀ v w : TangentSpace Completion.ambientEndModel p,
        let X := fun u : TangentSpace Completion.ambientEndModel p =>
          ((V side).gradient (path side p.2.val) (R.connection side p.2 ht)).val y
            (ASDGeometry.endSpatialVector S.completion side p hp u)
        ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation S.bundle q C
            (W q ![ASDGeometry.endVector S.completion side p hp v,
                   ASDGeometry.endVector S.completion side p hp w])) =
        ASDGeometry.signedEndVelocity side v • ((2 * Real.pi^2) • X w) -
        ASDGeometry.signedEndVelocity side w • ((2 * Real.pi^2) • X v) := by
  intro q y C hC «Π₀» V path a R W hW v w X
  let t := W q ![ASDGeometry.endVector S.completion side p hp v,
                 ASDGeometry.endVector S.completion side p hp w]
  let M : Matrix2 :=
    ASDGeometry.signedEndVelocity side v • ((2 * Real.pi^2) • X w) -
    ASDGeometry.signedEndVelocity side w • ((2 * Real.pi^2) • X v)
  apply matrix_from_end_coefficients S q C t M
  intro z
  have hz : ASDReference.endCoefficient S.bundle side q
        (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t z) =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        M i j * ASDReference.endCoefficient S.bundle side q z j) :=
    hW.2 side p ht hp v w z
  rw [hC, hC z] at hz
  exact hz

theorem one_actual_end_reading_and_the_signed_timed_lift_transfer_all_the_spatial_gradient_limits :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint S.completion side p hp
      let y := ASDGeometry.endBoundaryPoint S.completion side p hp
      ∀ (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (U : ℕ → SU2),
        ∃ (C : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (K : ℕ → SU2),
          (∀ z, ASDReference.endCoefficient E side q z = C z) ∧
          (∀ n w, op (K n : Matrix2) (C w) = C (B.symm (op (U n : Matrix2) (B w)))) ∧
          ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
            (path : Bool → ℝ → Perturbation) (a : ℕ → ActualCore S)
            (R : ∀ n, EndRestrictionOutput S (coreConnection S (a n)))
            (W : ℕ → ASDClosedGraph.TwoForm E),
            (∀ n, actualTimedLift S «Π₀» V path (coreConnection S (a n)) (R n) (W n)) →
            (∀ v : TangentSpace Completion.ambientEndModel p,
              CauchySeq (fun n => (K n : Matrix2) *
                (((V side).gradient (path side p.2.val) ((R n).connection side p.2 ht)).val y
                  (ASDGeometry.endSpatialVector S.completion side p hp v)) *
                star (K n : Matrix2))) →
            ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
              CauchySeq (fun n => (U n : Matrix2) * ASDAdjoint.modelMatrix
                (AdjointUnitaryConjugation.adjointConjugation E q B (plus (W n) q v)) * star (U n : Matrix2)) := by
  intro Knot disk ν omega S E op plus side p ht hp q y B U
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨C, hC⟩ := end_unitary_read E side p hp
  obtain ⟨K, hK, hproject⟩ :=
    a_single_special_unitary_reading_in_the_second_frame_suffices_for_all_actual_self_dual_pair_limits
      S q B C U
  refine ⟨C, K, hC, hK, ?_⟩
  intro «Π₀» V path a R W hlift hgradient
  let X (v : TangentSpace Completion.ambientEndModel p) (n : ℕ) : Matrix2 :=
    ((V side).gradient (path side p.2.val) ((R n).connection side p.2 ht)).val y
      (ASDGeometry.endSpatialVector S.completion side p hp v)
  let velocity (v : TangentSpace Completion.ambientEndModel p) :=
    ASDGeometry.signedEndVelocity side v
  have hspatial (v : TangentSpace Completion.ambientEndModel p) :
      CauchySeq (fun n => (K n : Matrix2) * X v n * star (K n : Matrix2)) :=
    hgradient v
  apply hproject W
  intro pair
  obtain ⟨v, w, hpair⟩ := actual_pair_preimages S side p hp pair
  let P (n : ℕ) := ASDAdjoint.modelMatrix
    (AdjointUnitaryConjugation.adjointConjugation E q C (W n q pair))
  have hP (n : ℕ) :
      P n = velocity v • ((2 * Real.pi^2) • X w n) -
        velocity w • ((2 * Real.pi^2) • X v n) := by
    unfold P
    rw [hpair]
    exact original_wedge_matrix S side p ht hp C hC «Π₀» V path
      (a n) (R n) (W n) (hlift n) v w
  change CauchySeq (fun n => (K n : Matrix2) * P n * star (K n : Matrix2))
  simp only [hP]
  exact cauchy_signed_wedge K (velocity v) (velocity w) (X v) (X w)
    (hspatial v) (hspatial w)

end KnotHolonomy.ProofExecution20261113.OriginalActualEndFrameGradientLimitsGiveTheSameProjectedTimedLiftInEachWindow
