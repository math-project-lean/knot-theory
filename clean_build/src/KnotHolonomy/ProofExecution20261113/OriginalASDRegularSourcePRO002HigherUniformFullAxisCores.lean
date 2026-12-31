import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherQuantitativeFullAxisCores
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherSupportGeometry
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDRegularSourcePRO002HigherQuantitativeFullAxisCores
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private jet_sum_mono from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherUniformFullAxisCores
universe u

/-- The actual finite coordinate jet operators supply all pointwise bounds;
the actual saturated full-axis support supplies every off-support jet zero.
Together with original full source support they give one uniform all-order
native core norm estimate, in every tensor rank and the literal coordinates. -/
theorem same_full_actual_source_support_supplies_uniform_native_full_axis_core_bounds
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (TY : Submodule ℝ (ASDLinearization.TargetSpace S.measure 1))
      (hTY : (TY : Set (ASDLinearization.TargetSpace S.measure 1)) =
        ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference S.nativeAdjoint 1)
      (IY : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure ≃L[ℝ] TY)
      (targetFrame : ASDGeometry.Complement S.completion →
        EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] OriginalLowTargetValue)
      (hRead : ∀ f : Lp (EuclideanSpace ℝ (Fin 12)) 2 S.measure,
        (fun q => WithLp.toLp 2
          ((WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).1 0 q,
            (WithLp.ofLp (IY f : ASDLinearization.TargetSpace S.measure 1)).2 0 q))
          =ᵐ[S.measure] fun q => targetFrame q (f q))
      (m : ℕ), S.measure (actualSourceCoreCommonZeroSet S m) = 0 →
      ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s
      let V := Model 4
      let U := ASDGeometry.uniformizingSource S.completion ν C.chart
      let phi := ASDGeometry.uniformizingMap S.completion ν C.chart
      let Z := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
      let pc := fun z : Z => ASDAdjoint.coverPoint ν C.chart z
      ∀ (p : ℕ),
      let Fc := ContinuousMultilinearMap ℝ (fun _ : Fin p => V) ASDAdjoint.AdjointModel
      let A := EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p)
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let deriv := fun (i : Fin 4) (f : V → A) (x : V) => fderiv ℝ f x (dir i)
      let iter := fun (word : List (Fin 4)) (f : V → A) => List.foldr deriv f word
      ∃ coord : Fc ≃L[ℝ] A,
        (∀ (v : Fc) (i : TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) p),
          (coord v).ofLp i =
            ((stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
              (v (fun j => dir (i.1 j)))).ofLp i.2) ∧
      ∀ (k : ℕ) (Q : Set V), IsCompact Q → Q ⊆ U →
        (∀ z : Z, (pc z).val ∈ phi '' Q ↔ z.val ∈ Q) →
        let flat := (volume : Measure V).restrict Q
        ∃ N : ENNReal, 0 < N ∧ N ≠ ⊤ ∧
        ∀ (theta : V → Fc), ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
          (∀ (j : ℤ) (z : V) (v : Fin p → V),
            theta (ASDAdjoint.deckCoordinates ν j z)
              (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
                C.isotropy j (theta z v)) →
          let T := actualOriginalCoverTensorDescend S hGeom s p theta
          let Jt := fun l : ℕ => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l
          ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint p k,
            a.val.val = T ∧
            (∀ (z : Z) (v : Fin p → V), C.fiberIsometry z
              (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) = theta z.val v) ∧
            (∀ (l : Fin (k+1)) (q : ASDGeometry.Complement S.completion),
              q.val ∉ phi '' Q → Jt l.val q = 0) ∧
            ∀ l : Fin (k+1), eLpNorm (Jt l.val) 2 S.measure ≤
              N * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
                eLpNorm (iter (List.ofFn a) (coord ∘ theta)) 2 flat := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m hNull s C V U phi Z pc p Fc A dir deriv iter
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  obtain ⟨B,gc,coords,hBC,hgc,hCoords,hOps⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  refine ⟨coords p,hCoords p,?_⟩
  intro k Q hQ hQU hSat flat
  obtain ⟨M,hM,hMtop,hCore⟩ :=
    same_full_actual_source_support_supplies_quantitative_full_axis_native_cores
      S hGeom TY hTY IY targetFrame hRead m hNull s p Q hQ hQU
  let pointwiseWitness (j : Fin (k+1)) :=
    (Classical.choose_spec (hOps p j.val)).2.2 Q hQ hQU
  let D (j : Fin (k+1)) : ℝ := Classical.choose (pointwiseWitness j)
  have hD (j : Fin (k+1)) : 0 < D j := (Classical.choose_spec (pointwiseWitness j)).1
  let Dall : ℝ := ∑ j : Fin (k+1), D j
  have hDall : 0 < Dall :=
    Finset.sum_pos (fun j _ => hD j) Finset.univ_nonempty
  have hDle (j : Fin (k+1)) : D j ≤ Dall :=
    Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ j)
  let N : ENNReal := M * ENNReal.ofReal Dall
  have hN : 0 < N := ENNReal.mul_pos hM.ne' (ENNReal.ofReal_pos.mpr hDall).ne'
  have hNtop : N ≠ ⊤ := ENNReal.mul_ne_top hMtop ENNReal.ofReal_ne_top
  refine ⟨N,hN,hNtop,?_⟩
  intro theta hTheta hSupport hDeck T Jt
  let Kf := phi '' tsupport theta
  obtain ⟨hKf,hZero,hTs,hOrb,hLiteral⟩ :=
    same_compact_full_axis_tensor_has_actual_smooth_descent_and_support S hGeom s p theta
      hTheta (hQ.of_isClosed_subset (isClosed_tsupport theta) hSupport)
      (hSupport.trans hQU) hDeck
  have hClosed : IsClosed (Subtype.val ⁻¹' Kf : Set (ASDGeometry.Complement S.completion)) :=
    hKf.isClosed.preimage continuous_subtype_val
  have hOff (j : Fin (k+1)) (z : Z) (hz : z.val ∉ Q) : Jt j.val (pc z) = 0 :=
    actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T (Subtype.val ⁻¹' Kf) hClosed hZero j.val (pc z)
      (fun hK => hz ((hSat z).mp (Set.image_mono hSupport hK)))
  have hInside (j : Fin (k+1)) (z : Z) (hz : z.val ∈ Q) :
      ‖Jt j.val (pc z)‖ ≤ Dall *
        ∑ l : Fin (k+1), ∑ a : Fin l.val → Fin 4,
          ‖iter (List.ofFn a) ((coords p) ∘ theta) z.val‖ := by
    have hActual := (Classical.choose_spec (pointwiseWitness j)).2.2
      T hTs theta hTheta.contDiffOn (fun w v => (hLiteral w v).symm) z hz
    have hSums :
        (∑ l : Fin (j.val+1), ∑ a : Fin l.val → Fin 4,
          ‖iter (List.ofFn a) ((coords p) ∘ theta) z.val‖) ≤
        ∑ l : Fin (k+1), ∑ a : Fin l.val → Fin 4,
          ‖iter (List.ofFn a) ((coords p) ∘ theta) z.val‖ :=
      jet_sum_mono (Nat.le_of_lt_succ j.isLt)
        (fun l a => ‖iter (List.ofFn a) ((coords p) ∘ theta) z.val‖)
        (fun _ _ => norm_nonneg _)
    exact hActual.trans (mul_le_mul (hDle j) hSums
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hDall.le)
  obtain ⟨core,hSame,hReadCore,hZeroCore,hBoundCore⟩ :=
    hCore k (coords p).toContinuousLinearMap theta hTheta hSupport hDeck
      hOff Dall hDall.le hInside
  exact ⟨core,hSame,hReadCore,hZeroCore,hBoundCore⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherUniformFullAxisCores
