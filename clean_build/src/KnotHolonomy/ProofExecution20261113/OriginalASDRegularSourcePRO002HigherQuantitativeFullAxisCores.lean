import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisTensorDescent
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002HigherFullAxisTensorDescent
open OriginalASDRegularSourcePRO002HigherSupportGeometry
open OriginalASDRegularSourcePRO002RealizationIntrinsicPairings
open OriginalASDRegularSourcePRO002HigherSupportedAdjointReadouts
open scoped Topology ContDiff Manifold ENNReal BigOperators
open private original_volume_transfer_on_chart orderedJet_sum_lp squared_cover_integral_controls_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 100000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherQuantitativeFullAxisCores
universe u

/-- Compact smooth full-cover tensors of every rank descend to the same
actual smooth tensor and all original atlas charts, including the axis. -/
theorem same_compact_full_axis_tensor_has_actual_smooth_descent_and_support
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk) (p : ℕ)
      (theta : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4)
        ASDAdjoint.AdjointModel), ContDiff ℝ ∞ theta → HasCompactSupport theta →
      tsupport theta ⊆
        ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
      (∀ (j : ℤ) (z : Model 4) (v : Fin p → Model 4),
        theta (ASDAdjoint.deckCoordinates ν j z)
          (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
            (S.atlas.charts s).isotropy j (theta z v)) →
      let Kf := ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart ''
        tsupport theta
      let T := actualOriginalCoverTensorDescend S hGeom s p theta
      IsCompact Kf ∧
        (∀ q : ASDGeometry.Complement S.completion, q.val ∉ Kf → T q = 0) ∧
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T ∧
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas p T ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart)
          (v : Fin p → Model 4),
          (S.atlas.charts s).fiberIsometry z
            (T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (fun j => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v j))) =
                theta z.val v := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s p theta hTheta hCompact hSupport hDeck Kf T
  have hKf : IsCompact Kf := hCompact.image_of_continuousOn (fun z hz =>
    (actual_original_uniformizing_map_continuousAt S.completion ν
      (S.atlas.charts s).chart z (hSupport hz)).continuousWithinAt)
  have hData := same_actual_full_axis_tensor_descent_is_natively_and_orbifold_smooth
    S hGeom hGeom.metric.1 s p theta hTheta hDeck hSupport hKf.isClosed
  exact ⟨hKf,hData.2.2.1,hData.1,hData.2.1,hData.2.2.2⟩

/-- The same full-support consequence of a genuine low right parametrix
replaces the unprovided global frame-measurability premises in the actual
compact full-axis native core construction, now at every tensor rank.
The quantitative estimate uses the original physical cover measure. -/
theorem same_full_actual_source_support_supplies_quantitative_full_axis_native_cores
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
      ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      let flat := (volume : Measure V).restrict Q
      ∃ M : ENNReal, 0 < M ∧ M ≠ ⊤ ∧
      ∀ (k : ℕ) (coord : Fc →L[ℝ] A) (theta : V → Fc),
        ContDiff ℝ ∞ theta → tsupport theta ⊆ Q →
        (∀ (j : ℤ) (z : V) (v : Fin p → V),
          theta (ASDAdjoint.deckCoordinates ν j z)
            (fun o => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v o)) =
              C.isotropy j (theta z v)) →
        let T := actualOriginalCoverTensorDescend S hGeom s p theta
        let Jt := fun l : ℕ => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1) T l
        let H := fun z => ∑ l : Fin (k+1), ∑ a : Fin l.val → Fin 4,
          ‖iter (List.ofFn a) (coord ∘ theta) z‖
        (∀ (l : Fin (k+1)) (z : Z), z.val ∉ Q → Jt l.val (pc z) = 0) →
        ∀ D : ℝ, 0 ≤ D →
        (∀ (l : Fin (k+1)) (z : Z), z.val ∈ Q → ‖Jt l.val (pc z)‖ ≤ D * H z.val) →
        ∃ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint p k,
          a.val.val = T ∧
          (∀ (z : Z) (v : Fin p → V), C.fiberIsometry z
            (a.val.val (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) = theta z.val v) ∧
          (∀ (l : Fin (k+1)) (q : ASDGeometry.Complement S.completion),
            q.val ∉ phi '' Q → Jt l.val q = 0) ∧
          ∀ l : Fin (k+1), eLpNorm (Jt l.val) 2 S.measure ≤
            M * ENNReal.ofReal D * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
              eLpNorm (iter (List.ofFn a) (coord ∘ theta)) 2 flat := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro TY hTY IY targetFrame hRead m hNull s C V U phi Z pc p Fc A dir deriv iter Q hQ hQU flat
  letI : NormedAddCommGroup Fc := ContinuousMultilinearMap.normedAddCommGroup
  letI : NormedSpace ℝ Fc := ContinuousMultilinearMap.normedSpace
  obtain ⟨mass,hMass,hMassComp⟩ := original_volume_transfer_on_chart S hGeom s Q hQ hQU
  let M : ENNReal := ENNReal.ofReal mass ^ (1 / 2 : ℝ)
  have hM : 0 < M := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hMass) ENNReal.ofReal_ne_top
  have hMtop : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ENNReal.ofReal_ne_top
  refine ⟨M,hM,hMtop,?_⟩
  intro k coord theta hTheta hSupport hDeck T Jt H hOff D hD hInside
  let Spt := phi '' tsupport theta
  have hCompact : HasCompactSupport theta := hQ.of_isClosed_subset (isClosed_tsupport theta) hSupport
  obtain ⟨hSpt,hZero,hTs,hTorb,hLiteral⟩ :=
    same_compact_full_axis_tensor_has_actual_smooth_descent_and_support S hGeom s p theta
      hTheta hCompact (hSupport.trans hQU) hDeck
  have hClosed : IsClosed (Subtype.val ⁻¹' Spt : Set (ASDGeometry.Complement S.completion)) :=
    hSpt.isClosed.preimage continuous_subtype_val
  have hJetsZero (j : ℕ) (q : ASDGeometry.Complement S.completion) (hq : q.val ∉ Spt) :
      Jt j q = 0 :=
    actual_native_weighted_jet_zero_off_closed_support ASDAdjoint.AdjointModel
      S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis (fun _ => 1)
      T (Subtype.val ⁻¹' Spt) hClosed hZero j q hq
  have hQimage : Spt ⊆ phi '' Q := Set.image_mono hSupport
  have hQtarget : Spt ⊆ C.chart.chart.target := by
    rintro q ⟨z,hz,rfl⟩
    exact C.chart.chart.map_source (hQU (hSupport hz))
  have hMeasured := same_full_actual_source_support_measures_all_original_smooth_jets
    S hGeom TY hTY IY targetFrame hRead m hNull p T hTs
  have hOrd : ContDiff ℝ ∞ (coord ∘ theta) := coord.contDiff.comp hTheta
  obtain ⟨hMem,hNorm⟩ := orderedJet_sum_lp k hQ hOrd
  have hNonneg (z : V) : 0 ≤ H z :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hJ (j : Fin (k+1)) : MemLp (Jt j.val) 2 S.measure ∧
      eLpNorm (Jt j.val) 2 S.measure ≤ M * ENNReal.ofReal D * eLpNorm H 2 flat := by
    have hjmeas := hMeasured j.val
    let F : ASDGeometry.Complement S.completion → ENNReal :=
      fun q => ENNReal.ofReal (‖Jt j.val q‖ ^ 2)
    have hF : AEMeasurable F S.measure :=
      (hjmeas.norm.aemeasurable.pow_const 2).ennreal_ofReal
    let f : V → ENNReal := fun z => if hz : z ∈ Z then F (pc ⟨z,hz⟩) else 0
    have hTrace (z : Z) : f z.val = F (pc z) := by
      simp only [f,dite_eq_left z.property]
    have hOut : ∀ z ∈ U, z ∉ Q → f z = 0 := by
      intro z _ hzQ
      by_cases hz : z ∈ Z
      · rw [hTrace ⟨z,hz⟩]
        simp only [F,hOff j ⟨z,hz⟩ hzQ,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
          ENNReal.ofReal_zero]
      · simp only [f,dite_eq_right hz]
    have hFOut : ∀ q : ASDGeometry.Complement S.completion,
        q.val ∉ C.chart.chart.target → F q = 0 := by
      intro q hq
      simp only [F,hJetsZero j.val q (fun h => hq (hQtarget h)),norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero]
    have hComp := hMassComp F hF f hTrace hOut hFOut
    have hB : ∀ z ∈ Q, f z ≤ ENNReal.ofReal (D * H z) ^ 2 := by
      intro z hzQ
      by_cases hz : z ∈ Z
      · rw [hTrace ⟨z,hz⟩]
        change ENNReal.ofReal (‖Jt j.val (pc ⟨z,hz⟩)‖ ^ 2) ≤ _
        rw [ENNReal.ofReal_pow (norm_nonneg _) 2]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hInside j ⟨z,hz⟩ hzQ)) 2
      · simp only [f,dite_eq_right hz]
        exact zero_le
    have hLp := squared_cover_integral_controls_norm S.measure (Jt j.val) hjmeas Q
      hQ.measurableSet f H hMem mass D hD (fun z _ => hNonneg z) hComp hB
    have hFin : M * ENNReal.ofReal D * eLpNorm H 2 flat ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hMtop ENNReal.ofReal_ne_top) hMem.ne
    exact ⟨lt_of_le_of_lt hLp (lt_top_iff_ne_top.mpr hFin),hLp⟩
  let core : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k :=
    ⟨⟨T,hTs,fun j => (hJ j).1⟩,hTorb⟩
  refine ⟨core,rfl,hLiteral,?_,?_⟩
  · intro l q hq
    exact hJetsZero l.val q (fun h => hq (hQimage h))
  · intro l
    exact (hJ l).2.trans (mul_le_mul' le_rfl hNorm)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherQuantitativeFullAxisCores
