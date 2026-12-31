import Pro002V004.OriginalActualBodyHigherAssembly

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

open OriginalASDMeasuredPRO002CompactSmoothNativeReturn
open OriginalASDRegularSourcePRO002RealizationDifferentialRows

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFirstJetOnTheRegularSetNeedsNoAxisExtension

universe u

/- The field in the old tensor slot is exactly the extension used by jetAt.
The derivative on the output bundle can therefore be compared on germs
without extending either field across the singular surface. -/
private theorem evaluated_derivative_germ :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T R : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R →
      ∀ q : ASDGeometry.Complement S.completion,
        (∀ᶠ y in 𝓝 q, T y = R y) →
        ∀ Y : Fin 1 → CovariantSobolev.VectorField
            (n := 4) (M := ASDGeometry.Complement S.completion),
          (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4)
              (ASDGeometry.Complement S.completion))) q) →
          S.nativeAdjoint.val (fun y => T y (fun i => Y i y)) q =
            S.nativeAdjoint.val (fun y => R y (fun i => Y i y)) q := by
  intro K disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro T R hT hR q h Y hY
  have ht := AdjointTensorEvaluation.tensorEvaluation_mdiffAt
    S.bundle S.adjoint T hT q Y hY
  have hr := AdjointTensorEvaluation.tensorEvaluation_mdiffAt
    S.bundle S.adjoint R hR q Y hY
  apply S.nativeAdjoint.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ht hr (Filter.univ_mem : Set.univ ∈ 𝓝 q)
  filter_upwards [h] with y hy
  rw [hy]

/- The other term in covariantStep only reads the tensor at q, even
though the metric correction itself differentiates the chosen fields. -/
private theorem physical_first_jet_germ :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (T R : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R →
      ∀ q : ASDGeometry.Complement S.completion,
        (∀ᶠ y in 𝓝 q, T y = R y) →
        ∀ v : Fin 2 → TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val T 1 q v =
          CovariantSobolev.jetAt ASDAdjoint.AdjointModel
            S.metricData.metric S.nativeAdjoint.val R 1 q v := by
  intro K disk ν omega S
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro T R hT hR q h v
  let X : Fin 2 → CovariantSobolev.VectorField
      (n := 4) (M := ASDGeometry.Complement S.completion) :=
    fun j => FiberBundle.extend (Model 4) (v j)
  let Y : Fin 1 → CovariantSobolev.VectorField
      (n := 4) (M := ASDGeometry.Complement S.completion) :=
    fun i => X i.succ
  have hY : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4)
        (ASDGeometry.Complement S.completion))) q := by
    intro i
    exact FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i.succ)
  have hD := evaluated_derivative_germ S T R hT hR q h Y hY
  let Z := fun i : Fin 1 =>
    Function.update Y i (CovariantSobolev.leviCivitaFormula S.metricData.metric (Y i) (X 0))
  have hq : T q = R q := h.self_of_nhds
  change S.nativeAdjoint.val (fun y => T y (fun i => Y i y)) q (X 0 q) -
      (∑ i : Fin 1, T q (fun j => Z i j q)) =
    S.nativeAdjoint.val (fun y => R y (fun i => Y i y)) q (X 0 q) -
      (∑ i : Fin 1, R q (fun j => Z i j q))
  rw [hD, hq]

/- Localize in the physical complement. Only the auxiliary compactly
supported tensor is sent to the global orbifold return theorem. -/
private theorem compact_representative_at :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ∀ q : ASDGeometry.Complement S.completion,
        ∃ R : ASDAdjoint.CovariantTensor S.bundle 1,
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R ∧
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 R ∧
          (∀ᶠ y in 𝓝 q, T y = R y) := by
  intro K disk ν omega S hν
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro T hT q
  let χ : SmoothBumpFunction (𝓡 4) q := Classical.choice inferInstance
  let R : ASDAdjoint.CovariantTensor S.bundle 1 := fun y => χ y • T y
  have hR : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R :=
    actual_original_native_smooth_tensor_scalar_mul S 1 χ T χ.contMDiff hT
  have hZero : ∀ y ∉ tsupport χ, R y = 0 := by
    intro y hy
    have hχ : χ y = 0 := by
      by_contra hn
      exact hy (subset_closure (show y ∈ support χ from hn))
    change χ y • T y = 0
    apply ContinuousMultilinearMap.ext
    intro v
    change χ y • T y v = 0
    rw [hχ]
    exact zero_smul ℝ (T y v)
  have hOrb := same_compact_smooth_native_tensor_is_smooth_in_the_original_orbifold_atlas
    S hν.ne' 1 R hR (tsupport χ) χ.hasCompactSupport hZero
  refine ⟨R, hR, hOrb, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  change χ y = (1 : ℝ) at hy
  change T y = χ y • T y
  apply ContinuousMultilinearMap.ext
  intro v
  change T y v = χ y • T y v
  rw [hy]
  exact (one_smul ℝ (T y v)).symm

/- A physical germ pulls back to an ambient germ because the regular
part of the chart is open. No choice of extension on the axis enters
the resulting equality of derivatives. -/
private theorem selected_lift_germ :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∀ (T R : ASDAdjoint.CovariantTensor S.bundle 1)
      (hR : ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle C 1 R)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart),
      (∀ᶠ y in 𝓝 (ASDAdjoint.coverPoint ν C.chart z), T y = R y) →
      actualOriginalNativeTensorRawCoverRead S.bundle C 1 T =ᶠ[𝓝 z.val]
        originalOrbifoldTensorLift S.bundle C 1 R hR := by
  intro K disk ν omega S s
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro C T R hR z h
  let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
  have hpc : Continuous (ASDAdjoint.coverPoint (G := S.completion) ν C.chart) :=
    (original_actual_off_axis_cover_point_is_smooth S.completion ν C.chart).continuous
  rw [← C.offAxis_open.isOpenEmbedding_subtypeVal.map_nhds_eq z]
  change ∀ᶠ y : Off in 𝓝 z,
    actualOriginalNativeTensorRawCoverRead S.bundle C 1 T y.val =
      originalOrbifoldTensorLift S.bundle C 1 R hR y.val
  filter_upwards [hpc.continuousAt.eventually h] with y hy
  rw [← actual_original_native_tensor_raw_cover_read_eq_selected_lift S.bundle C 1 R hR y]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [actual_original_native_tensor_raw_cover_read_apply S.bundle C 1 T y v,
    actual_original_native_tensor_raw_cover_read_apply S.bundle C 1 R y v, hy]

private theorem first_cover_operator_germ :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
      (theta eta : Model 4 → ContinuousMultilinearMap ℝ
        (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel)
      (x : Model 4),
      theta =ᶠ[𝓝 x] eta →
      actualOriginalCoverFirstJetTensor S hGeom s 1 B theta x =
        actualOriginalCoverFirstJetTensor S hGeom s 1 B eta x := by
  intro K disk ν omega S hGeom s B theta eta x h
  have hD : fderiv ℝ theta x = fderiv ℝ eta x := h.fderiv_eq
  have hV : theta x = eta x := h.eq_of_nhds
  unfold actualOriginalCoverFirstJetTensor
  rw [hD, hV]

/- Read the full native tensor at the actual arguments of the cover
tangent. This uses the value theorem for smoothJetTensor, retaining
the given connection and metric in the resulting jetAt. -/
private theorem raw_first_tensor_value :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∀ (R : ASDAdjoint.CovariantTensor S.bundle 1)
      (hR : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R),
      let W : ASDAdjoint.CovariantTensor S.bundle 2 :=
        AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint
          S.metricData.metric S.reference.val.val S.nativeAdjoint R hR 1
      ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart)
        (v : Fin 2 → Model 4),
        let q := ASDAdjoint.coverPoint ν C.chart z
        let d := ASDAdjoint.coverTangent ν C.chart z
        C.fiberIsometry z (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
          S.metricData.metric S.nativeAdjoint.val R 1 q (fun i => d (v i))) =
          actualOriginalNativeTensorRawCoverRead S.bundle C 2 W z.val v := by
  intro K disk ν omega S s
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro C R hR W z v q d
  rw [actual_original_native_tensor_raw_cover_read_apply S.bundle C 2 W z v]
  have hJet := congrFun
    (AdjointHigherCovariantJets.smoothJetTensor_full_value S.bundle S.adjoint
      S.metricData.metric S.reference.val.val S.nativeAdjoint R hR 1 q)
    (fun j : Fin 2 => d (v j))
  exact (congrArg (C.fiberIsometry z) hJet).symm

/-- A single reference connection reads the physical first jet of every
smooth native one-form at every regular point of this chart. -/
theorem the_physical_first_jet_on_the_regular_set_needs_no_axis_extension :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let theta := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
        ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          let q := ASDAdjoint.coverPoint ν C.chart z
          let d := ASDAdjoint.coverTangent ν C.chart z
          DifferentiableAt ℝ theta z.val ∧
          ∀ v : Fin 2 → Model 4,
            C.fiberIsometry z (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
              S.metricData.metric S.nativeAdjoint.val T 1 q (fun i => d (v i))) =
              actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v := by
  intro K disk ν omega S hGeom s hP hν
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro C
  obtain ⟨B, hB, hFirst⟩ :=
    actual_original_native_first_jet_full_raw_cover_identity S hGeom s hP
  refine ⟨B, hB, ?_⟩
  intro T hT theta z q d
  have hSmooth : ContDiffOn ℝ ∞ theta
      (ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart) :=
    same_smooth_native_tensor_has_its_smooth_original_raw_cover_read S hν.ne' s 1 T hT
  constructor
  · exact (hSmooth.contDiffAt (C.offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  obtain ⟨R, hR, hOrb, hTR⟩ := compact_representative_at S hν T hT q
  let eta := originalOrbifoldTensorLift S.bundle C 1 R (hOrb s)
  have hNear : theta =ᶠ[𝓝 z.val] eta := selected_lift_germ S s T R (hOrb s) z hTR
  have hOp := first_cover_operator_germ S hGeom s B theta eta z.val hNear
  intro v
  have hNative := physical_first_jet_germ S T R hT hR q hTR
    (fun i : Fin 2 => d (v i))
  have hCover := congrArg (fun W => W v) (hFirst 1 R hR (hOrb s) z)
  exact (congrArg (C.fiberIsometry z) hNative).trans
    ((raw_first_tensor_value S s R hR z v).trans
      (hCover.trans (congrArg (fun W => W v) hOp.symm)))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    ∃ B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint
        S.reference.val.val S.nativeAdjoint B ∧
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        let theta := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
        ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
          let q := ASDAdjoint.coverPoint ν C.chart z
          let d := ASDAdjoint.coverTangent ν C.chart z
          DifferentiableAt ℝ theta z.val ∧
          ∀ v : Fin 2 → Model 4,
            C.fiberIsometry z (CovariantSobolev.jetAt ASDAdjoint.AdjointModel
              S.metricData.metric S.nativeAdjoint.val T 1 q (fun i => d (v i))) =
              actualOriginalCoverFirstJetTensor S hGeom s 1 B theta z.val v := the_physical_first_jet_on_the_regular_set_needs_no_axis_extension.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalFirstJetOnTheRegularSetNeedsNoAxisExtension
