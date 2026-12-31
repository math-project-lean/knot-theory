import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeOrientation
import KnotHolonomy.ProofExecution20261113.CompletionAmbientOrientation
import KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
import KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation

noncomputable section
open Bundle Manifold Set Filter Topology Module
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
universe u

open private open_immersion_has_invertible_differential complementInclusionInvertible from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private continuousTopForm_apply_basis_det orientation_eval_total_continuousAt positive_on_preconnected_of_nonzero globalExterior_extended_value from KnotHolonomy.ProofExecution20261113.CompletionNativeNormalOrientation
open private negativeSeamOpen outer_negative_core_val_smooth inner_negative_core_val_smooth negativeCollarMap negativeCollarMap_smooth seamSampleTime seamSampleTime_negative from KnotHolonomy.ProofExecution20261113.CompletionAmbientOrientation
open private positiveSeamInclusion positiveTime positiveSeamInclusion_smooth outer_positive_in_seam inner_positive_in_seam from KnotHolonomy.ProofExecution20261113.CompletionAmbientSmoothAtlas
private theorem physical_signed_metric_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let Kb := ASDGeometry.endKnot (K := K) side
      let b := ASDGeometry.endBoundaryPoint G side p hp
      let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let spatial := fun i : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
          (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame
            Kb (ν : ℝ) 1 b i)
      let endFrame : Fin 4 → TangentSpace Completion.ambientEndModel p :=
        Fin.cons (0, ASDGeometry.endTimeSign side) (fun i => (spatial i, 0))
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q,
        (∀ i : Fin 4, e (axis i) = ASDGeometry.endVector G side p hp (endFrame i)) ∧
        (∀ i j : Fin 4, S.metricData.metric.tensor q (e (axis i)) (e (axis j)) =
          if i = j then 1 else 0) := by
  intro K disk ν omega S hGeom G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro side p ht hp q Kb b axis spatial endFrame
  obtain ⟨D, hD⟩ :=
    (OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents.the_original_perturbed_open_ends_have_their_actual_inverse_tangents S).1
  let V : Fin 4 → TangentSpace (𝓡 4) q := fun i => D side p hp (endFrame i)
  have hCols (i : Fin 4) : V i = ASDGeometry.endVector G side p hp (endFrame i) :=
    hD side p hp (endFrame i)
  let incl := (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3)
  have hImmersion : IsImmersionAtOfComplement PUnit.{1} (𝓡 3) (𝓡 3) ∞ incl b :=
    IsImmersionAtOfComplement.of_opens (KnotHolonomy.Family.KnotComplement.complementOpen Kb) b
  have hInclusion :
      (mfderiv (𝓡 3) (𝓡 3) incl b).IsInvertible :=
    open_immersion_has_invertible_differential incl
      (KnotHolonomy.Family.KnotComplement.complementOpen Kb).isOpen.isOpenEmbedding_subtypeVal b
      hImmersion.isImmersionAt
  have hSpatialZero : ASDGeometry.endSpatialVector G side p hp (endFrame 0) = 0 := by
    change (mfderiv (𝓡 3) (𝓡 3) incl b).inverse (endFrame 0).1 = 0
    simp [endFrame]
  have hSpatialSucc (i : Fin 3) :
      ASDGeometry.endSpatialVector G side p hp (endFrame i.succ) =
        patchedConeFrame Kb (ν : ℝ) 1 b i := by
    change (mfderiv (𝓡 3) (𝓡 3) incl b).inverse (endFrame i.succ).1 = _
    change (mfderiv (𝓡 3) (𝓡 3) incl b).inverse (spatial i) = _
    exact hInclusion.inverse_apply_self _
  have hTimeZero : (endFrame 0).2 = ASDGeometry.endTimeSign side := by simp [endFrame]
  have hTimeSucc (i : Fin 3) : (endFrame i.succ).2 = 0 := by simp [endFrame]
  have hSignedSquare : ASDGeometry.endTimeSign side * ASDGeometry.endTimeSign side = 1 := by
    cases side <;> norm_num [ASDGeometry.endTimeSign]
  have hLeftZero (v : TangentSpace (𝓡 3) b) : patchedConeInner Kb (ν : ℝ) b 0 v = 0 := by
    simpa using patchedConeInner_smul_left Kb (ν : ℝ) 0 b 0 v
  have hRightZero (v : TangentSpace (𝓡 3) b) : patchedConeInner Kb (ν : ℝ) b v 0 = 0 := by
    simpa using patchedConeInner_smul_right Kb (ν : ℝ) 0 b v 0
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hGeom.metric.1)
  have hOrth (i j : Fin 4) :
      S.metricData.metric.tensor q (V i) (V j) = if i = j then 1 else 0 := by
    rw [hCols, hCols]
    rw [hGeom.metric.2.2 side p ht hp (endFrame i) (endFrame j)]
    change (endFrame i).2 * (endFrame j).2 +
      patchedConeInner Kb (ν : ℝ) b
        (ASDGeometry.endSpatialVector G side p hp (endFrame i))
        (ASDGeometry.endSpatialVector G side p hp (endFrame j)) = _
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [hSpatialZero, hTimeZero, hSignedSquare, hLeftZero]
      · simp [hSpatialZero, hTimeSucc, hLeftZero, Ne.symm (Fin.succ_ne_zero j)]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [hSpatialZero, hTimeSucc, hRightZero]
      · simp [hSpatialSucc, hTimeSucc, patchedConeFrame_inner Kb hν 1 b]
  let basis : Module.Basis (Fin 4) ℝ (Model 4) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hBasis (i : Fin 4) : basis i = axis i := by simp [basis, axis, EuclideanSpace.basisFun_apply]
  let L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q := basis.constr ℝ V
  have hKer (x : Model 4) (hx : L x = 0) : x = 0 := by
    apply basis.equivFun.injective
    ext j
    have hh := congrArg (fun v => S.metricData.metric.tensor q (V j) v) hx
    change S.metricData.metric.tensor q (V j) (L x) = _
      at hh
    rw [show L x = ∑ i, basis.equivFun x i • V i from Module.Basis.constr_apply_fintype ℝ basis V x] at hh
    simpa [map_sum, map_smul, hOrth, eq_comm] using hh
  have hInjective : Function.Injective L := by
    intro x y hxy
    exact sub_eq_zero.mp (hKer (x - y) (by rw [map_sub, hxy, sub_self]))
  have hSurjective : Function.Surjective L := LinearMap.injective_iff_surjective.mp hInjective
  let e := (LinearEquiv.ofBijective L ⟨hInjective, hSurjective⟩).toContinuousLinearEquiv
  have he (i : Fin 4) : e (axis i) = V i := by
    rw [← hBasis]
    exact basis.constr_basis ℝ V i
  exact ⟨e, fun i => (he i).trans (hCols i), fun i j => by rw [he, he, hOrth]⟩

private theorem opens_val_mfderiv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (U : TopologicalSpace.Opens M) (x : U) :
    mfderiv I I (Subtype.val : U → M) x = ContinuousLinearMap.id ℝ E := by
  apply HasMFDerivAt.mfderiv
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have he : writtenInExtChartAt I I x (Subtype.val : U → M)
      =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with v hv
    change extChartAt I x.val ((extChartAt I x).symm v).val = v
    exact (extChartAt I x).right_inv hv
  exact ((hasFDerivAt_id (extChartAt I x x)).congr_of_eventuallyEq he).hasFDerivWithinAt

private theorem opens_real_chart_to_real (U : TopologicalSpace.Opens ℝ) (x y : U) :
    extChartAt 𝓘(ℝ, ℝ) x y = y.val := rfl

private theorem opens_real_chart_transition_eventually (U : TopologicalSpace.Opens ℝ) (x y : U) :
    ((extChartAt 𝓘(ℝ, ℝ) x) ∘ (extChartAt 𝓘(ℝ, ℝ) y).symm)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, ℝ) y y)] id := by
  filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℝ, ℝ)) y).mem_nhds
    (mem_extChartAt_target y)] with v hv
  change extChartAt 𝓘(ℝ, ℝ) x ((extChartAt 𝓘(ℝ, ℝ) y).symm v) = v
  rw [opens_real_chart_to_real, ← opens_real_chart_to_real U y]
  exact (extChartAt 𝓘(ℝ, ℝ) y).right_inv hv

private theorem continuous_time_column (U : TopologicalSpace.Opens ℝ) (v : ℝ) :
    Continuous (fun t : U => (⟨t, v⟩ : TangentBundle 𝓘(ℝ, ℝ) U)) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, ?_⟩
  have hvalue (t : U) : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀
      (⟨t, v⟩ : TangentBundle 𝓘(ℝ, ℝ) U)).2 = v := by
    rw [TangentBundle.trivializationAt_apply]
    change fderivWithin ℝ ((extChartAt 𝓘(ℝ, ℝ) t₀) ∘ (extChartAt 𝓘(ℝ, ℝ) t).symm)
      (Set.range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) t t) v = v
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rw [(opens_real_chart_transition_eventually U t₀ t).fderiv_eq]
    simp
  change ContinuousAt (fun t : U => (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) t₀
    (⟨t, v⟩ : TangentBundle 𝓘(ℝ, ℝ) U)).2) t₀
  simp only [hvalue]
  exact continuousAt_const

private theorem positive_seam_inclusion_mfderiv {K : Representative} {d : ImmersedDisk K}
    (p : UnitS3 × Completion.PositiveTime) :
    mfderiv Completion.ambientEndModel Completion.ambientEndModel (positiveSeamInclusion d) p =
      ContinuousLinearMap.id ℝ (Model 3 × ℝ) := by
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveTime d) p.2 := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    apply (ContMDiffAt.subtypeVal_comp_iff (Completion.seamTimeOpen d) (positiveTime d) p.2).mp
    exact (contMDiff_subtype_val (U := Completion.positiveTimeOpen)).contMDiffAt
  have hval : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (Subtype.val : Completion.SeamTime d → ℝ) (positiveTime d p.2) :=
    (contMDiff_subtype_val (U := Completion.seamTimeOpen d) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp p.2 hval ht
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.PositiveTime → ℝ) p.2 =
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.SeamTime d → ℝ) (positiveTime d p.2)).comp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveTime d) p.2) at hc
  rw [opens_val_mfderiv, opens_val_mfderiv] at hc
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (positiveTime d) p.2 = ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro v
    have hh := DFunLike.congr_fun hc v
    exact hh.symm
  change mfderiv Completion.ambientEndModel Completion.ambientEndModel (Prod.map id (positiveTime d)) p = _
  rw [mfderiv_prodMap (mdifferentiableAt_id (I := 𝓡 3)) ht, mfderiv_id, hd]
  rfl

private abbrev seamMap {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    UnitS3 × Completion.SeamTime d → Completion.Ambient d :=
  if side then Completion.outerSeam d else Completion.innerSeam d

private theorem seam_map_at_positive {K : Representative} {d : ImmersedDisk K}
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    seamMap d side (positiveSeamInclusion d p) = ASDGeometry.openEndMap (d := d) side p := by
  cases side
  · exact inner_positive_in_seam d p
  · exact outer_positive_in_seam d p

/-- Along a fixed angular point the actual seam differential never loses rank. -/
private theorem signed_seam_orientation_propagates {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (s : UnitS3) (w : Fin 4 → Model 3 × ℝ)
      (_hi : LinearIndependent ℝ w) (a b : Completion.SeamTime d),
      0 < G.ambientOrientation.topForm (seamMap d side (s, a))
        (fun i => mfderiv Completion.ambientEndModel (𝓡 4) (seamMap d side) (s, a) (w i)) →
      0 < G.ambientOrientation.topForm (seamMap d side (s, b))
        (fun i => mfderiv Completion.ambientEndModel (𝓡 4) (seamMap d side) (s, b) (w i)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro side s w hi a b ha
  let f := seamMap d side
  have hImm : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ f := by
    cases side
    · exact G.innerSeam_immersion
    · exact G.outerSeam_immersion
  have hf := hImm.contMDiff
  let path : Completion.SeamTime d → UnitS3 × Completion.SeamTime d := fun t => (s, t)
  have hpath : Continuous path := continuous_const.prodMk continuous_id
  let v := fun (t : Completion.SeamTime d) i =>
    mfderiv Completion.ambientEndModel (𝓡 4) f (path t) (w i)
  let eval := fun t => G.ambientOrientation.topForm (f (path t)) (v t)
  have hcont : Continuous eval := by
    apply continuous_iff_continuousAt.mpr
    intro t₀
    apply orientation_eval_total_continuousAt G.ambientOrientation (f ∘ path) t₀ v
      (hf.continuous.comp hpath).continuousAt
    intro i
    let e := (equivTangentBundleProd (𝓡 3) UnitS3 𝓘(ℝ, ℝ) (Completion.SeamTime d)).symm
    have he : Continuous e := (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous
    have hsource : Continuous (fun t => e ((⟨s, (w i).1⟩ : TangentBundle (𝓡 3) UnitS3),
        (⟨t, (w i).2⟩ : TangentBundle 𝓘(ℝ, ℝ) (Completion.SeamTime d)))) :=
      he.comp (continuous_const.prodMk (continuous_time_column (Completion.seamTimeOpen d) (w i).2))
    exact ((hf.contMDiff_tangentMap (m := ∞) (by simp)).continuous.comp hsource).continuousAt
  have hn (t : Completion.SeamTime d) : eval t ≠ 0 := by
    let T := mfderiv Completion.ambientEndModel (𝓡 4) f (path t)
    have hT : Function.Injective T := (hImm.isImmersionAt (path t)).mfderiv_injective (by simp)
    have hv : LinearIndependent ℝ (v t) := hi.map' T.toLinearMap (LinearMap.ker_eq_bot.mpr hT)
    have hs := hv.span_eq_top_of_card_eq_finrank' (by
      change (Fintype.card (Fin 4)) = Module.finrank ℝ (Model 4)
      simp)
    let B := Module.Basis.mk hv (ge_of_eq hs)
    have hb (i : Fin 4) : B i = v t i := Module.Basis.mk_apply _ _ _
    intro hz
    apply G.ambientOrientation.nonvanishing (f (path t))
    ext z
    rw [continuousTopForm_apply_basis_det B, show (⇑B : Fin 4 → _) = v t from funext hb]
    change eval t * B.det z = _
    simp [hz]
  let _ : PreconnectedSpace (Completion.SeamTime d) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioi : IsPreconnected (Ioi (-globalCollarWidth d)))
  exact positive_on_preconnected_of_nonzero univ eval isPreconnected_univ hcont.continuousOn
    (fun t _ => hn t) (mem_univ a) ha (mem_univ b)

open KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceAtlas

local instance : Fact (Module.finrank ℝ (Model 4) = 3 + 1) := ⟨by simp⟩

private def negativeExterior {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) : globalExteriorOpen d :=
  if side then globalOuterCollarExterior d (negativeCollarMap d z)
  else globalInnerCollarExterior d (negativeCollarMap d z)

private def negativeCore {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) : GlobalBlowup d :=
  globalExteriorInclusion d (negativeExterior d side z)

private theorem negativeExterior_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞ (negativeExterior d side) := by
  cases side
  · exact (globalInnerCollarExterior_smooth d).comp (negativeCollarMap_smooth d)
  · exact (globalOuterCollarExterior_smooth d).comp (negativeCollarMap_smooth d)

private theorem negativeCore_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff Completion.ambientEndModel (𝓡∂ 4) ∞ (negativeCore d side) := by
  cases side
  · exact inner_negative_core_val_smooth d
  · exact outer_negative_core_val_smooth d

private def negativeSphere {K : Representative} {d : ImmersedDisk K} (z : negativeSeamOpen d) :
    Model 4 := z.val.1

private def negativeRadius {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) : ℝ :=
  if side then 1 + z.val.2.val else (punctureGeometry d).radius - z.val.2.val

private def negativeRadial {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) : Model 4 :=
  negativeRadius d side z • negativeSphere z

private def negativePhysical {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) : Model 4 :=
  if side then negativeRadial d side z else (punctureGeometry d).chart (negativeRadial d side z)

private theorem negativeExterior_value {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) :
    ((negativeExterior d side z).val : Model 4) = negativePhysical d side z := by
  cases side <;> simp [negativeExterior, negativePhysical, negativeRadial, negativeRadius,
    negativeSphere, negativeCollarMap, globalOuterCollarExterior, globalInnerCollarExterior,
    globalSphereCollarInclusion, globalCollarTimeInclusion, collarTimeInclusion,
    outerShellCollar_val, innerShellCollar_val, Completion.compactSeamTime, sub_eq_add_neg]

private theorem negativeSphere_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (negativeSphere (d := d)) :=
  (contMDiff_coe_sphere (E := Model 4) (m := ∞) (n := 3)).comp ((contMDiff_subtype_val (U := negativeSeamOpen d)).fst)

private theorem negative_time_value_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞
      (fun z : negativeSeamOpen d => z.val.2.val) :=
  (contMDiff_subtype_val (U := Completion.seamTimeOpen d)).comp
    (contMDiff_subtype_val (U := negativeSeamOpen d)).snd

private theorem negativeRadius_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff Completion.ambientEndModel 𝓘(ℝ, ℝ) ∞ (negativeRadius d side) := by
  cases side
  · exact contMDiff_const.sub (negative_time_value_smooth d)
  · exact contMDiff_const.add (negative_time_value_smooth d)

private theorem negativeSphere_derivative {K : Representative} (d : ImmersedDisk K)
    (z : negativeSeamOpen d) (v : Model 3 × ℝ) :
    mvfderiv Completion.ambientEndModel (negativeSphere (d := d)) z v =
      sphereAmbientTangent z.val.1 v.1 := by
  let sub := (Subtype.val : negativeSeamOpen d → UnitS3 × Completion.SeamTime d)
  have hsub := (contMDiff_subtype_val (I := Completion.ambientEndModel) (U := negativeSeamOpen d)
    (n := ∞)).contMDiffAt (x := z) |>.mdifferentiableAt (by simp)
  have hfst : MDifferentiableAt Completion.ambientEndModel (𝓡 3)
      (Prod.fst : UnitS3 × Completion.SeamTime d → UnitS3) z.val := mdifferentiableAt_fst
  have hm := mfderiv_comp z hfst hsub
  have hsubId : mfderiv Completion.ambientEndModel Completion.ambientEndModel sub z =
      ContinuousLinearMap.id ℝ (Model 3 × ℝ) :=
    opens_val_mfderiv Completion.ambientEndModel (negativeSeamOpen d) z
  rw [hsubId, mfderiv_fst] at hm
  have hs : MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val : UnitS3 → Model 4) z.val.1 :=
    (contMDiff_coe_sphere (E := Model 4) (m := ∞) (n := 3)).contMDiffAt.mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hs (hfst.comp z hsub) v
  change mvfderiv Completion.ambientEndModel (negativeSphere (d := d)) z v =
    sphereAmbientTangent z.val.1 (mfderiv Completion.ambientEndModel (𝓡 3) (Prod.fst ∘ sub) z v) at h
  rw [hm] at h
  exact h

private theorem negative_time_value_derivative {K : Representative} (d : ImmersedDisk K)
    (z : negativeSeamOpen d) (v : Model 3 × ℝ) :
    mvfderiv Completion.ambientEndModel (fun z : negativeSeamOpen d => z.val.2.val) z v = v.2 := by
  let sub := (Subtype.val : negativeSeamOpen d → UnitS3 × Completion.SeamTime d)
  have hsub := (contMDiff_subtype_val (I := Completion.ambientEndModel) (U := negativeSeamOpen d)
    (n := ∞)).contMDiffAt (x := z) |>.mdifferentiableAt (by simp)
  have hsnd : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ, ℝ)
      (Prod.snd : UnitS3 × Completion.SeamTime d → Completion.SeamTime d) z.val :=
    mdifferentiableAt_snd
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := Completion.seamTimeOpen d)
    (n := ∞)).contMDiffAt (x := z.val.2) |>.mdifferentiableAt (by simp)
  have hm := mfderiv_comp z hsnd hsub
  have hsubId : mfderiv Completion.ambientEndModel Completion.ambientEndModel sub z =
      ContinuousLinearMap.id ℝ (Model 3 × ℝ) :=
    opens_val_mfderiv Completion.ambientEndModel (negativeSeamOpen d) z
  rw [hsubId, mfderiv_snd] at hm
  rw [show (fun z : negativeSeamOpen d => z.val.2.val) =
    (Subtype.val : Completion.SeamTime d → ℝ) ∘ (Prod.snd ∘ sub) from rfl]
  rw [mvfderiv_comp_apply z hval (hsnd.comp z hsub), hm]
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : Completion.SeamTime d → ℝ) z.val.2) v.2 = _
  rw [opens_val_mfderiv]
  rfl

private theorem negativeRadius_derivative {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) (v : Model 3 × ℝ) :
    mvfderiv Completion.ambientEndModel (negativeRadius d side) z v =
      ASDGeometry.endTimeSign side * v.2 := by
  have h := (negative_time_value_smooth d).contMDiffAt (x := z) |>.mdifferentiableAt (by simp)
  cases side
  · change mvfderiv Completion.ambientEndModel
      (fun z : negativeSeamOpen d => (punctureGeometry d).radius - z.val.2.val) z v = -1 * v.2
    rw [mvfderiv_fun_sub mdifferentiableAt_const h, mvfderiv_const]
    simp [negative_time_value_derivative]
  · change mvfderiv Completion.ambientEndModel
      (fun z : negativeSeamOpen d => 1 + z.val.2.val) z v = 1 * v.2
    rw [mvfderiv_fun_add mdifferentiableAt_const h, mvfderiv_const]
    simp [negative_time_value_derivative]

private theorem negativeRadial_derivative {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (z : negativeSeamOpen d) (v : Model 3 × ℝ) :
    mvfderiv Completion.ambientEndModel (negativeRadial d side) z v =
      negativeRadius d side z • sphereAmbientTangent z.val.1 v.1 +
        (ASDGeometry.endTimeSign side * v.2) • (z.val.1 : Model 4) := by
  unfold negativeRadial
  rw [mvfderiv_fun_smul
    ((negativeRadius_smooth d side).contMDiffAt.mdifferentiableAt (by simp))
    ((negativeSphere_smooth d).contMDiffAt.mdifferentiableAt (by simp))]
  change negativeRadius d side z • mvfderiv _ (negativeSphere (d := d)) z v +
      mvfderiv _ (negativeRadius d side) z v • (z.val.1 : Model 4) = _
  rw [negativeSphere_derivative, negativeRadius_derivative]

private theorem negativePhysical_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (negativePhysical d side) := by
  have h : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ (negativeRadial d side) :=
    (negativeRadius_smooth d side).smul (negativeSphere_smooth d)
  cases side
  · exact (punctureGeometry d).smooth.contMDiff.comp h
  · exact h

private abbrev negativeSample {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    negativeSeamOpen d := ⟨(s, seamSampleTime d), seamSampleTime_negative d⟩

private theorem negative_sample_radii {K : Representative} (d : ImmersedDisk K) (s : UnitS3) :
    0 < negativeRadius d true (negativeSample d s) ∧
    0 < negativeRadius d false (negativeSample d s) ∧
    negativeRadius d false (negativeSample d s) < (punctureGeometry d).radius + uniformCollarWidth d := by
  have hw := (globalCollarWidth_properties d).1
  have hwu := (globalCollarWidth_properties d).2.1
  have hu := (uniformCollarWidth_properties d).2.1
  have hr := (punctureGeometry d).radius_pos
  change 0 < 1 + (-globalCollarWidth d / 2) ∧
    0 < (punctureGeometry d).radius - (-globalCollarWidth d / 2) ∧
    (punctureGeometry d).radius - (-globalCollarWidth d / 2) <
      (punctureGeometry d).radius + uniformCollarWidth d
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem ambient_det_of_outward_tuple (K : Representative)
    (b : KnotHolonomy.Family.KnotComplement.Complement K)
    (v : Fin 3 → TangentSpace (𝓡 3) b) :
    ambientFrameDet (Fin.cons (complementAmbientMap K b) (fun i => complementAmbientTangent K b (v i))) =
      (nativeOutwardFirstRows K b v).det := by
  rw [ambientFrameDet, Module.Basis.det_apply, ← Matrix.det_transpose (nativeOutwardFirstRows K b v)]
  congr 1
  ext i j
  simp only [Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, Matrix.transpose_apply]
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl

private abbrev signedProductFrame (side : Bool) (Kb : Representative) (nu : ℝ)
    (b : KnotHolonomy.Family.KnotComplement.Complement Kb) : Fin 4 → Model 3 × ℝ :=
  Fin.cons (0, ASDGeometry.endTimeSign side)
    (fun i => (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3)
      b (patchedConeFrame Kb nu 1 b i), 0))

private theorem negative_sample_radial_frame_positive {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (Kb : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (b : KnotHolonomy.Family.KnotComplement.Complement Kb) :
    let z := negativeSample d b.val
    0 < ambientFrameDet (fun i => mvfderiv Completion.ambientEndModel (negativeRadial d side) z
      (signedProductFrame side Kb nu b i)) := by
  intro z
  let r := negativeRadius d side z
  let w := signedProductFrame side Kb nu b
  let col : Fin 4 → Model 4 := Fin.cons (complementAmbientMap Kb b)
    (fun i => complementAmbientTangent Kb b (patchedConeFrame Kb nu 1 b i))
  let c : Fin 4 → ℝ := Fin.cons 1 (fun _ : Fin 3 => r)
  have hr : 0 < r := by
    cases side
    · exact (negative_sample_radii d b.val).2.1
    · exact (negative_sample_radii d b.val).1
  have hsign : ASDGeometry.endTimeSign side * ASDGeometry.endTimeSign side = 1 := by
    cases side <;> norm_num [ASDGeometry.endTimeSign]
  have hcols (i : Fin 4) :
      mvfderiv Completion.ambientEndModel (negativeRadial d side) z (w i) = c i • col i := by
    rw [negativeRadial_derivative]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [w, c, col, signedProductFrame, hsign, complementAmbientMap, z]
    · simp [w, c, col, signedProductFrame, z, complementAmbientTangent_eq,
        KnotHolonomy.Family.KnotComplement.inclusion]
      rfl
  change 0 < ambientFrameDet (fun i => mvfderiv Completion.ambientEndModel (negativeRadial d side) z (w i))
  rw [show (fun i => mvfderiv Completion.ambientEndModel (negativeRadial d side) z (w i)) =
    (fun i => c i • col i) from funext hcols]
  change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (fun i => c i • col i)
  rw [AlternatingMap.map_smul_univ, smul_eq_mul]
  have hc : 0 < ∏ i, c i := by
    apply Finset.prod_pos
    intro i _
    exact Fin.cases (by change (0 : ℝ) < 1; norm_num) (fun _ => hr) i
  have hcol : 0 < ambientFrameDet col := by
    rw [show col = Fin.cons (complementAmbientMap Kb b)
      (fun i => complementAmbientTangent Kb b (patchedConeFrame Kb nu 1 b i)) from rfl,
      ambient_det_of_outward_tuple]
    exact patchedConeFrame_outward_det_pos Kb hnu 1 b
  exact mul_pos hc hcol

private theorem negative_sample_physical_frame_positive {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (Kb : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (b : KnotHolonomy.Family.KnotComplement.Complement Kb) :
    let z := negativeSample d b.val
    0 < ambientFrameDet (fun i => mvfderiv Completion.ambientEndModel (negativePhysical d side) z
      (signedProductFrame side Kb nu b i)) := by
  intro z
  have h := negative_sample_radial_frame_positive d side Kb hnu b
  cases side
  · let g := punctureGeometry d
    let F := negativeRadial d false
    let w := signedProductFrame false Kb nu b
    have hF : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ F :=
      (negativeRadius_smooth d false).smul (negativeSphere_smooth d)
    have hG : MDifferentiableAt (𝓡 4) (𝓡 4) g.chart (F z) :=
      g.smooth.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hsource : F z ∈ g.chart.source := by
      apply (uniformCollarWidth_properties d).2.2.2.2.1
      have hr := (negative_sample_radii d b.val).2
      have hnorm : ‖(b.val : Model 4)‖ = 1 := mem_sphere_zero_iff_norm.mp b.val.property
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖negativeRadius d false z • (b.val : Model 4)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hnorm, mul_one]
      exact hr.2.le
    have hcols (i : Fin 4) :
        mvfderiv Completion.ambientEndModel (negativePhysical d false) z (w i) =
          fderiv ℝ g.chart (F z) (mvfderiv Completion.ambientEndModel F z (w i)) := by
      have hh := mvfderiv_comp_apply z hG (hF.contMDiffAt.mdifferentiableAt (by simp)) (w i)
      rw [mvfderiv_eq_fderiv] at hh
      exact hh
    rw [show _ = (fderiv ℝ g.chart (F z)) ∘ (fun i =>
      mvfderiv Completion.ambientEndModel F z (w i)) from funext hcols, ambientFrameDet_map]
    exact mul_pos (g.positive _ hsource) h
  · exact h

/-- In the original exterior chart the orientation density cancels the physical chart Jacobian. -/
private theorem negative_sample_core_frame_positive {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (Kb : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (b : KnotHolonomy.Family.KnotComplement.Complement Kb) :
    let z := negativeSample d b.val
    let f := negativeCore d side
    let w := signedProductFrame side Kb nu b
    Completion.PositiveAmbientFrame d (f z)
      (fun i => mfderiv Completion.ambientEndModel (𝓡∂ 4) f z (w i)) := by
  intro z f w
  let q := negativeExterior d side z
  let e := globalPieceChart d (.inl q)
  let c := e.extend (𝓡∂ 4)
  let a := oldShellAmbientChartAt d q.val
  let F := negativePhysical d side
  have hs : f z ∈ e.source := globalPieceChart_mem_source d (.inl q)
  refine ⟨.inl q, hs, ?_⟩
  have he : e ∈ IsManifold.maximalAtlas (𝓡∂ 4) 1 (GlobalBlowup d) :=
    IsManifold.subset_maximalAtlas ⟨.inl q, rfl⟩
  have hchart := e.mdifferentiableAt_extend he hs
  have hcore := (negativeCore_smooth d side).contMDiffAt (x := z) |>.mdifferentiableAt (by simp)
  have hq : q ∈ (chartAt (EuclideanHalfSpace 4) q).source := mem_chart_source _ _
  have hFz : (q.val : Model 4) = F z := negativeExterior_value d side z
  have haSource : F z ∈ a.ambient.source := by
    rw [← hFz]
    exact mem_chart_source (EuclideanHalfSpace 4) q.val
  have hread : (c ∘ f) =ᶠ[𝓝 z] (a.ambient ∘ F) := by
    have hn : ∀ᶠ x in 𝓝 z, negativeExterior d side x ∈ (chartAt (EuclideanHalfSpace 4) q).source :=
      (negativeExterior_smooth d side).continuous.continuousAt
        ((chartAt (EuclideanHalfSpace 4) q).open_source.mem_nhds hq)
    filter_upwards [hn] with x hx
    change c (globalExteriorInclusion d (negativeExterior d side x)) = a.ambient (F x)
    rw [globalExterior_extended_value d q _ hx, negativeExterior_value]
  have hval : c (f z) = a.ambient (F z) := hread.eq_of_nhds
  let A := fderiv ℝ a.ambient (F z)
  have hweighted : HalfspaceAtlas.orientationDensity a (a.ambient (F z)) * LinearMap.det A.toLinearMap = 1 := by
    have hh := ambient_weighted_coordinate_transition a id (F z) differentiableAt_id haSource
    simpa [A] using hh
  have hF : MDifferentiableAt Completion.ambientEndModel (𝓡 4) F z :=
    (negativePhysical_smooth d side).contMDiffAt.mdifferentiableAt (by simp)
  have ha : MDifferentiableAt (𝓡 4) (𝓡 4) a.ambient (F z) :=
    ((a.smooth.contDiffAt (a.ambient.open_source.mem_nhds haSource)).differentiableAt (by simp)).mdifferentiableAt
  have hcols (i : Fin 4) :
      mvfderiv (𝓡∂ 4) c (f z) (mfderiv Completion.ambientEndModel (𝓡∂ 4) f z (w i)) =
        A (mvfderiv Completion.ambientEndModel F z (w i)) := by
    have hleft := mvfderiv_comp_apply z hchart hcore (w i)
    have hright := mvfderiv_comp_apply z ha hF (w i)
    rw [mvfderiv_eq_fderiv] at hright
    have hread' : mvfderiv Completion.ambientEndModel (c ∘ f) z =
        mvfderiv Completion.ambientEndModel (a.ambient ∘ F) z := by
      unfold mvfderiv
      rw [hread.mfderiv_eq]
      rfl
    exact hleft.symm.trans ((DFunLike.congr_fun hread' (w i)).trans hright)
  change 0 < HalfspaceAtlas.orientationDensity a (c (f z)) *
    ambientFrameDet (fun i => mvfderiv (𝓡∂ 4) c (f z)
      (mfderiv Completion.ambientEndModel (𝓡∂ 4) f z (w i)))
  rw [hval, show _ = A ∘ (fun i => mvfderiv Completion.ambientEndModel F z (w i)) from funext hcols,
    ambientFrameDet_map, ← mul_assoc, hweighted, one_mul]
  exact negative_sample_physical_frame_positive d side Kb hnu b

private theorem signed_original_end_orientation {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      {nu : ℝ} (_hnu : nu ≠ 0),
      let b := ASDGeometry.endBoundaryPoint G side p hp
      let w := signedProductFrame side (ASDGeometry.endKnot (K := K) side) nu b
      0 < ASDGeometry.orientationForm G (ASDGeometry.endPoint G side p hp)
        (fun i => ASDGeometry.endVector G side p hp (w i)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro side p hp nu hnu b w
  let Kb := ASDGeometry.endKnot (K := K) side
  let f := seamMap d side
  let z := negativeSample d p.1
  let core := negativeCore d side
  let inc := (Subtype.val : negativeSeamOpen d → UnitS3 × Completion.SeamTime d)
  have hGeom : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ f := by
    cases side
    · exact G.innerSeam_immersion
    · exact G.outerSeam_immersion
  have hEq : Completion.ambientCore d ∘ core = f ∘ inc := by
    funext x
    have hx : (x.val.2 : ℝ) < 0 := x.property
    cases side
    · change Completion.ambientCore d (globalInnerCollar d (negativeCollarMap d x)) =
        Completion.innerSeam d x.val
      simp only [Completion.innerSeam, dite_eq_left (le_of_lt hx), negativeCollarMap]
    · change Completion.ambientCore d (globalOuterCollar d (negativeCollarMap d x)) =
        Completion.outerSeam d x.val
      simp only [Completion.outerSeam, dite_eq_left (le_of_lt hx), negativeCollarMap]
  have hseed : 0 < G.ambientOrientation.topForm (f z.val)
      (fun i => mfderiv Completion.ambientEndModel (𝓡 4) f z.val (w i)) := by
    have hP := negative_sample_core_frame_positive d side Kb hnu b
    have hA := G.ambientOrientation_core (core z)
      (fun i => mfderiv Completion.ambientEndModel (𝓡∂ 4) core z (w i)) hP
    have heval : Completion.ambientCore d (core z) = f z.val := congrFun hEq z
    have hcoreMD := (negativeCore_smooth d side).contMDiffAt (x := z) |>.mdifferentiableAt (by simp)
    have hambMD := G.ambientCore_smooth.contMDiffAt (x := core z) |>.mdifferentiableAt (by simp)
    have hincMD := (contMDiff_subtype_val (I := Completion.ambientEndModel) (U := negativeSeamOpen d)
      (n := ∞)).contMDiffAt (x := z) |>.mdifferentiableAt (by simp)
    have hfMD := hGeom.contMDiff.contMDiffAt (x := z.val) |>.mdifferentiableAt (by simp)
    have hcols (i : Fin 4) :
        mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (core z)
          (mfderiv Completion.ambientEndModel (𝓡∂ 4) core z (w i)) =
        mfderiv Completion.ambientEndModel (𝓡 4) f z.val (w i) := by
      have ha := mfderiv_comp_apply z hambMD hcoreMD (w i)
      have hf := mfderiv_comp_apply z hfMD hincMD (w i)
      rw [hEq] at ha
      rw [opens_val_mfderiv] at hf
      exact ha.symm.trans hf
    have hcolumns :
        (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (Completion.ambientCore d) (core z)
          (mfderiv Completion.ambientEndModel (𝓡∂ 4) core z (w i))) =
        (fun i => mfderiv Completion.ambientEndModel (𝓡 4) f z.val (w i)) := funext hcols
    rw [hcolumns] at hA
    have htform := congrArg (fun y => G.ambientOrientation.topForm y
      (fun i => mfderiv Completion.ambientEndModel (𝓡 4) f z.val (w i))) heval
    exact htform ▸ hA
  have hw : LinearIndependent ℝ w := by
    let A := (G.ambientOrientation.topForm (f z.val)).compContinuousLinearMap
      (mfderiv Completion.ambientEndModel (𝓡 4) f z.val)
    by_contra h
    exact (ne_of_gt hseed) (A.toAlternatingMap.map_linearDependent w h)
  let t := positiveSeamInclusion d p
  have hPositive := signed_seam_orientation_propagates G side p.1 w hw z.val.2 t.2 hseed
  have hEndMap : f ∘ positiveSeamInclusion d = ASDGeometry.openEndMap (d := d) side :=
    funext (seam_map_at_positive side)
  have hTarget : f t = ASDGeometry.openEndMap (d := d) side p :=
    congrFun hEndMap p
  have hEndDerivative (v : Model 3 × ℝ) :
      mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := d) side) p v =
      mfderiv Completion.ambientEndModel (𝓡 4) f t v := by
    have hpMD := (positiveSeamInclusion_smooth d).contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
    have hfMD := hGeom.contMDiff.contMDiffAt (x := t) |>.mdifferentiableAt (by simp)
    have hh := mfderiv_comp_apply p hfMD hpMD v
    rw [hEndMap, positive_seam_inclusion_mfderiv] at hh
    exact hh
  let q := ASDGeometry.endPoint G side p hp
  let A := mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q
  have hA : A.IsInvertible := complementInclusionInvertible G q
  have hInclusion (i : Fin 4) :
      A (ASDGeometry.endVector G side p hp (w i)) =
      mfderiv Completion.ambientEndModel (𝓡 4) f t (w i) := by
    change A (A.inverse _) = _
    rw [hA.self_apply_inverse, hEndDerivative]
  rw [ASDGeometry.orientationForm, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change 0 < G.ambientOrientation.topForm (ASDGeometry.openEndMap (d := d) side p)
    (fun i => A (ASDGeometry.endVector G side p hp (w i)))
  rw [← hTarget, show _ = (fun i => mfderiv Completion.ambientEndModel (𝓡 4) f t (w i))
    from funext hInclusion]
  exact hPositive

/-- The signed time axis and the three original patched-cone axes give the physical positive frame on either end. -/
theorem the_original_perturbed_ends_have_their_actual_signed_physical_frame :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    S.GeometryConditions →
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      let q := ASDGeometry.endPoint G side p hp
      let Kb := ASDGeometry.endKnot (K := K) side
      let b := ASDGeometry.endBoundaryPoint G side p hp
      let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
      let spatial := fun i : Fin 3 =>
        mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
          (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame
            Kb (ν : ℝ) 1 b i)
      let endFrame : Fin 4 → TangentSpace Completion.ambientEndModel p :=
        Fin.cons (0, ASDGeometry.endTimeSign side) (fun i => (spatial i, 0))
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q,
        (∀ i : Fin 4, e (axis i) = ASDGeometry.endVector G side p hp (endFrame i)) ∧
        (∀ i j : Fin 4, S.metricData.metric.tensor q (e (axis i)) (e (axis j)) =
          if i = j then 1 else 0) ∧
        0 < ASDGeometry.orientationForm G q (fun i => e (axis i)) := by
  intro K disk ν omega S hGeom G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro side p ht hp q Kb b axis spatial endFrame
  obtain ⟨e, hcols, hmetric⟩ := physical_signed_metric_frame S hGeom side p ht hp
  refine ⟨e, hcols, hmetric, ?_⟩
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hGeom.metric.1)
  rw [show (fun i => e (axis i)) = fun i => ASDGeometry.endVector G side p hp (endFrame i)
    from funext hcols]
  exact signed_original_end_orientation G side p hp hν

#print axioms the_original_perturbed_ends_have_their_actual_signed_physical_frame
end KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame