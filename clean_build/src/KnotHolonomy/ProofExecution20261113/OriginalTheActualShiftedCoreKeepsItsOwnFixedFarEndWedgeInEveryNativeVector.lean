import KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalTailsMoveByLiteralIsometricTimeTranslationWithTheRestrictedMeasure
import KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedPhysicalVelocityRecoversTheActualSpatialRestrictionOfTheVerySameCore
import KnotHolonomy.ProofExecution20261113.OriginalTheSameTrueTranslatedTwoFormWorksForEveryWeakRepresentativeOfTheScaledNativeConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualBodyTargetAlgebra

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000000
set_option maxRecDepth 80000
set_option synthInstance.maxHeartbeats 2800000

open Set Filter MeasureTheory Manifold Bundle Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Dots.Development.BoundaryTransport
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows (timePath)
open OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
open OriginalASDMeasuredPRO002ActualSignedTargetNativeFiber (same_six_actual_basis_pairs_determine_the_alternating_tensor)
open private complementInclusionInvertible openEndImmersion from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private oriented_orthonormal_hodge from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
  (ConnectionCore coreConnection EndRestrictionOutput SmoothGradientOutput EquationSpace)
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators Classical Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private matrix_of_end_action from
  KnotHolonomy.ProofExecution20261113.OriginalEveryTranslatedPhysicalVelocityRecoversTheActualSpatialRestrictionOfTheVerySameCore
open private actual_end_point_off_surface_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedCoreKeepsItsOwnFixedFarEndWedgeInEveryNativeVector

universe u

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private abbrev EndDomain := UnitS3 × Completion.PositiveTime

private def modelMatrixLinear : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 where
  toFun := ASDAdjoint.modelMatrix
  map_add' x y := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]
  map_smul' s x := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]

private def advance (δ : ℝ) (hδ : 0 ≤ δ) (r : Completion.PositiveTime) :
    Completion.PositiveTime :=
  ⟨r.val + δ, lt_of_lt_of_le r.property (le_add_of_nonneg_right hδ)⟩

private theorem positive_chart_value (r s : Completion.PositiveTime) :
    extChartAt 𝓘(ℝ,ℝ) r s = s.val := by
  change chartAt ℝ r s = s.val
  rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe,
    chartAt_self_eq]
  rfl

private theorem advance_mfderiv (δ : ℝ) (hδ : 0 ≤ δ) (r : Completion.PositiveTime) :
    HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (advance δ hδ) r (ContinuousLinearMap.id ℝ ℝ) := by
  have hcont : Continuous (advance δ hδ) :=
    (continuous_subtype_val.add continuous_const).subtype_mk _
  refine ⟨hcont.continuousAt, ?_⟩
  let φ := extChartAt 𝓘(ℝ,ℝ) r
  have ht : φ.target ∈ 𝓝 r.val := by
    rw [← positive_chart_value r r]
    exact (isOpen_extChartAt_target (I := 𝓘(ℝ,ℝ)) r).mem_nhds (mem_extChartAt_target r)
  have hEq : (fun y : ℝ => y + δ) =ᶠ[𝓝 r.val]
      writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) r (advance δ hδ) := by
    filter_upwards [ht] with y hy
    change y + δ = extChartAt 𝓘(ℝ,ℝ) (advance δ hδ r) (advance δ hδ (φ.symm y))
    rw [positive_chart_value]
    change y + δ = (φ.symm y).val + δ
    rw [← positive_chart_value r (φ.symm y)]
    exact congrArg (fun z : ℝ => z + δ) (φ.right_inv hy).symm
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) r.val).add_const δ).congr_of_eventuallyEq hEq.symm
  change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) r (advance δ hδ))
    (ContinuousLinearMap.id ℝ ℝ) (Set.range (id : ℝ → ℝ)) (extChartAt 𝓘(ℝ,ℝ) r r)
  rw [positive_chart_value, Set.range_id, hasFDerivWithinAt_univ]
  exact hd

private theorem shift_mfderiv (δ : ℝ) (hδ : 0 ≤ δ) (p : EndDomain) :
    let f := originalCylinderTimeShift δ hδ
    MDifferentiableAt Completion.ambientEndModel Completion.ambientEndModel f p ∧
    ∀ v : TangentSpace Completion.ambientEndModel p,
      mfderiv Completion.ambientEndModel Completion.ambientEndModel f p v = v := by
  intro f
  have heq : f = Prod.map id (advance δ hδ) := by
    funext z
    exact Prod.ext rfl (Subtype.ext rfl)
  rw [heq]
  have ha := advance_mfderiv δ hδ p.2
  have hi : MDifferentiableAt (𝓡 3) (𝓡 3) id p.1 := mdifferentiableAt_id
  refine ⟨hi.prodMap' ha.mdifferentiableAt, ?_⟩
  intro v
  rw [mfderiv_prodMap hi ha.mdifferentiableAt, mfderiv_id, ha.mfderiv]
  rfl

private theorem fixed_local_end_chart
    (G : Completion.Geometry disk) (side : Bool) (p₀ : EndDomain)
    (h₀ : ASDGeometry.openEndMap (d := disk) side p₀ ∉ range (Completion.surfaceMap disk)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∃ Φ : EndDomain → P, ∀ p (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
      Φ p = ASDGeometry.endPoint G side p hp ∧
      MDifferentiableAt Completion.ambientEndModel (𝓡 4) Φ p ∧
      ∀ v : TangentSpace Completion.ambientEndModel p,
        mfderiv Completion.ambientEndModel (𝓡 4) Φ p v = ASDGeometry.endVector G side p hp v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let Em := ASDGeometry.openEndMap (d := disk) side
  let Φ : EndDomain → P := fun p =>
    if hp : Em p ∉ range (Completion.surfaceMap disk) then ASDGeometry.endPoint G side p hp
    else ASDGeometry.endPoint G side p₀ h₀
  refine ⟨Φ, ?_⟩
  intro p hp
  have hΦ : Φ p = ASDGeometry.endPoint G side p hp := dite_eq_left hp
  let inc := (Subtype.val : P → Completion.Ambient disk)
  have hem : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ Em :=
    (openEndImmersion G side).contMDiff
  have hn : Em ⁻¹' (G.complementOpen : Set (Completion.Ambient disk)) ∈ 𝓝 p :=
    (G.complementOpen.isOpen.preimage hem.continuous).mem_nhds hp
  have heq : inc ∘ Φ =ᶠ[𝓝 p] Em := by
    filter_upwards [hn] with z hz
    change Em z ∉ range (Completion.surfaceMap disk) at hz
    exact congrArg inc (dite_eq_left hz)
  have hc : ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ Φ p :=
    (ContMDiffAt.subtypeVal_comp_iff G.complementOpen Φ p).mp
      ((hem p).congr_of_eventuallyEq heq)
  have hd := hc.mdifferentiableAt (by simp)
  have hi := (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)
    (Φ p)).mdifferentiableAt (by simp)
  have hb := (mfderiv_comp p hi hd).symm.trans heq.mfderiv_eq
  refine ⟨hΦ, hd, ?_⟩
  intro v
  have ht : mfderiv (𝓡 4) (𝓡 4) inc (ASDGeometry.endPoint G side p hp)
      (mfderiv Completion.ambientEndModel (𝓡 4) Φ p v) =
      mfderiv Completion.ambientEndModel (𝓡 4) Em p v := by
    have hv := DFunLike.congr_fun hb v
    change mfderiv (𝓡 4) (𝓡 4) inc (Φ p) (mfderiv Completion.ambientEndModel (𝓡 4) Φ p v) =
      mfderiv Completion.ambientEndModel (𝓡 4) Em p v at hv
    have he := congrArg
      (fun x : P => (mfderiv (𝓡 4) (𝓡 4) inc x : Model 4 →L[ℝ] Model 4)
        (mfderiv Completion.ambientEndModel (𝓡 4) Φ p v)) hΦ
    exact he.symm.trans hv
  exact ((complementInclusionInvertible G (ASDGeometry.endPoint G side p hp)).inverse_apply_eq.mpr ht.symm).symm

/-- The genuine lemma for both velocities at once. The point goes through the
existing collar translation law; the tangents are derived from its local germ. -/
private theorem literal_end_velocity
    (G : Completion.Geometry disk) (side : Bool) (δ : ℝ) (hδ : 0 ≤ δ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let Em := ASDGeometry.openEndMap (d := disk) side
    ∀ (f : OpenPartialHomeomorph P P),
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ (p : EndDomain), 1 < p.2.val → ∀ hp : Em p ∉ range (Completion.surfaceMap disk),
        (f (ASDGeometry.endPoint G side p hp)).val = Em (originalCylinderTimeShift δ hδ p)) →
      ∀ (p : EndDomain) (_ht : 1 < p.2.val)
        (hp : Em p ∉ range (Completion.surfaceMap disk)),
        let p' := originalCylinderTimeShift δ hδ p
        ∀ hp' : Em p' ∉ range (Completion.surfaceMap disk),
          let q := ASDGeometry.endPoint G side p hp
          let q' := ASDGeometry.endPoint G side p' hp'
          q ∈ f.source → f q = q' ∧
          ∀ v : TangentSpace Completion.ambientEndModel p,
            mfderiv (𝓡 4) (𝓡 4) f q (ASDGeometry.endVector G side p hp v) =
            ASDGeometry.endVector G side p' hp' v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P Em f hf hMove p ht hp p' hp' q q' hq
  let sh := originalCylinderTimeShift δ hδ
  obtain ⟨Φ, hΦ⟩ := fixed_local_end_chart G side p hp
  have hEq : (f : P → P) ∘ Φ =ᶠ[𝓝 p] Φ ∘ sh := by
    have hem : Continuous Em := (openEndImmersion G side).contMDiff.continuous
    have h1 := (G.complementOpen.isOpen.preimage hem).mem_nhds hp
    have h2 : {z : EndDomain | (1 : ℝ) < z.2.val} ∈ 𝓝 p :=
      (isOpen_lt (continuous_const : Continuous (fun _ : EndDomain => (1 : ℝ)))
        (continuous_subtype_val.comp continuous_snd)).mem_nhds ht
    have h3 := ((shift_mfderiv δ hδ p).1.continuousAt).preimage_mem_nhds
      ((G.complementOpen.isOpen.preimage hem).mem_nhds hp')
    filter_upwards [h1, h2, h3] with z hz hzt hz'
    change Em z ∉ range (Completion.surfaceMap disk) at hz
    change Em (sh z) ∉ range (Completion.surfaceMap disk) at hz'
    change 1 < z.2.val at hzt
    change f (Φ z) = Φ (sh z)
    rw [(hΦ z hz).1, (hΦ (sh z) hz').1]
    exact Subtype.ext (hMove z hzt hz)
  have hΦq : Φ p = q := (hΦ p hp).1
  have hfq : MDifferentiableAt (𝓡 4) (𝓡 4) f (Φ p) := by
    rw [hΦq]
    exact (hf.contMDiffAt (f.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp p (f := Φ) (g := (f : P → P)) hfq (hΦ p hp).2.1
  have hd := mfderiv_comp p (f := sh) (g := Φ) (hΦ p' hp').2.1
    (shift_mfderiv δ hδ p).1
  have hdEq : mfderiv Completion.ambientEndModel (𝓡 4) ((f : P → P) ∘ Φ) p =
      mfderiv Completion.ambientEndModel (𝓡 4) (Φ ∘ sh) p := by
    ext v
    exact DFunLike.congr_fun hEq.mfderiv_eq v
  have hv := hc.symm.trans (hdEq.trans hd)
  refine ⟨Subtype.ext (hMove p ht hp), ?_⟩
  intro v
  have hw := DFunLike.congr_fun hv v
  change mfderiv (𝓡 4) (𝓡 4) f (Φ p) (mfderiv Completion.ambientEndModel (𝓡 4) Φ p v) =
    mfderiv Completion.ambientEndModel (𝓡 4) Φ (sh p)
      (mfderiv Completion.ambientEndModel Completion.ambientEndModel sh p v) at hw
  have hLeft := congrArg
    (fun x : P => (mfderiv (𝓡 4) (𝓡 4) f x : Model 4 →L[ℝ] Model 4)
      (ASDGeometry.endVector G side p hp v)) hΦq
  have hIn := congrArg
    (fun w : Model 4 => (mfderiv (𝓡 4) (𝓡 4) f (Φ p) : Model 4 →L[ℝ] Model 4) w)
    ((hΦ p hp).2.2 v)
  have hOut := congrArg
    (fun w : TangentSpace Completion.ambientEndModel p =>
      mfderiv Completion.ambientEndModel (𝓡 4) Φ (sh p) w)
    ((shift_mfderiv δ hδ p).2 v)
  exact hLeft.symm.trans (hIn.symm.trans (hw.trans (hOut.trans ((hΦ p' hp').2.2 v))))

private theorem literal_end_projection
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (side : Bool) (δ : ℝ) (hδ : 0 ≤ δ) (f : OpenPartialHomeomorph P P),
      let Em := ASDGeometry.openEndMap (d := disk) side
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
      (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
        ∀ hp : Em p ∉ range (Completion.surfaceMap disk),
          (f (ASDGeometry.endPoint G side p hp)).val = Em (originalCylinderTimeShift δ hδ p)) →
      ∀ (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : Em p ∉ range (Completion.surfaceMap disk)),
        let p' := originalCylinderTimeShift δ hδ p
        ∀ _hp' : Em p' ∉ range (Completion.surfaceMap disk),
        let q := ASDGeometry.endPoint G side p hp
        q ∈ f.source →
        ∀ (c : ℝ) (Y W : ASDClosedGraph.TwoForm E),
          let pull := fun (T : ASDClosedGraph.TwoForm E) =>
            originalActualAdjointTensorPullback E J side f (fun x => (T x).toContinuousMultilinearMap)
          (∀ v, Y q v = c • pull W q v) →
          ∀ v, plus Y q v = c • pull (plus W) q v := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P plus side δ hδ f Em hf hMove p ht hp p' hp' q hq c Y W pull hY
  let q' := ASDGeometry.endPoint G side p' hp'
  have ht' : 1 < p'.2.val :=
    lt_of_lt_of_le ht (show p.2.val ≤ p.2.val + δ from le_add_of_nonneg_right hδ)
  obtain ⟨hm, hTan⟩ := literal_end_velocity
    G side δ hδ f hf hMove p ht hp hp' hq
  obtain ⟨e,hcols,hgram,hor⟩ :=
    the_original_perturbed_ends_have_their_actual_signed_physical_frame S hG side p ht hp
  obtain ⟨e',hcols',hgram',hor'⟩ :=
    the_original_perturbed_ends_have_their_actual_signed_physical_frame S hG side p' ht' hp'
  let axis (i : Fin 4) : Model 4 := EuclideanSpace.single i 1
  let D := mfderiv (𝓡 4) (𝓡 4) f q
  have hv (i : Fin 4) : D (e (axis i)) = e' (axis i) := by
    let Kb := ASDGeometry.endKnot (K := K) side
    let y := ASDGeometry.endBoundaryPoint G side p hp
    let y' := ASDGeometry.endBoundaryPoint G side p' hp'
    have hy : y' = y := Subtype.ext rfl
    let spatial (z : KnotHolonomy.Family.KnotComplement.Complement Kb) (j : Fin 3) : Model 3 :=
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) z
        (patchedConeFrame Kb (ν : ℝ) 1 z j)
    rw [hcols,hcols']
    change D (ASDGeometry.endVector G side p hp
      (Fin.cons (α := fun _ : Fin 4 => TangentSpace Completion.ambientEndModel p) (0, ASDGeometry.endTimeSign side) (fun j => (spatial y j,0)) i)) =
      ASDGeometry.endVector G side p' hp'
        (Fin.cons (α := fun _ : Fin 4 => TangentSpace Completion.ambientEndModel p') (0, ASDGeometry.endTimeSign side) (fun j => (spatial y' j,0)) i)
    rw [hy]
    exact hTan _
  let C := fun (x : P) => originalActualAdjointEndCoefficientLinear E side x
  have hC : (C q).IsInvertible := original_actual_adjoint_end_coefficient_linear_isInvertible E side p hp
  have hPull (T : ASDClosedGraph.TwoForm E) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      C q (pull T q v) = C q' (T q' (fun j => D (v j))) := by
    let V := fun j => D (v j)
    have hpull := original_actual_tensor_pullback_coefficient_at_vectors
      E J side f (pull T) (fun x => (T x).toContinuousMultilinearMap) q hC rfl v V
      (fun _ => rfl)
    have h₀ : C q (pull T q v) = C (f q) (T (f q) V) := by
      simpa only [C, original_actual_adjoint_end_coefficient_linear_full_value,
        ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using hpull.symm
    exact h₀.trans (congrArg (fun z : P => C z (T z V)) hm)
  let row (l : Fin 6) := ![e (axis (ASDGeometry.pairFirst l)),e (axis (ASDGeometry.pairSecond l))]
  let row' (l : Fin 6) := ![e' (axis (ASDGeometry.pairFirst l)),e' (axis (ASDGeometry.pairSecond l))]
  have hr (l : Fin 6) : (fun j => D (row l j)) = row' l := by
    funext j
    fin_cases j
    · exact hv _
    · exact hv _
  have hBase (l : Fin 6) : C q (Y q (row l)) = c • C q' (W q' (row' l)) := by
    rw [hY, map_smul, hPull, hr]
  have hStar (l : Fin 6) :
      ASDGeometry.hodgeAt G S.metricData.metric q (Y q) (row l) =
        Y q (row (ASDGeometry.complementaryPair l)) :=
    oriented_orthonormal_hodge E S.metricData.metric Y q e hgram hor l
  have hStar' (l : Fin 6) :
      ASDGeometry.hodgeAt G S.metricData.metric q' (W q') (row' l) =
        W q' (row' (ASDGeometry.complementaryPair l)) :=
    oriented_orthonormal_hodge E S.metricData.metric W q' e' hgram' hor' l
  have hRows (l : Fin 6) : C q (plus Y q (row l)) = c • C q' (plus W q' (row' l)) := by
    change C q (((1 / 2 : ℝ) • (Y q + ASDGeometry.hodgeAt G S.metricData.metric q (Y q))) (row l)) =
      c • C q' (((1 / 2 : ℝ) • (W q' + ASDGeometry.hodgeAt G S.metricData.metric q' (W q'))) (row' l))
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      hStar, hStar', map_smul, map_add, hBase]
    rw [← smul_add, smul_comm]
  let L := (C q).compContinuousAlternatingMap (plus Y q)
  let R := c • ((C q').compContinuousAlternatingMap ((plus W q').compContinuousLinearMap D))
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map e.toLinearEquiv
  have hb (i : Fin 4) : b i = e (axis i) := by
    simp [b, axis]
  have hLR : L = R := by
    apply same_six_actual_basis_pairs_determine_the_alternating_tensor b
    intro l
    change C q (plus Y q ![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)]) =
      c • C q' (plus W q' (fun j => D (![b (ASDGeometry.pairFirst l), b (ASDGeometry.pairSecond l)] j)))
    rw [hb,hb]
    change C q (plus Y q (row l)) = c • C q' (plus W q' (fun j => D (row l j)))
    rw [hr]
    exact hRows l
  intro v
  apply hC.injective
  rw [map_smul, hPull]
  exact DFunLike.congr_fun hLR v


private theorem original_time_path_is_fixed_on_the_far_end
    (P : CobordismPerturbations.Data K) (hP : P.CutoffConditions)
    (side : Bool) (r : ℝ) (hr : 3 ≤ r) :
    timePath P side r = P.fixed side := by
  have hz : P.bump side r = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => (not_lt_of_ge hr) ((hP.bump_support side h).2))
  unfold timePath
  rw [hP.cutoff_one side r hr, hz, one_smul, zero_smul, add_zero]

/-- Reuse precisely the timed W from the residual stage (take hStage from
actualFullZeroTrace.2). Transport all its native tangent pairs. On the same
fixed physical frame its self-dual companion has all six signed rows, with
the original fixed perturbation and any restriction of that SAME smooth core.
The scale c is applied exactly once. No perturbation-series premise occurs. -/
theorem the_same_full_core_stage_keeps_its_actual_fixed_signed_wedge_and_projection :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (hP : P.CutoffConditions),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let X := ASDGeometry.Complement G
    letI : MeasurableSpace X := borel _
    let TF := ASDClosedGraph.TwoForm E
    let plus := ASDClosedGraph.selfDualPart E S.metricData.metric
    ∀ (γ : ℝ) (ε C M L B : Bool → ℝ)
      (Ω : ActualCore S → Coefficients → PhysicalBodyRead S) (b : Coefficients)
      (a : ActualCore S) (y : EquationSpace S) (F W : TF),
    fullCoreRows S P.family V (timePath P) γ ε C M L B Ω b a y F W →
    ∃ R : EndRestrictionOutput S (coreConnection S a),
      actualTimedLift S P.family V (timePath P) (coreConnection S a) R W ∧
      ∀ (R' : EndRestrictionOutput S (coreConnection S a))
        (side : Bool) (δ : ℝ) (hδ : 0 ≤ δ) (f : OpenPartialHomeomorph X X),
        let Em := ASDGeometry.openEndMap (d := disk) side
        let Cq := originalActualAdjointEndCoefficientLinear E side
        let pull := fun (T : TF) => originalActualAdjointTensorPullback E J side f
          (fun x => (T x).toContinuousMultilinearMap)
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        (∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
          ∀ hp : Em p ∉ range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G side p hp)).val =
              Em (originalCylinderTimeShift δ hδ p)) →
        ∀ (p : UnitS3 × Completion.PositiveTime) (hp : Em p ∉ range (Completion.surfaceMap disk))
          (ht : 1 < p.2.val) (hfar : 3 ≤ p.2.val + δ),
          let p' := originalCylinderTimeShift δ hδ p
          let ht' : 1 < p'.2.val := (by norm_num : (1 : ℝ) < 3).trans_le hfar
          let hp' : Em p' ∉ range (Completion.surfaceMap disk) :=
            (actual_end_point_off_surface_iff G side p').mpr
              ((actual_end_point_off_surface_iff G side p).mp hp)
          let q := ASDGeometry.endPoint G side p hp
          let _q' := ASDGeometry.endPoint G side p' hp'
          q ∈ f.source →
          let z := ASDGeometry.endBoundaryPoint G side p hp
          let A := (V side).gradient (P.fixed side) (R'.connection side p'.2 ht')
          let push := ASDGeometry.endVector G side p hp
          let signed := ASDGeometry.signedEndVelocity (p := p) side
          let sp := fun j : Fin 3 => patchedConeFrame (ASDGeometry.endKnot (K := K) side)
            (ν : ℝ) 1 z j
          let frame := fun j : Fin 4 =>
            push (Fin.cons (α := fun _ : Fin 4 => TangentSpace Completion.ambientEndModel p) (0, ASDGeometry.endTimeSign side) (fun k => (sp k,0)) j)
          ∀ (c : ℝ) (Y : TF),
            (∀ u, Y q u = c • pull W q u) →
            (∀ v w : TangentSpace Completion.ambientEndModel p,
              ASDAdjoint.modelMatrix (Cq q (Y q ![push v, push w])) =
                c • (signed v • ((2 * Real.pi^2) • A.val z w.1) -
                     signed w • ((2 * Real.pi^2) • A.val z v.1))) ∧
            (∀ l : Fin 6,
              ASDAdjoint.modelMatrix (Cq q
                (plus Y q ![frame (ASDGeometry.pairFirst l),frame (ASDGeometry.pairSecond l)])) =
                c • (Real.pi ^ 2 • A.val z (sp ((![0,1,2,0,1,2] : Fin 6 → Fin 3) l)))) ∧
            (∀ u : Fin 2 → TangentSpace (𝓡 4) q,
              plus Y q u = c • pull (plus W) q u) := by
  intro K disk ν omega S hG P V hP G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro X
  let _ : MeasurableSpace X := borel _
  intro TF plus γ ε C M L B Ω b a y F W hStage
  obtain ⟨_, R, _, _, _, hW, _⟩ := hStage
  refine ⟨R, hW, ?_⟩
  intro R' side δ hδ f Em Cq pull hf hMove p hp ht hfar p' ht' hp' q q' hq
    z A push signed sp frame c Y hY
  have hPath : timePath P side p'.2.val = P.fixed side :=
    original_time_path_is_fixed_on_the_far_end P hP side p'.2.val hfar
  have hR : R.connection side p'.2 ht' = R'.connection side p'.2 ht' :=
    R'.unique side p'.2 ht' _ (R.equation side p'.2 ht')
  have hz : ASDGeometry.endBoundaryPoint G side p' hp' = z := Subtype.ext rfl
  obtain ⟨hm,hVel⟩ := literal_end_velocity
    G side δ hδ f hf hMove p ht hp hp' hq
  let Df := mfderiv (𝓡 4) (𝓡 4) f q
  let push' := ASDGeometry.endVector G side p' hp'
  have hInv : (Cq q).IsInvertible :=
    original_actual_adjoint_end_coefficient_linear_isInvertible E side p hp
  have hTarget (T : TF) (v w : TangentSpace Completion.ambientEndModel p) :
      Cq q (pull T q ![push v,push w]) = Cq q' (T q' ![push' v,push' w]) := by
    let u := ![push v,push w]
    let u' := ![push' v,push' w]
    let du := fun j => Df (u j)
    have hD : du = u' := by
      funext j
      fin_cases j
      · exact hVel v
      · exact hVel w
    have he := original_actual_tensor_pullback_coefficient_at_vectors
      E J side f (pull T) (fun x => (T x).toContinuousMultilinearMap) q hInv rfl u du
      (fun _ => rfl)
    have hh : Cq q (pull T q u) = Cq (f q) (T (f q) du) := by
      simpa only [Cq, original_actual_adjoint_end_coefficient_linear_full_value,
        ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using he.symm
    rw [hD] at hh
    exact hh.trans (congrArg (fun x : X => Cq x (T x u')) hm)
  have hPlus := literal_end_projection
    S hG side δ hδ f hf hMove p ht hp hp' hq c Y W hY
  have hWedge (v w : TangentSpace Completion.ambientEndModel p) :
      ASDAdjoint.modelMatrix (Cq q (Y q ![push v, push w])) =
        c • (signed v • ((2 * Real.pi^2) • A.val z w.1) -
             signed w • ((2 * Real.pi^2) • A.val z v.1)) := by
    have hNative :
        ASDAdjoint.modelMatrix (Cq q' (W q' ![push' v,push' w])) =
          signed v • ((2 * Real.pi^2) • A.val z w.1) -
          signed w • ((2 * Real.pi^2) • A.val z v.1) := by
      symm
      apply matrix_of_end_action E side p' hp'
      intro e
      have hzS : ASDGeometry.endBoundaryPoint S.completion side p' hp' = z := hz
      rw [← hzS]
      simpa only [ASDGeometry.signedEndVelocity, signed, hPath, hR, A, q', push', E, G,
        same_original_end_spatial_tangent_is_the_actual_product_projection] using
        (hW.2 side p' ht' hp' v w e).symm
    rw [hY, map_smul, hTarget W v w]
    change modelMatrixLinear (c • _) = c • _
    rw [map_smul]
    exact congrArg (fun t : Matrix2 => c • t) hNative
  refine ⟨hWedge, ?_, hPlus⟩
  let read := modelMatrixLinear.comp (Cq q).toLinearMap
  let clock : TangentSpace Completion.ambientEndModel p := (0, ASDGeometry.endTimeSign side)
  let sv (j : Fin 3) : TangentSpace Completion.ambientEndModel p := (sp j,0)
  have hTime : signed clock = 1 := by
    change ASDGeometry.endTimeSign side * ASDGeometry.endTimeSign side = 1
    cases side <;> norm_num [ASDGeometry.endTimeSign]
  have hSpace (j : Fin 3) : signed (sv j) = 0 := mul_zero _
  have mixed (j : Fin 3) : read (Y q ![push clock,push (sv j)]) =
      c • ((2 * Real.pi ^ 2) • A.val z (sp j)) := by
    change ASDAdjoint.modelMatrix (Cq q (Y q ![push clock,push (sv j)])) = _
    simpa only [hTime, hSpace, one_smul, zero_smul, sub_zero] using hWedge clock (sv j)
  have inside (i j : Fin 3) : read (Y q ![push (sv i),push (sv j)]) = 0 := by
    change ASDAdjoint.modelMatrix (Cq q (Y q ![push (sv i),push (sv j)])) = _
    simp only [hWedge, hSpace, zero_smul, sub_zero, smul_zero]
  obtain ⟨phys, hCols, hMetric, hOrient⟩ :=
    the_original_perturbed_ends_have_their_actual_signed_physical_frame S hG side p ht hp
  let axis (i : Fin 4) : Model 4 := EuclideanSpace.single i 1
  have hf' (i : Fin 4) : phys (axis i) = frame i := by
    simp only [axis, hCols, frame]
    apply congrArg push
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cons_succ]
      apply congrArg (fun u : Model 3 => (u, (0 : ℝ)))
      exact DFunLike.congr_fun (same_original_boundary_inclusion_derivative_is_identity
        (ASDGeometry.endKnot (K := K) side) z) (sp j)
  let row (l : Fin 6) := ![frame (ASDGeometry.pairFirst l), frame (ASDGeometry.pairSecond l)]
  have hStar (l : Fin 6) :
      ASDGeometry.hodgeAt G S.metricData.metric q (Y q) (row l) =
        Y q (row (ASDGeometry.complementaryPair l)) := by
    have hs := oriented_orthonormal_hodge E S.metricData.metric Y q phys hMetric hOrient l
    change ASDGeometry.hodgeAt G S.metricData.metric q (Y q)
        ![phys (axis (ASDGeometry.pairFirst l)), phys (axis (ASDGeometry.pairSecond l))] =
      Y q ![phys (axis (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))),
        phys (axis (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)))] at hs
    simpa only [row, hf'] using hs
  have hMixedRow (j : Fin 3) : read (Y q (row (Fin.castAdd 3 j))) =
      c • ((2 * Real.pi ^ 2) • A.val z (sp j)) := by
    have he : row (Fin.castAdd 3 j) = ![push clock, push (sv j)] := by
      fin_cases j <;> rfl
    rw [he]
    exact mixed j
  have hInsideRow (j : Fin 3) : read (Y q (row (Fin.natAdd 3 j))) = 0 := by
    fin_cases j
    · exact inside 1 2
    · exact inside 2 0
    · exact inside 0 1
  have hHalf (j : Fin 3) : (1 / 2 : ℝ) • (c • ((2 * Real.pi ^ 2) • A.val z (sp j))) =
      c • (Real.pi ^ 2 • A.val z (sp j)) := by
    simp only [smul_smul]
    congr 1
    ring
  have hFront (j : Fin 3) :
      (1 / 2 : ℝ) • (read (Y q (row (Fin.castAdd 3 j))) +
        read (Y q (row (Fin.natAdd 3 j)))) = c • (Real.pi ^ 2 • A.val z (sp j)) := by
    rw [hMixedRow, hInsideRow, add_zero]
    exact hHalf j
  have hBack (j : Fin 3) :
      (1 / 2 : ℝ) • (read (Y q (row (Fin.natAdd 3 j))) +
        read (Y q (row (Fin.castAdd 3 j)))) = c • (Real.pi ^ 2 • A.val z (sp j)) := by
    rw [hMixedRow, hInsideRow, zero_add]
    exact hHalf j
  intro l
  change read (((1/2 : ℝ) • (Y q + ASDGeometry.hodgeAt G S.metricData.metric q (Y q))) (row l)) = _
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
    hStar, map_smul, map_add]
  fin_cases l
  · exact hFront 0
  · exact hFront 1
  · exact hFront 2
  · exact hBack 0
  · exact hBack 1
  · exact hBack 2

end KnotHolonomy.ProofExecution20261113.OriginalTheActualShiftedCoreKeepsItsOwnFixedFarEndWedgeInEveryNativeVector
