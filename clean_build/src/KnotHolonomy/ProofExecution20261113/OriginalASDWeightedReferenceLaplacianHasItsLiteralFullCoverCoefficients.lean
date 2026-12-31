import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

universe u

open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private def axis (i : Fin 4) : X4 := EuclideanSpace.single i 1

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1156:{stage}:NOT_PASS {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem coordinate_sum (v : X4) : (∑ i, v.ofLp i • axis i) = v := by
  simpa only [axis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem det_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem inverse_entry_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

/-- Collect the first and zeroth order terms after the same inverse-Gram contraction. -/
private theorem collect_cover_terms
    (a : Fin 4 → Fin 4 → ℝ) (γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (B : Fin 4 → EndAd) (H : Fin 4 → Fin 4 → EndAd)
    (d : Fin 4 → Ad) (dd : Fin 4 → Fin 4 → Ad) (v : Ad) :
    -(∑ i, ∑ j, a i j • (dd i j + B i (d j) + B j (d i) -
      (∑ k, γ i j k • d k) + H i j v)) =
      -(∑ i, ∑ j, a i j • dd i j) +
        (∑ k, (-∑ i, ∑ j, a i j •
          (((if j = k then B i else 0) + (if i = k then B j else 0)) -
            (γ i j k) • ContinuousLinearMap.id ℝ Ad) : EndAd) (d k)) +
        (-∑ i, ∑ j, a i j • H i j : EndAd) v := by
  classical
  have hsingle (i j : Fin 4) :
      (∑ k : Fin 4, (((if j = k then B i else 0) + (if i = k then B j else 0)) -
        (γ i j k) • ContinuousLinearMap.id ℝ Ad) (d k)) =
      B i (d j) + B j (d i) - ∑ k, γ i j k • d k := by
    simp only [sub_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    have hj (k : Fin 4) : (if j = k then B i else 0) (d k) =
        if j = k then B i (d j) else 0 := by by_cases hk : j = k <;> simp [hk]
    have hi (k : Fin 4) : (if i = k then B j else 0) (d k) =
        if i = k then B j (d i) else 0 := by by_cases hk : i = k <;> simp [hk]
    simp only [hj, hi, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  let M : Fin 4 → Fin 4 → Fin 4 → EndAd := fun i j k =>
    ((if j = k then B i else 0) + (if i = k then B j else 0)) -
      (γ i j k) • ContinuousLinearMap.id ℝ Ad
  have hmTerm :
      (∑ k, (-∑ i, ∑ j, a i j • M i j k : EndAd) (d k)) =
        -(∑ i, ∑ j, a i j • (B i (d j) + B j (d i) - ∑ k, γ i j k • d k)) := by
    calc
      _ = -(∑ k, ∑ i, ∑ j, a i j • (M i j k) (d k)) := by
        simp only [neg_apply, sum_apply, smul_apply, Finset.sum_neg_distrib]
      _ = -(∑ i, ∑ j, ∑ k, a i j • (M i j k) (d k)) := by
        apply congrArg Neg.neg
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := by
        apply congrArg Neg.neg
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.smul_sum]
        exact congrArg (fun x : Ad => a i j • x) (hsingle i j)
  rw [show (∑ k, (-∑ i, ∑ j, a i j • M i j k : EndAd) (d k)) = _ from hmTerm]
  simp only [neg_apply, sum_apply,
    smul_apply, smul_add, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

run_cmd recordBoundary "FINITE_COEFFICIENT_CONTRACTION_DONE"

/-- In the vector-space chart, the native tangent frame is the literal coordinate basis. -/
private theorem model_tangent_frame (x : X4) (i : Fin 4) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x)
      (CovariantSobolev.tangentFrame (n := 4) x i) = axis i := by
  let e := CovariantSobolev.tangentCoordinates (n := 4) x
  have he (v : TangentSpace (𝓡 4) x) :
      e v = (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) v := by
    change ((trivializationAt X4 (TangentSpace (𝓡 4)) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x)) v = _
    let tr := trivializationAt X4 (TangentSpace (𝓡 4)) x
    have hs : (⟨x,v⟩ : TangentBundle (𝓡 4) X4) ∈ tr.source :=
      tr.mem_source.mpr (mem_baseSet_trivializationAt _ _ x)
    rw [tr.continuousLinearEquivAt_apply' ⟨x,v⟩ hs]
    change (trivializationAt X4 (TangentSpace (𝓡 4)) x ⟨x,v⟩).2 = _
    rw [trivializationAt_model_space_apply]
    rfl
  rw [← he]
  change e (e.symm (EuclideanSpace.basisFun (Fin 4) ℝ i)) = axis i
  rw [e.apply_symm_apply, EuclideanSpace.basisFun_apply]
  rfl

private theorem cover_gram_is_metric_gram (gc : SmoothMetric (n := 4) X4) (x : X4) :
    (fun i j : Fin 4 => originalCoverMetricLinear gc x (axis i) (axis j) : Mat4) =
      CovariantSobolev.metricGram gc x := by
  ext i j
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  have h (k : Fin 4) : e.symm (axis k) = CovariantSobolev.tangentFrame (n := 4) x k := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (model_tangent_frame x k).symm
  change gc.tensor x (e.symm (axis i)) (e.symm (axis j)) =
    gc.tensor x (CovariantSobolev.tangentFrame x i) (CovariantSobolev.tangentFrame x j)
  rw [h i,h j]

/-- An actual metric isometry on tangent fibres preserves the contraction of the same bilinear tensor. -/
private theorem trace_through_cover
    {P W : Type*} [TopologicalSpace P] [ChartedSpace X4 P] [IsManifold (𝓡 4) ∞ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := 4) P) (gc : SmoothMetric (n := 4) X4)
    (p : P) (x : X4) (e : X4 ≃L[ℝ] TangentSpace (𝓡 4) p)
    (hm : ∀ u v : X4, originalCoverMetricLinear gc x u v = g.tensor p (e u) (e v))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) p) W) :
    (∑ i, ∑ j, (CovariantSobolev.metricGram g p)⁻¹ i j •
      T ![CovariantSobolev.tangentFrame p i,CovariantSobolev.tangentFrame p j]) =
      ∑ i, ∑ j, (CovariantSobolev.metricGram gc x)⁻¹ i j • T ![e (axis i),e (axis j)] := by
  classical
  let e0 := NormedSpace.fromTangentSpace (𝕜 := ℝ) x
  let L : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) p :=
    e.toContinuousLinearMap.comp e0.toContinuousLinearMap
  have hL (u v : TangentSpace (𝓡 4) x) : gc.tensor x u v = g.tensor p (L u) (L v) := by
    have h := hm (e0 u) (e0 v)
    rw [original_cover_metric_linear_value] at h
    change gc.tensor x (e0.symm (e0 u)) (e0.symm (e0 v)) =
      g.tensor p (L u) (L v) at h
    rwa [e0.symm_apply_apply, e0.symm_apply_apply] at h
  let bc := CFCMetricReadout.originalMetricONB gc x
  let f : Fin 4 → PhysicalTangent g p := fun i =>
    (PhysicalTangent.toNative g p).symm (L (PhysicalTangent.toNative gc x (bc i)))
  have hf : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change g.tensor p (L (PhysicalTangent.toNative gc x (bc i)))
      (L (PhysicalTangent.toNative gc x (bc j))) = _
    rw [← hL]
    exact orthonormal_iff_ite.mp bc.orthonormal i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank'
      (PhysicalTensorReadout.physical_finrank g p).symm).ge
  let b := OrthonormalBasis.mk hf hspan
  let bn := CFCMetricReadout.originalMetricONB g p
  let Tp := PhysicalTangent.physicalTensor g p T
  let Tc := T.compContinuousLinearMap (fun _ : Fin 2 => L)
  have hb (i : Fin 4) :
      L (CovariantSobolev.tangentFrame (n := 4) x i) = e (axis i) := by
    change e (e0 (CovariantSobolev.tangentFrame (n := 4) x i)) = _
    rw [model_tangent_frame x i]
  have hcn (i : Fin 4) : PhysicalTangent.toNative gc x (bc i) = CovariantSobolev.metricFrame gc x i := by
    rw [show bc i = (PhysicalTangent.toNative gc x).symm (CovariantSobolev.metricFrame gc x i)
      from congrFun (CFCMetricReadout.originalMetricONB_full_value gc x) i]
    exact (PhysicalTangent.toNative gc x).apply_symm_apply _
  have hnn (i : Fin 4) : PhysicalTangent.toNative g p (bn i) = CovariantSobolev.metricFrame g p i := by
    rw [show bn i = (PhysicalTangent.toNative g p).symm (CovariantSobolev.metricFrame g p i)
      from congrFun (CFCMetricReadout.originalMetricONB_full_value g p) i]
    exact (PhysicalTangent.toNative g p).apply_symm_apply _
  have hbn (i : Fin 4) : PhysicalTangent.toNative g p (b i) = L (CovariantSobolev.metricFrame gc x i) := by
    have hbi : b i = f i := congrFun (OrthonormalBasis.coe_mk hf hspan) i
    rw [hbi]
    change PhysicalTangent.toNative g p ((PhysicalTangent.toNative g p).symm
      (L (PhysicalTangent.toNative gc x (bc i)))) = _
    rw [LinearEquiv.apply_symm_apply, hcn]
  have h1 (i : Fin 4) : Tp ![bn i,bn i] =
      T ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i] := by
    change T (fun k => PhysicalTangent.toNative g p (![bn i,bn i] k)) = _
    apply congrArg T
    funext k
    fin_cases k <;> exact hnn i
  have h2 (i : Fin 4) : Tp ![b i,b i] =
      Tc ![CovariantSobolev.metricFrame gc x i,CovariantSobolev.metricFrame gc x i] := by
    change T (fun k => PhysicalTangent.toNative g p (![b i,b i] k)) =
      T (fun k => L (![CovariantSobolev.metricFrame gc x i,CovariantSobolev.metricFrame gc x i] k))
    apply congrArg T
    funext k
    fin_cases k <;> exact hbn i
  have h3 (i j : Fin 4) :
      Tc ![CovariantSobolev.tangentFrame x i,CovariantSobolev.tangentFrame x j] =
      T ![e (axis i),e (axis j)] := by
    change T (fun k => L (![CovariantSobolev.tangentFrame x i,CovariantSobolev.tangentFrame x j] k)) = _
    apply congrArg T
    funext k
    fin_cases k
    · exact hb i
    · exact hb j
  calc
    _ = ∑ i, T ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i] :=
      (actual_metric_frame_trace g p T.toMultilinearMap).symm
    _ = ∑ i, Tp ![bn i,bn i] := Finset.sum_congr rfl fun i _ => (h1 i).symm
    _ = ∑ i, Tp ![b i,b i] := bilinear_trace_independent_of_orthonormal_basis Tp.toMultilinearMap bn b
    _ = ∑ i, Tc ![CovariantSobolev.metricFrame gc x i,CovariantSobolev.metricFrame gc x i] :=
      Finset.sum_congr rfl fun i _ => h2 i
    _ = ∑ i, ∑ j, (CovariantSobolev.metricGram gc x)⁻¹ i j •
        Tc ![CovariantSobolev.tangentFrame x i,CovariantSobolev.tangentFrame x j] :=
      actual_metric_frame_trace gc x Tc.toMultilinearMap
    _ = _ := by simp only [h3]

run_cmd recordBoundary "ACTUAL_COVER_METRIC_TRACE_READY"

private def zeroCover (f : X4 → Ad) : X4 → OriginalCoverTensorSpace 0 :=
  fun x => (continuousMultilinearCurryFin0 ℝ X4 Ad).symm (f x)

private theorem zeroCover_value (f : X4 → Ad) (x : X4) (v : Fin 0 → X4) :
    zeroCover f x v = f x := rfl

section ZeroSlotSmoothness

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace

set_option backward.isDefEq.respectTransparency false in
private theorem zeroCover_smooth {U : Set X4} {f : X4 → Ad} (h : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (zeroCover f) U := by
  let L : Ad →L[ℝ] OriginalCoverTensorSpace 0 :=
    (continuousMultilinearCurryFin0 ℝ X4 Ad).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact L.contDiff.comp_contDiffOn h

end ZeroSlotSmoothness

private def weightedConnection
    (B : X4 → X4 →L[ℝ] EndAd) (w : X4 → ℝ) (x : X4) : X4 →L[ℝ] EndAd :=
  B x + ((w x)⁻¹ • fderiv ℝ w x).smulRight (ContinuousLinearMap.id ℝ Ad)

private theorem weightedConnection_value
    (B : X4 → X4 →L[ℝ] EndAd) (w : X4 → ℝ) (x v : X4) :
    weightedConnection B w x v =
      B x v + ((w x)⁻¹ * fderiv ℝ w x v) • ContinuousLinearMap.id ℝ Ad := by
  simp [weightedConnection, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private theorem diff_at_on_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X4} (hU : IsOpen U) {x : X4} (hx : x ∈ U)
    {f : X4 → F} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
  ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private theorem weightedConnection_smooth_direction
    {U : Set X4} (hU : IsOpen U) (B : X4 → X4 →L[ℝ] EndAd)
    (hB : ContDiffOn ℝ ∞ B U) (w : X4 → ℝ)
    (hw : ContDiffOn ℝ ∞ w U) (hw0 : ∀ x ∈ U, w x ≠ 0) (v : X4) :
    ContDiffOn ℝ ∞ (fun x => weightedConnection B w x v) U := by
  simp only [weightedConnection_value]
  exact (hB.clm_apply contDiffOn_const).add
    (((hw.inv hw0).mul ((hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)).smul
      contDiffOn_const)

private theorem weighted_cover_first
    {U : Set X4} (hU : IsOpen U) (B : X4 → X4 →L[ℝ] EndAd)
    (Γ : X4 → X4 →L[ℝ] X4 →L[ℝ] X4) (w : X4 → ℝ) (θ : X4 → Ad)
    (hw : ContDiffOn ℝ ∞ w U) (hθ : ContDiffOn ℝ ∞ θ U) (hw0 : ∀ x ∈ U, w x ≠ 0)
    (x : X4) (hx : x ∈ U) (v : X4) :
    originalCoverCovariantTensorStep 0 (zeroCover (fun y => w y • θ y)) B Γ x ![v] =
      w x • (fderiv ℝ θ x v + weightedConnection B w x v (θ x)) := by
  let f := fun y => w y • θ y
  let F := zeroCover f
  let z₀ : Fin 0 → X4 := 0
  have he : ![v] = Fin.cons v z₀ := by
    funext k
    fin_cases k
    rfl
  have hF := diff_at_on_open hU hx (zeroCover_smooth (hw.smul hθ))
  have hD := fderiv_continuousMultilinear_apply_const hF z₀
  have hef : (fun y => F y z₀) = f := funext fun y => zeroCover_value f y z₀
  change fderiv ℝ (fun y => F y z₀) x = _ at hD
  rw [hef] at hD
  have hv : (fderiv ℝ F x v) z₀ = fderiv ℝ f x v := by
    exact (congrArg (fun D : X4 →L[ℝ] Ad => D v) hD).symm
  change originalCoverCovariantTensorStep 0 F B Γ x ![v] = _
  rw [he, original_cover_covariant_tensor_step_value, hv, zeroCover_value]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, f, weightedConnection_value]
  rw [fderiv_fun_smul (diff_at_on_open hU hx hw) (diff_at_on_open hU hx hθ)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    ContinuousLinearMap.id_apply, smul_add, smul_smul]
  have hcancel : w x * ((w x)⁻¹ * fderiv ℝ w x v) = fderiv ℝ w x v := by
    rw [← mul_assoc, mul_inv_cancel₀ (hw0 x hx), one_mul]
  rw [hcancel]
  abel

/-- Differentiate the same first tensor and cancel the physical weight after the second step. -/
private theorem weighted_cover_second
    {U : Set X4} (hU : IsOpen U) (B : X4 → X4 →L[ℝ] EndAd)
    (Γ : X4 → X4 →L[ℝ] X4 →L[ℝ] X4)
    (hB : ContDiffOn ℝ ∞ B U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (w : X4 → ℝ) (θ : X4 → Ad)
    (hw : ContDiffOn ℝ ∞ w U) (hθ : ContDiffOn ℝ ∞ θ U) (hw0 : ∀ x ∈ U, w x ≠ 0)
    (x : X4) (hx : x ∈ U) (u v : X4) :
    (w x)⁻¹ • originalCoverCovariantTensorJetFamily 0 (zeroCover (fun y => w y • θ y)) B Γ 2 x ![u,v] =
      fderiv ℝ (fun y => fderiv ℝ θ y v) x u +
        weightedConnection B w x u (fderiv ℝ θ x v) +
        weightedConnection B w x v (fderiv ℝ θ x u) -
        fderiv ℝ θ x (Γ x u v) +
        (fderiv ℝ (fun y => weightedConnection B w y v) x u +
          (weightedConnection B w x u).comp (weightedConnection B w x v) -
          weightedConnection B w x (Γ x u v)) (θ x) := by
  let F := zeroCover (fun y => w y • θ y)
  let F₁ := originalCoverCovariantTensorStep 0 F B Γ
  let A := weightedConnection B w
  let D (t : X4) := fun y => fderiv ℝ θ y t + A y t (θ y)
  have hF₁ := original_cover_covariant_tensor_step_smooth 0 U hU F B Γ
    (zeroCover_smooth (hw.smul hθ)) hB hΓ
  have hD (t : X4) : ContDiffOn ℝ ∞ (D t) U :=
    ((hθ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).add
      ((weightedConnection_smooth_direction hU B hB w hw hw0 t).clm_apply hθ)
  have hFirst (y : X4) (hy : y ∈ U) (t : X4) : F₁ y ![t] = w y • D t y :=
    weighted_cover_first hU B Γ w θ hw hθ hw0 y hy t
  have hE : (fun y => F₁ y ![v]) =ᶠ[𝓝 x] (fun y => w y • D v y) :=
    Filter.mem_of_superset (hU.mem_nhds hx) fun y hy => hFirst y hy v
  have hEv := fderiv_continuousMultilinear_apply_const (diff_at_on_open hU hx hF₁) (![v] : Fin 1 → X4)
  have hDv : (fderiv ℝ F₁ x u) ![v] = fderiv ℝ (fun y => w y • D v y) x u := by
    have hh := congrArg (fun d : X4 →L[ℝ] Ad => d u) hEv
    rw [hE.fderiv_eq] at hh
    exact hh.symm
  have hArgs : ![u,v] = Fin.cons u (![v] : Fin 1 → X4) := by
    funext k
    fin_cases k <;> rfl
  have hUpd : Function.update (![v] : Fin 1 → X4) 0 (Γ x u (![v] (0 : Fin 1))) =
      ![Γ x u v] := by
    funext k
    fin_cases k
    simp
  have hSecond :
      (w x)⁻¹ • originalCoverCovariantTensorStep 1 F₁ B Γ x ![u,v] =
        fderiv ℝ (D v) x u + A x u (D v x) - D (Γ x u v) x := by
    rw [hArgs, original_cover_covariant_tensor_step_value, Fin.sum_univ_one, hUpd, hDv,
      hFirst x hx v, hFirst x hx (Γ x u v)]
    rw [fderiv_fun_smul (diff_at_on_open hU hx hw) (diff_at_on_open hU hx (hD v))]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      smul_add, smul_sub, smul_smul, inv_mul_cancel₀ (hw0 x hx), one_smul, A,
      weightedConnection_value, ContinuousLinearMap.id_apply]
    abel
  change (w x)⁻¹ • originalCoverCovariantTensorStep 1 F₁ B Γ x ![u,v] = _
  rw [hSecond]
  change fderiv ℝ (fun y => fderiv ℝ θ y v + A y v (θ y)) x u +
      A x u (fderiv ℝ θ x v + A x v (θ x)) -
      (fderiv ℝ θ x (Γ x u v) + A x (Γ x u v) (θ x)) = _
  have hd₁ := diff_at_on_open hU hx ((hθ.fderiv_of_isOpen hU (by simp)).clm_apply
    (contDiffOn_const (c := v)))
  have hd₂ := diff_at_on_open hU hx (weightedConnection_smooth_direction hU B hB w hw hw0 v)
  have hd₀ := diff_at_on_open hU hx hθ
  change DifferentiableAt ℝ (fun y => A y v) x at hd₂
  rw [fderiv_fun_add hd₁ (hd₂.clm_apply hd₀), fderiv_clm_apply hd₂ hd₀]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add, A]
  abel

run_cmd recordBoundary "EXACT_WEIGHTED_COVER_SECOND_JET_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    ∀ (w : Model 4 → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, w z.val = S.weight (pc z)) →
    ∃ (gc : SmoothMetric (n := 4) (Model 4))
        (B : Model 4 → Model 4 →L[ℝ] ad →L[ℝ] ad),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
          (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      let gram := fun x : Model 4 => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
      let Γ := fun (i j k : Fin 4) (x : Model 4) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      let I := ContinuousLinearMap.id ℝ ad;
      let Bφ := fun (i : Fin 4) (x : Model 4) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let lower := fun (k : Fin 4) (x : Model 4) =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
      let zero := fun x : Model 4 =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
            ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);
      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U,Matrix.PosDef (gram x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      ∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : Model 4 → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          C.fiberIsometry z (((S.weight (pc z))⁻¹) •
              scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) =
            -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z.val)) i j) •
                fderiv ℝ (fun x => fderiv ℝ θ x (dir j)) z.val (dir i)) +
            (∑ i : Fin 4, lower i z.val (fderiv ℝ θ z.val (dir i))) + zero z.val (θ z.val) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hS hWeight s C U dir pc EndA w hw hwpos hwread
  obtain ⟨B,gc,hB,hg,hFamily⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  refine ⟨gc, B, hB, hg, ?_⟩
  intro gram Γ I Bφ lower zero
  have hU : IsOpen U := C.uniformizing_open
  have hw0 (x : X4) (hx : x ∈ U) : w x ≠ 0 := (hwpos x hx).ne'
  let Γlin := originalCoverChristoffelLinear gc
  have hΓlin : ContDiffOn ℝ ∞ Γlin U := (original_cover_christoffel_linear_smooth gc).contDiffOn
  have hGram' (x : X4) : gram x = CovariantSobolev.metricGram gc x :=
    cover_gram_is_metric_gram gc x
  have hGram (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gram x i j) U := by
    exact (original_cover_metric_pairing_smooth gc (dir i) (dir j)).contDiffOn
  have hGramSmooth : ContDiffOn ℝ ∞ gram U :=
    contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hGram i)
  have hPos (x : X4) : Matrix.PosDef (gram x) := by
    rw [hGram']
    exact CFCMetricReadout.metricGram_posDef gc x
  let gramInv (x : X4) : Mat4 := @Inv.inv Mat4 Matrix.inv (gram x)
  have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gramInv x i j) U := by
    apply inverse_entry_smooth hGram
    intro x _
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hPos x).isUnit)
  have hΓ (i j k : Fin 4) : ContDiffOn ℝ ∞ (Γ i j k) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).contDiff.comp_contDiffOn
      ((hΓlin.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
  have hBφEq (i : Fin 4) : (fun x => weightedConnection B w x (dir i)) = Bφ i :=
    funext fun x => weightedConnection_value B w x (dir i)
  have hBφ (i : Fin 4) : ContDiffOn ℝ ∞ (Bφ i) U := by
    rw [← hBφEq i]
    exact weightedConnection_smooth_direction hU B hB.1 w hw hw0 (dir i)
  have hLower (k : Fin 4) : ContDiffOn ℝ ∞ (lower k) U := by
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    have hi : ContDiffOn ℝ ∞ (fun x => if j = k then Bφ i x else 0) U := by
      by_cases h : j = k
      · simpa only [h, ite_true] using hBφ i
      · simpa only [h, ite_false] using (contDiffOn_const (c := (0 : EndA)))
    have hj : ContDiffOn ℝ ∞ (fun x => if i = k then Bφ j x else 0) U := by
      by_cases h : i = k
      · simpa only [h, ite_true] using hBφ j
      · simpa only [h, ite_false] using (contDiffOn_const (c := (0 : EndA)))
    exact (hInv i j).smul ((hi.add hj).sub ((hΓ i j k).smul contDiffOn_const))
  have hZero : ContDiffOn ℝ ∞ zero U := by
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    have hsum : ContDiffOn ℝ ∞ (fun x => ∑ k, Γ i j k x • Bφ k x) U :=
      ContDiffOn.sum fun k _ => (hΓ i j k).smul (hBφ k)
    exact (hInv i j).smul
      (((((hBφ j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const).add
        ((hBφ i).clm_comp (hBφ j))).sub hsum)
  refine ⟨hGramSmooth, fun x _ => hPos x, hLower, hZero, ?_⟩
  run_tac liftM (recordBoundary "ACTUAL_COEFFICIENTS_SMOOTH_ON_FULL_AXIS")
  intro T θ hT hθ hθread z
  let x := z.val
  have hx : x ∈ U := z.property.1
  let q := pc z
  let V : ASDAdjoint.CovariantTensor E 0 := fun p => S.weight p • T p
  let hV := original_smooth_scalar_mul_tensor E J S.weight hWeight 0 T hT
  let F := zeroCover (fun y => w y • θ y)
  have hF := zeroCover_smooth (hw.smul hθ)
  have hRead (y : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → X4) :
      F y.val v = C.fiberIsometry y (V (pc y) (fun i => ASDAdjoint.coverTangent ν C.chart y (v i))) := by
    have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart y (v i)) = 0 :=
      Subsingleton.elim _ _
    change w y.val • θ y.val = _
    rw [hwread y, hθread y, he]
    exact ((C.fiberIsometry y).map_smul _ _).symm
  have hF₂ := (hFamily 0 V hV F hF hRead).2 2 z
  let H := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref V hV 2 q
  let F₂ := originalCoverCovariantTensorJetFamily 0 F B Γlin 2
  have hTangent := same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
  rw [← hS.atlasReduction.1 s] at hTangent
  obtain ⟨e, he⟩ := hTangent z
  have hMetric (u v : X4) : originalCoverMetricLinear gc x u v = g.tensor q (e u) (e v) := by
    rw [original_cover_metric_linear_value, hg z u v, he u, he v]
  have hTrace := trace_through_cover g gc q x e hMetric H
  have hScalar :
      scalarNativeDeltaCore E J g Aref Dref V q 0 =
        -(∑ i, ∑ j, (CovariantSobolev.metricGram g q)⁻¹ i j •
          H ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) := by
    change -(∑ i, ∑ j, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val V 2 q
        ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = _
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun a => (CovariantSobolev.metricGram g q)⁻¹ i j • a)
      (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref V hV 2 q) _).symm
  have hJet (i j : Fin 4) :
      F₂ x ![dir i,dir j] = C.fiberIsometry z (H ![e (dir i),e (dir j)]) := by
    have hh := hF₂ (![dir i,dir j] : Fin 2 → X4)
    have hArgs : (fun k => ASDAdjoint.coverTangent ν C.chart z (![dir i,dir j] k)) =
        (![e (dir i), e (dir j)] : Fin 2 → TangentSpace (𝓡 4) q) := by
      funext k
      fin_cases k
      · exact (he (dir i)).symm
      · exact (he (dir j)).symm
    change F₂ x ![dir i,dir j] =
      C.fiberIsometry z (H (fun k : Fin 2 => ASDAdjoint.coverTangent ν C.chart z (![dir i,dir j] k))) at hh
    rw [hArgs] at hh
    exact hh
  have hScalarCover : scalarNativeDeltaCore E J g Aref Dref V q 0 =
      -(∑ i, ∑ j, gramInv x i j • H ![e (dir i), e (dir j)]) := by
    have hh : @Inv.inv Mat4 Matrix.inv (CovariantSobolev.metricGram gc x) = gramInv x :=
      congrArg (fun M : Mat4 => @Inv.inv Mat4 Matrix.inv M) (hGram' x).symm
    refine hScalar.trans (congrArg Neg.neg (hTrace.trans ?_))
    change (∑ i, ∑ j, (@Inv.inv Mat4 Matrix.inv (CovariantSobolev.metricGram gc x)) i j •
      H ![e (dir i),e (dir j)]) = _
    rw [hh]
  have hContraction :
      C.fiberIsometry z ((S.weight q)⁻¹ • scalarNativeDeltaCore E J g Aref Dref V q 0) =
        -(∑ i, ∑ j, gramInv x i j • ((w x)⁻¹ • F₂ x ![dir i,dir j])) := by
    have hwx : w x = S.weight q := hwread z
    rw [hScalarCover, ← hwx]
    simp only [map_smul, map_neg, map_sum, smul_neg, Finset.smul_sum]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hJet i j]
    exact smul_comm _ _ _
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_TRACE_TRANSPORTED_WITH_SAME_FIBRE")
  let Q (i j : Fin 4) : EndA :=
    fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
      ∑ k : Fin 4, (Γ i j k x) • Bφ k x
  have hSecond (i j : Fin 4) :
      (w x)⁻¹ • F₂ x ![dir i,dir j] =
        fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) x (dir i) +
          Bφ i x (fderiv ℝ θ x (dir j)) + Bφ j x (fderiv ℝ θ x (dir i)) -
          (∑ k, (Γ i j k x) • fderiv ℝ θ x (dir k)) + Q i j (θ x) := by
    have heq := weighted_cover_second hU B Γlin hB.1 hΓlin w θ hw hθ hw0 x hx (dir i) (dir j)
    have hGe : Γlin x (dir i) (dir j) = ∑ k, Γ i j k x • dir k :=
      (coordinate_sum (Γlin x (dir i) (dir j))).symm
    have hd : fderiv ℝ θ x (Γlin x (dir i) (dir j)) = ∑ k, Γ i j k x • fderiv ℝ θ x (dir k) := by
      rw [hGe]
      simp only [map_sum, map_smul]
    have hb : weightedConnection B w x (Γlin x (dir i) (dir j)) = ∑ k, Γ i j k x • Bφ k x := by
      rw [hGe]
      simp only [map_sum, map_smul, weightedConnection_value]
      rfl
    have hBi := congrFun (hBφEq i) x
    have hBj := congrFun (hBφEq j) x
    rw [hd, hb, hBφEq j, hBi, hBj] at heq
    exact heq
  change C.fiberIsometry z ((S.weight q)⁻¹ • scalarNativeDeltaCore E J g Aref Dref V q 0) = _
  rw [hContraction]
  simp_rw [hSecond]
  exact collect_cover_terms (gramInv x) (fun i j k => Γ i j k x) (fun i => Bφ i x) Q
    (fun i => fderiv ℝ θ x (dir i)) (fun i j => fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) x (dir i)) (θ x)

run_cmd recordBoundary "SAME_LITERAL_FULL_COVER_COEFFICIENTS"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
