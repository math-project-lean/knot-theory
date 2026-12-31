import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction

noncomputable section
open Filter Set MeasureTheory Function
open scoped _root_.Topology MeasureTheory NNReal ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CompatibleDataHasItsActualOrthogonalPullback
universe u


local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

section LpPullback
variable {X : Type*} [MeasurableSpace X] {m : Measure X}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def lpPullLinear (e : X ≃ᵐ X) (he : MeasurePreserving e m m) (Q : V ≃ₗᵢ[ℝ] V) :
    Lp V 3 m →ₗ[ℝ] Lp V 3 m :=
  (Q.toContinuousLinearEquiv.toContinuousLinearMap.compLpₗ 3 m).comp
    (Lp.compMeasurePreservingₗ ℝ e he)

private theorem lpPullLinear_read (e : X ≃ᵐ X) (he : MeasurePreserving e m m)
    (Q : V ≃ₗᵢ[ℝ] V) (f : Lp V 3 m) :
    (fun x => lpPullLinear e he Q f x) =ᵐ[m] fun x => Q (f (e x)) := by
  have h := Q.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLp (Lp.compMeasurePreserving e he f)
  have hk := Lp.coeFn_compMeasurePreserving f he
  filter_upwards [h, hk] with x hx hkx
  change (Q.toContinuousLinearEquiv.toContinuousLinearMap.compLp (Lp.compMeasurePreserving e he f)) x = _
  exact hx.trans (congrArg Q hkx)

private theorem lpPullLinear_inverse (e : X ≃ᵐ X) (he : MeasurePreserving e m m)
    (Q : V ≃ₗᵢ[ℝ] V) (f : Lp V 3 m) :
    lpPullLinear e.symm he.symm Q.symm (lpPullLinear e he Q f) = f := by
  apply Lp.ext
  apply (lpPullLinear_read e.symm he.symm Q.symm (lpPullLinear e he Q f)).trans
  filter_upwards [he.symm.quasiMeasurePreserving.ae_eq_comp (lpPullLinear_read e he Q f)] with x hx
  change lpPullLinear e he Q f (e.symm x) = Q (f (e (e.symm x))) at hx
  rw [hx, e.apply_symm_apply, Q.symm_apply_apply]

private def lpPull (e : X ≃ᵐ X) (he : MeasurePreserving e m m) (Q : V ≃ₗᵢ[ℝ] V) :
    Lp V 3 m ≃ₗᵢ[ℝ] Lp V 3 m where
  toLinearEquiv :=
    { lpPullLinear e he Q with
      invFun := lpPullLinear e.symm he.symm Q.symm
      left_inv := lpPullLinear_inverse e he Q
      right_inv := lpPullLinear_inverse e.symm he.symm Q.symm }
  norm_map' f := by
    change (eLpNorm (lpPullLinear e he Q f) 3 m).toReal = (eLpNorm f 3 m).toReal
    apply congrArg ENNReal.toReal
    have hf := (Lp.memLp f).aestronglyMeasurable
    have hcomp := (Lp.memLp f).comp_measurePreserving he
    calc
      _ = eLpNorm (fun x => f (e x)) 3 m :=
        eLpNorm_congr_norm_ae (Lp.memLp (lpPullLinear e he Q f)).aestronglyMeasurable
          hcomp.aestronglyMeasurable <|
          (lpPullLinear_read e he Q f).mono fun _ hx =>
            (congrArg norm hx).trans (Q.norm_map _)
      _ = _ := eLpNorm_comp_measurePreserving hf he

private theorem lpPull_read (e : X ≃ᵐ X) (he : MeasurePreserving e m m)
    (Q : V ≃ₗᵢ[ℝ] V) (f : Lp V 3 m) :
    (fun x => lpPull e he Q f x) =ᵐ[m] fun x => Q (f (e x)) := lpPullLinear_read e he Q f

private theorem lpPull_symm (e : X ≃ᵐ X) (he : MeasurePreserving e m m) (Q : V ≃ₗᵢ[ℝ] V) :
    (lpPull e he Q).symm = lpPull e.symm he.symm Q.symm := by
  apply LinearIsometryEquiv.ext
  intro f
  rfl

private theorem lpPull_integral [CompleteSpace V] (e : X ≃ᵐ X) (he : MeasurePreserving e m m)
    (Q : V ≃ₗᵢ[ℝ] V) (f : Lp V 3 m) :
    (∫ x, lpPull e he Q f x ∂m) = Q (∫ x, f x ∂m) := calc
  _ = ∫ x, Q (f (e x)) ∂m := integral_congr_ae (lpPull_read e he Q f)
  _ = Q (∫ x, f (e x) ∂m) := Q.toLinearIsometry.integral_comp_comm _
  _ = _ := congrArg Q (he.integral_comp' f)

end LpPullback

section RestrictedIsometries
variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private def prodIso (P : A ≃ₗᵢ[ℝ] A) (Q : B ≃ₗᵢ[ℝ] B) : (A × B) ≃ₗᵢ[ℝ] (A × B) where
  toLinearEquiv := LinearEquiv.prodCongr P.toLinearEquiv Q.toLinearEquiv
  norm_map' a := by
    change max ‖P a.1‖ ‖Q a.2‖ = max ‖a.1‖ ‖a.2‖
    rw [P.norm_map, Q.norm_map]

private def restrictIso (e : A ≃ₗᵢ[ℝ] A) (W : Submodule ℝ A)
    (h : ∀ x ∈ W, e x ∈ W) (hinv : ∀ x ∈ W, e.symm x ∈ W) : W ≃ₗᵢ[ℝ] W where
  toLinearEquiv :=
    { toFun x := ⟨e x.val, h _ x.property⟩
      invFun x := ⟨e.symm x.val, hinv _ x.property⟩
      left_inv x := Subtype.ext (e.symm_apply_apply x.val)
      right_inv x := Subtype.ext (e.apply_symm_apply x.val)
      map_add' x y := Subtype.ext (e.map_add x.val y.val)
      map_smul' r x := Subtype.ext (e.map_smul r x.val) }
  norm_map' x := e.norm_map x.val

end RestrictedIsometries

private theorem gapGraph_preserved {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (σ : Measure X) [SFinite σ]
    (d : X → X → ℝ) (ρ : X ≃ᵐ X) (hρ : MeasurePreserving ρ σ σ)
    (hd : ∀ x y, d (ρ x) (ρ y) = d x y) (Q : V ≃ₗᵢ[ℝ] V)
    (a : Lp V 3 σ × Lp V 3 (σ.prod σ))
    (ha : (fun q : X × X => a.2 q) =ᵐ[σ.prod σ]
      fun q => ((d q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (a.1 q.2 - a.1 q.1)) :
    (fun q : X × X => lpPull (ρ.prodCongr ρ) (hρ.prod hρ) Q a.2 q) =ᵐ[σ.prod σ]
      fun q => ((d q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ •
        (lpPull ρ hρ Q a.1 q.2 - lpPull ρ hρ Q a.1 q.1) := by
  let ρ₂ := ρ.prodCongr ρ
  have hρ₂ : MeasurePreserving ρ₂ (σ.prod σ) (σ.prod σ) := hρ.prod hρ
  have hPair := lpPull_read ρ₂ hρ₂ Q a.2
  have hFirst := lpPull_read ρ hρ Q a.1
  have hGap := hρ₂.quasiMeasurePreserving.ae_eq_comp ha
  have hL := (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae_eq_comp hFirst
  have hR := (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae_eq_comp hFirst
  filter_upwards [hPair, hGap, hL, hR] with q hp hgap hl hr
  change a.2 (ρ q.1, ρ q.2) =
    ((d (ρ q.1) (ρ q.2)) ^ (5 / 3 : ℝ))⁻¹ • (a.1 (ρ q.2) - a.1 (ρ q.1)) at hgap
  change lpPull ρ hρ Q a.1 q.1 = Q (a.1 (ρ q.1)) at hl
  change lpPull ρ hρ Q a.1 q.2 = Q (a.1 (ρ q.2)) at hr
  rw [hp, show a.2 (ρ₂ q) = _ from hgap, hd, map_smul, map_sub, hl, hr]

private abbrev E₄ := S4StereographicMetric.E4
private abbrev Sphere := ↥(Metric.sphere (0 : E₄) 1)
private abbrev μ₀ := (volume : Measure E₄).restrict (Metric.ball (0 : E₄) 1)
private abbrev σ₀ := (volume : Measure E₄).toSphere

private def rotateAmbient (R : E₄ ≃ₗᵢ[ℝ] E₄) : E₄ ≃ᵐ E₄ where
  toFun := R
  invFun := R.symm
  left_inv := R.symm_apply_apply
  right_inv := R.apply_symm_apply
  measurable_toFun := R.continuous.measurable
  measurable_invFun := R.symm.continuous.measurable

private def rotateSphereFun (R : E₄ ≃ₗᵢ[ℝ] E₄) (θ : Sphere) : Sphere :=
  ⟨R (θ : E₄), by
    change dist (R (θ : E₄)) 0 = 1
    calc
      dist (R (θ : E₄)) 0 = ‖R (θ : E₄)‖ := dist_zero_right _
      _ = ‖(θ : E₄)‖ := R.norm_map _
      _ = dist (θ : E₄) 0 := (dist_zero_right _).symm
      _ = 1 := θ.property⟩

private def rotateSphere (R : E₄ ≃ₗᵢ[ℝ] E₄) : Sphere ≃ᵐ Sphere where
  toFun := rotateSphereFun R
  invFun := rotateSphereFun R.symm
  left_inv θ := Subtype.ext (R.symm_apply_apply (θ : E₄))
  right_inv θ := Subtype.ext (R.apply_symm_apply (θ : E₄))
  measurable_toFun := (R.continuous.measurable.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (R.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk

private theorem orthogonalMeasureReads (R : E₄ ≃ₗᵢ[ℝ] E₄) :
    MeasurePreserving (rotateAmbient R) μ₀ μ₀ ∧ MeasurePreserving (rotateSphere R) σ₀ σ₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction.same_original_unit_ball_Neumann_inverse_commutes_with_the_actual_orthogonal_pullback
  exact ⟨(h R).1, (h R).2.1⟩

/-- The same compatible p=3 data carry the actual orthogonal domain and fiber action. -/
theorem the_same_unit_ball_p3_compatible_data_has_its_actual_orthogonal_pullback :
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V],
      let E4 := S4StereographicMetric.E4
      let B := Metric.ball (0 : E4) 1
      let S := ↥(Metric.sphere (0 : E4) 1)
      let μ := (volume : Measure E4).restrict B
      let σ : Measure S := (volume : Measure E4).toSphere
      letI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      let U := Lp V 3 μ
      let B₀ := Lp V 3 σ
      let B₁ := Lp V 3 (σ.prod σ)
      let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4))
      let gap := fun (h : S → V) (q : S × S) => ((dS q.1 q.2) ^ (5 / 3 : ℝ))⁻¹ • (h q.2 - h q.1)
      ∀ (Trace : Submodule ℝ (B₀ × B₁)) (defect : U × Trace →L[ℝ] V),
        (Trace : Set (B₀ × B₁)) =
          {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} →
        (∀ y : U × Trace, defect y =
          (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) →
        ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (Q : V ≃ₗᵢ[ℝ] V),
          let rS := fun θ : S => (⟨R (θ : E4), by
            change dist (R (θ : E4)) 0 = 1
            calc
              dist (R (θ : E4)) 0 = ‖R (θ : E4)‖ := dist_zero_right _
              _ = ‖(θ : E4)‖ := R.norm_map _
              _ = dist (θ : E4) 0 := (dist_zero_right _).symm
              _ = 1 := θ.property
          ⟩ : S)
          let Ya := LinearMap.ker defect.toLinearMap
          ∃ (pullBulk : U ≃ₗᵢ[ℝ] U) (pullTrace : Trace ≃ₗᵢ[ℝ] Trace) (pullData : Ya ≃ₗᵢ[ℝ] Ya),
            (∀ f : U, (fun x : E4 => pullBulk f x) =ᵐ[μ] fun x => Q (f (R x))) ∧
            (∀ h : Trace, (fun θ : S => (pullTrace h).val.1 θ) =ᵐ[σ] fun θ => Q (h.val.1 (rS θ))) ∧
            (∀ h : Trace, (fun θη : S × S => (pullTrace h).val.2 θη) =ᵐ[σ.prod σ]
              fun θη => Q (h.val.2 (rS θη.1, rS θη.2))) ∧
            (∀ y : U × Trace, defect (pullBulk y.1, pullTrace y.2) = Q (defect y)) ∧
            ∀ y : Ya, (pullData y).val = (pullBulk y.val.1, pullTrace y.val.2) := by
  intro V _ _ _ E4 B S μ σ U B₀ B₁ dS gap Trace defect hTrace hDefect R Q rS Ya
  let ρ := rotateAmbient R
  let ρS := rotateSphere R
  let ρ₂ := ρS.prodCongr ρS
  obtain ⟨hμ, hσ⟩ := orthogonalMeasureReads R
  have hσ₂ : MeasurePreserving ρ₂ (σ.prod σ) (σ.prod σ) := hσ.prod hσ
  have hDist (x y : S) : dS (ρS x) (ρS y) = dS x y := by
    change Real.arccos (inner ℝ (R (x : E4)) (R (y : E4))) =
      Real.arccos (inner ℝ (x : E4) (y : E4))
    rw [R.inner_map_map]
  have hDistInv (x y : S) : dS (ρS.symm x) (ρS.symm y) = dS x y := by
    simpa only [MeasurableEquiv.apply_symm_apply] using (hDist (ρS.symm x) (ρS.symm y)).symm
  let pullBulk : U ≃ₗᵢ[ℝ] U := lpPull ρ hμ Q
  let pullBoundary : B₀ ≃ₗᵢ[ℝ] B₀ := lpPull ρS hσ Q
  let pullPairs : B₁ ≃ₗᵢ[ℝ] B₁ := lpPull ρ₂ hσ₂ Q
  let pullFull := prodIso pullBoundary pullPairs
  have hTraceRead (h : B₀ × B₁) (hh : h ∈ Trace) :
      (fun q : S × S => h.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => h.1 θ) := by
    have hh' : h ∈ (Trace : Set (B₀ × B₁)) := hh
    rwa [hTrace] at hh'
  have hTraceForward (h : B₀ × B₁) (hh : h ∈ Trace) : pullFull h ∈ Trace := by
    change pullFull h ∈ (Trace : Set (B₀ × B₁))
    rw [hTrace]
    exact gapGraph_preserved σ dS ρS hσ hDist Q h (hTraceRead h hh)
  have hTraceBackward (h : B₀ × B₁) (hh : h ∈ Trace) : pullFull.symm h ∈ Trace := by
    change pullFull.symm h ∈ (Trace : Set (B₀ × B₁))
    rw [hTrace]
    change (fun q : S × S => pullPairs.symm h.2 q) =ᵐ[σ.prod σ]
      gap (fun θ : S => pullBoundary.symm h.1 θ)
    dsimp only [pullPairs, pullBoundary]
    rw [lpPull_symm, lpPull_symm]
    exact gapGraph_preserved σ dS ρS.symm hσ.symm hDistInv Q.symm h (hTraceRead h hh)
  let pullTrace : Trace ≃ₗᵢ[ℝ] Trace := restrictIso pullFull Trace hTraceForward hTraceBackward
  let pullAll := prodIso pullBulk pullTrace
  have hTotal (y : U × Trace) : defect (pullAll y) = Q (defect y) := by
    simp only [hDefect]
    change (∫ x : E4, lpPull ρ hμ Q y.1 x ∂μ) +
          (∫ θ : S, lpPull ρS hσ Q y.2.val.1 θ ∂σ) = _
    rw [lpPull_integral, lpPull_integral, Q.map_add]
  have hKerForward (y : U × Trace) (hy : y ∈ Ya) : pullAll y ∈ Ya := by
    change defect y = 0 at hy
    change defect (pullAll y) = 0
    rw [hTotal, hy, Q.map_zero]
  have hKerBackward (y : U × Trace) (hy : y ∈ Ya) : pullAll.symm y ∈ Ya := by
    change defect y = 0 at hy
    change defect (pullAll.symm y) = 0
    apply Q.injective
    rw [Q.map_zero, ← hTotal, pullAll.apply_symm_apply]
    exact hy
  let pullData : Ya ≃ₗᵢ[ℝ] Ya := restrictIso pullAll Ya hKerForward hKerBackward
  refine ⟨pullBulk, pullTrace, pullData, fun f => lpPull_read ρ hμ Q f,
    fun h => lpPull_read ρS hσ Q h.val.1, fun h => lpPull_read ρ₂ hσ₂ Q h.val.2, hTotal, ?_⟩
  intro y
  rfl

#print axioms the_same_unit_ball_p3_compatible_data_has_its_actual_orthogonal_pullback

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CompatibleDataHasItsActualOrthogonalPullback
