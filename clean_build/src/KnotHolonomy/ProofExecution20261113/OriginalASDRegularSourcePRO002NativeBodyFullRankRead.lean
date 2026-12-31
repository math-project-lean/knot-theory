import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmNativeOrderAndCompactCutoff
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Dots.Development.SingularAnalysis.EuclideanWeakGraph
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators LineDeriv
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
universe u v

abbrev BodyValue := EuclideanSpace ℝ (Fin 3 × Fin 4)
abbrev CoverOneTensor := ContinuousMultilinearMap ℝ
  (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel

local instance : NormedAddCommGroup CoverOneTensor :=
  ContinuousMultilinearMap.normedAddCommGroup

local instance : NormedSpace ℝ CoverOneTensor :=
  ContinuousMultilinearMap.normedSpace

private theorem color_dimension : Module.finrank ℝ ASDAdjoint.AdjointModel = 3 := by
  rw [AdjointModelIdentification.modelIdentification.val.toLinearEquiv.finrank_eq]
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq]
  simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- The same fixed adjoint color basis and all four one-form slots. -/
def colorInsertion (i : Fin 4) : ASDAdjoint.AdjointModel →L[ℝ] BodyValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (fun r : Fin 3 × Fin 4 =>
        if r.2 = i then
          (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr a
            (Fin.cast color_dimension.symm r.1)
        else 0)
      map_add' := by
        intro a b
        apply WithLp.ofLp_injective 2
        funext r
        by_cases h : r.2 = i <;> simp [h]
      map_smul' := by
        intro c a
        apply WithLp.ofLp_injective 2
        funext r
        by_cases h : r.2 = i <;> simp [h] }

def matrixColorInsertion (i : Fin 4) : FullCoverMatrix →L[ℝ] BodyValue :=
  (colorInsertion i).comp originalAdjointMatrixReturn

theorem same_matrix_return_recovers_the_original_color (i : Fin 4)
    (a : ASDAdjoint.AdjointModel) :
    matrixColorInsertion i (originalAdjointMatrixReadLinear a) = colorInsertion i a := by
  change colorInsertion i (originalAdjointMatrixReturn (originalAdjointMatrixRead a)) = _
  rw [original_adjoint_matrix_return_read]

def tensorBodyRead : CoverOneTensor →L[ℝ] BodyValue :=
  ∑ i : Fin 4, (colorInsertion i).comp
    (actualFixedTensorEvaluation 1 (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))

theorem tensorBodyRead_has_all_twelve_literal_coordinates
    (b : CoverOneTensor) (r : Fin 3 × Fin 4) :
    (tensorBodyRead b).ofLp r =
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr
        (b (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ r.2))
        (Fin.cast color_dimension.symm r.1) := by
  simp [tensorBodyRead, colorInsertion, actualFixedTensorEvaluation]

theorem same_four_matrix_values_reconstruct_the_full_one_tensor (b : CoverOneTensor) :
    (∑ i : Fin 4, matrixColorInsertion i
      (originalAdjointMatrixReadLinear
        (b (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i)))) = tensorBodyRead b := by
  simp only [same_matrix_return_recovers_the_original_color, tensorBodyRead,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  rfl

/-- The twelve actual components determine the whole rank-one tensor. -/
theorem tensorBodyRead_injective : Function.Injective tensorBodyRead := by
  intro b c h
  have haxis (i : Fin 4) :
      b (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i) =
        c (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i) := by
    apply (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr.injective
    apply WithLp.ofLp_injective 2
    funext j
    have hc := congrArg (fun x : BodyValue => x.ofLp (Fin.cast color_dimension j,i)) h
    rw [tensorBodyRead_has_all_twelve_literal_coordinates,
      tensorBodyRead_has_all_twelve_literal_coordinates] at hc
    have hj : Fin.cast color_dimension.symm (Fin.cast color_dimension j) = j := by
      apply Fin.ext
      rfl
    simpa only [hj] using hc
  have heval : (fun β : Fin 1 → Fin 4 => b (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (β a))) =
      (fun β : Fin 1 → Fin 4 => c (fun a => EuclideanSpace.basisFun (Fin 4) ℝ (β a))) := by
    funext β
    have hβ : β = fun _ => β 0 := funext fun a => congrArg β (Subsingleton.elim a 0)
    rw [hβ]
    exact haxis (β 0)
  have hr := congrArg (fullCoverTensorReconstruct 1) heval
  simpa only [full_cover_tensor_reconstruct_exact] using hr

theorem tensorBodyRead_surjective : Function.Surjective tensorBodyRead := by
  intro u
  let basis := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  let a (i : Fin 4) : ASDAdjoint.AdjointModel := basis.repr.symm
    (WithLp.toLp 2 (fun j => u.ofLp (Fin.cast color_dimension j,i)))
  let F : Model 4 →L[ℝ] ASDAdjoint.AdjointModel :=
    ∑ i : Fin 4, (ContinuousLinearMap.toSpanSingleton ℝ (a i)).comp (EuclideanSpace.proj i)
  let b : CoverOneTensor := ContinuousMultilinearMap.ofSubsingleton
    ℝ (Model 4) ASDAdjoint.AdjointModel (0 : Fin 1) F
  refine ⟨b,?_⟩
  apply WithLp.ofLp_injective 2
  funext r
  rw [tensorBodyRead_has_all_twelve_literal_coordinates]
  change basis.repr (F (EuclideanSpace.basisFun (Fin 4) ℝ r.2))
    (Fin.cast color_dimension.symm r.1) = u.ofLp r
  have hf (i : Fin 4) : F (EuclideanSpace.basisFun (Fin 4) ℝ i) = a i := by
    simp [F,EuclideanSpace.basisFun_apply,EuclideanSpace.single_apply]
  rw [hf]
  change basis.repr (basis.repr.symm _ ) (Fin.cast color_dimension.symm r.1) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hi : Fin.cast color_dimension (Fin.cast color_dimension.symm r.1) = r.1 := by
    apply Fin.ext
    rfl
  change u.ofLp (Fin.cast color_dimension (Fin.cast color_dimension.symm r.1),r.2) = u.ofLp r
  rw [hi]

/-- A bounded return of the literal twelve coordinates to the whole cover tensor.
This is a finite-dimensional fiber map, not a return to the global SourceSet. -/
def tensorBodyReturn : BodyValue →L[ℝ] CoverOneTensor :=
  LinearMap.toContinuousLinearMap tensorBodyRead.toLinearMap.leftInverse

theorem tensorBodyReturn_read (b : CoverOneTensor) : tensorBodyReturn (tensorBodyRead b) = b :=
  LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr tensorBodyRead_injective) b

theorem tensorBodyRead_return (u : BodyValue) : tensorBodyRead (tensorBodyReturn u) = u := by
  obtain ⟨b,rfl⟩ := tensorBodyRead_surjective u
  rw [tensorBodyReturn_read]

theorem same_full_tensor_norm_is_controlled_by_its_twelve_coordinates (b : CoverOneTensor) :
    ‖b‖ ≤ ‖tensorBodyReturn‖ * ‖tensorBodyRead b‖ := by
  simpa only [tensorBodyReturn_read] using tensorBodyReturn.le_opNorm (tensorBodyRead b)

private def packL2 :
    (Fin 4 → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) →L[ℝ]
      Lp BodyValue 2 (volume : Measure (Model 4)) :=
  ∑ i : Fin 4, ((matrixColorInsertion i).compLpL 2 (volume : Measure (Model 4))).comp
    (ContinuousLinearMap.proj i)

private theorem packL2_value
    (u : Fin 4 → Lp FullCoverMatrix 2 (volume : Measure (Model 4))) :
    (fun z => packL2 u z) =ᵐ[volume] fun z =>
      ∑ i : Fin 4, matrixColorInsertion i (u i z) := by
  have heq : packL2 u = ∑ i : Fin 4,
      (matrixColorInsertion i).compLpL 2 (volume : Measure (Model 4)) (u i) := by
    simp only [packL2, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
  rw [heq]
  apply (Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin 4 => (matrixColorInsertion i).compLpL 2
      (volume : Measure (Model 4)) (u i))).trans
  filter_upwards [eventuallyEq_sum (s := Finset.univ)
    fun i _ => (matrixColorInsertion i).coeFn_compLpL (u i)] with z hz
  simpa only [Finset.sum_apply] using hz

/-- The full real twelve-coordinate distribution relation used by the body graph. -/
def FullBodyWeak (J : Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4))) : Prop :=
  ∀ (i : Fin 4) (φ : SchwartzMap (Model 4) BodyValue),
    inner ℝ (D i) (φ.toLp 2 volume) =
      -inner ℝ J ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ).toLp 2 volume)

abbrev FullBodyPair := Lp BodyValue 2 (volume : Measure (Model 4)) ×
  (Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4)))

/-- The literal real twelve-coordinate weak derivative relation is a closed
linear graph.  No frame replacement or native-domain admission is used. -/
def fullBodyWeakGraph : ClosedSubmodule ℝ FullBodyPair where
  carrier := {a | FullBodyWeak a.1 a.2}
  zero_mem' := by
    intro i φ
    simp
  add_mem' := by
    intro a b ha hb i φ
    change inner ℝ (a.2 i + b.2 i) (φ.toLp 2 volume) =
      -inner ℝ (a.1 + b.1) ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ).toLp 2 volume)
    rw [inner_add_left,inner_add_left,ha i φ,hb i φ]
    simp only [neg_add]
  smul_mem' := by
    intro c a ha i φ
    change inner ℝ (c • a.2 i) (φ.toLp 2 volume) =
      -inner ℝ (c • a.1) ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ).toLp 2 volume)
    rw [real_inner_smul_left,real_inner_smul_left,ha i φ]
    ring
  isClosed' := by
    change IsClosed {a : FullBodyPair | ∀ (i : Fin 4) (φ : SchwartzMap (Model 4) BodyValue),
      inner ℝ (a.2 i) (φ.toLp 2 volume) =
        -inner ℝ a.1 ((∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ).toLp 2 volume)}
    simp only [setOf_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro φ
    exact isClosed_eq (((continuous_apply i).comp continuous_snd).inner continuous_const)
      ((continuous_fst.inner continuous_const).neg)

abbrev FullBodyH1 := fullBodyWeakGraph

def bundleFullBodyWeakRead {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (h : ∀ x, FullBodyWeak (J x) (fun i => D i x)) : X →L[ℝ] FullBodyH1 :=
  (J.prod (ContinuousLinearMap.pi D)).codRestrict fullBodyWeakGraph.toSubmodule h

theorem same_full_body_weak_read_retains_its_literal_slots
    {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (h : ∀ x, FullBodyWeak (J x) (fun i => D i x)) (x : X) :
    (bundleFullBodyWeakRead J D h x : FullBodyPair).1 = J x ∧
      ∀ i, (bundleFullBodyWeakRead J D h x : FullBodyPair).2 i = D i x :=
  ⟨rfl,fun _ => rfl⟩

/-- The full body relation gives the literal real weak pairing used by the
physical body-to-periodic graph theorem. -/
theorem same_full_body_weak_has_its_literal_physical_test_identity
    (J : Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4))) (h : FullBodyWeak J D)
    (i : Fin 4) (φ : Model 4 → BodyValue) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    (∫ z : Model 4, inner ℝ (D i z) (φ z)) =
      -(∫ z : Model 4, inner ℝ (J z)
        (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))) := by
  let sf : SchwartzMap (Model 4) BodyValue := hφc.toSchwartzMap hφ
  let dsf := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} sf
  have hleft : inner ℝ (D i) (sf.toLp 2 volume) =
      ∫ z : Model 4, inner ℝ (D i z) (φ z) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sf.coeFn_toLp 2 volume] with z hz
    exact congrArg (inner ℝ (D i z)) hz
  have hright : inner ℝ J (dsf.toLp 2 volume) =
      ∫ z : Model 4, inner ℝ (J z)
        (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [dsf.coeFn_toLp 2 volume] with z hz
    rw [hz]
    congr 1
    change fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 4) ℝ i) = _
    rw [EuclideanSpace.basisFun_apply]
  exact hleft.symm.trans ((h i sf).trans (congrArg Neg.neg hright))

private theorem full_twelve_smooth_pair_has_the_actual_weak_relation
    (f : Model 4 → BodyValue) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (J : Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4)))
    (hJ : (fun z => J z) =ᵐ[volume] f)
    (hD : ∀ i : Fin 4, (fun z => D i z) =ᵐ[volume]
      fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) :
    FullBodyWeak J D := by
  intro i φ
  let sf : SchwartzMap (Model 4) BodyValue := hfc.toSchwartzMap hf
  let dsf := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} sf
  let dφ := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ
  have hj : J = sf.toLp 2 volume := by
    apply Lp.ext
    exact hJ.trans (sf.coeFn_toLp 2 volume).symm
  have hd : D i = dsf.toLp 2 volume := by
    apply Lp.ext
    exact (hD i).trans (dsf.coeFn_toLp 2 volume).symm
  have hleft : inner ℝ (D i) (φ.toLp 2 volume) =
      ∫ z : Model 4, inner ℝ (dsf z) (φ z) := by
    rw [hd, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [dsf.coeFn_toLp 2 volume, φ.coeFn_toLp 2 volume] with z h₁ h₂
    rw [h₁,h₂]
  have hright : inner ℝ J (dφ.toLp 2 volume) =
      ∫ z : Model 4, inner ℝ (sf z) (dφ z) := by
    rw [hj, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sf.coeFn_toLp 2 volume, dφ.coeFn_toLp 2 volume] with z h₁ h₂
    rw [h₁,h₂]
  change inner ℝ (D i) (φ.toLp 2 volume) = -inner ℝ J (dφ.toLp 2 volume)
  rw [hleft,hright]
  have h := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure (Model 4))) sf φ (innerSL ℝ) (EuclideanSpace.basisFun (Fin 4) ℝ i)
  change (∫ z : Model 4, inner ℝ (sf z) (dφ z)) =
    -(∫ z : Model 4, inner ℝ (dsf z) (φ z)) at h
  linarith only [h]

private theorem full_twelve_dense_smooth_reads_have_the_actual_weak_relation
    {A : Type u} {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : A → X) (he : DenseRange e)
    (J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)))
    (hrep : ∀ a, ∃ f : Model 4 → BodyValue,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (fun z => J (e a) z) =ᵐ[volume] f ∧
        ∀ i : Fin 4, (fun z => D i (e a) z) =ᵐ[volume]
          fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (x : X) : FullBodyWeak (J x) (fun i => D i x) := by
  intro i φ
  let dφ := ∂_{EuclideanSpace.basisFun (Fin 4) ℝ i} φ
  have hc : IsClosed {x : X | inner ℝ (D i x) (φ.toLp 2 volume) =
      -inner ℝ (J x) (dφ.toLp 2 volume)} :=
    isClosed_eq ((D i).continuous.inner continuous_const)
      ((J.continuous.inner continuous_const).neg)
  have hgen : Set.range e ⊆ {x : X | inner ℝ (D i x) (φ.toLp 2 volume) =
      -inner ℝ (J x) (dφ.toLp 2 volume)} := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨f,hf,hfc,hJ,hD⟩ := hrep a
    exact full_twelve_smooth_pair_has_the_actual_weak_relation f hf hfc _ _ hJ hD i φ
  exact (hc.closure_subset_iff.mpr hgen) (he x)

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- All four native one-form slots, with all three actual adjoint colors, in one
full real twelve-coordinate body weak graph.  This is a forward read from the
same completed native source, and makes no inverse-return admission assertion. -/
theorem same_original_full_rank_body_has_its_actual_twelve_weak_reads
    (S : ASDSetup.Raw.{u} d nu omega) (k : ℕ) (hk : 1 ≤ k)
    (SX : Submodule ℝ (ASDLinearization.SourceSpace S.measure k))
    (hSX : (SX : Set (ASDLinearization.SourceSpace S.measure k)) =
      ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference S.nativeAdjoint k)
    (hGeom : S.GeometryConditions) (hP : Nonempty (ASDGeometry.Complement S.completion))
    (s : Completion.Surface d) (L : Set (Model 4)) (hL : IsCompact L)
    (hLU : L ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X] (IX : X ≃L[ℝ] SX)
    (χ : Model 4 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχL : tsupport χ ⊆ L) :
    ∃ J : X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)),
    ∃ D : Fin 4 → X →L[ℝ] Lp BodyValue 2 (volume : Measure (Model 4)),
      IsCompactOperator (J : X → Lp BodyValue 2 (volume : Measure (Model 4))) ∧
      (∀ x, FullBodyWeak (J x) (fun i => D i x)) ∧
      ((tensorBodyReturn.compLpL 2 (volume : Measure (Model 4))).comp J =
        actualOriginalSourceHigherCompactTensorRead
          S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL) ∧
      ∀ c : ASDLinearization.InputCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference S.nativeAdjoint k →₀ ℝ,
        let T := actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP 0 s c
        let θ := fun z => originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1
          T.val T.property z
        let f := fun z => χ z • tensorBodyRead (θ z)
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
        (fun z => J (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume] f ∧
        ∀ i : Fin 4,
          (fun z => D i (actualOriginalSourceCoefficientMap S k SX hSX X IX c) z) =ᵐ[volume]
            fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  classical
  let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint k
  let e := actualOriginalSourceCoefficientMap S k SX hSX X IX
  let J₀ (i : Fin 4) := actualOriginalSourceHigherCompactMatrixRead
    S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL (fun _ => i)
  let D₀ (i j : Fin 4) := actualOriginalSourceHigherCompactMatrixDerivativeRead
    S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL (fun _ => i) j
  let J := packL2.comp (ContinuousLinearMap.pi J₀)
  let D := fun j => packL2.comp (ContinuousLinearMap.pi fun i => D₀ i j)
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
  let T := actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP 0 s
  let θ := fun (c : Core →₀ ℝ) z => originalOrbifoldTensorLift
    S.bundle (S.atlas.charts s) 1 (T c).val (T c).property z
  let f := fun (c : Core →₀ ℝ) z => χ z • tensorBodyRead (θ c z)
  let fm := fun (c : Core →₀ ℝ) (i : Fin 4) z => χ z •
    originalAdjointMatrixReadLinear (θ c z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i))
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu (S.atlas.charts s).chart
  have hχc : HasCompactSupport χ := hL.of_isClosed_subset (isClosed_tsupport χ) hχL
  have hθ (c : Core →₀ ℝ) : ContDiffOn ℝ ∞ (θ c) U :=
    original_orbifold_tensor_lift_smooth S.bundle (S.atlas.charts s) 1 (T c).val (T c).property
  have hf (c : Core →₀ ℝ) : ContDiff ℝ ∞ (f c) ∧ HasCompactSupport (f c) := by
    have h := full_cover_compact_cutoff_product_smooth U hU
      (fun z => tensorBodyRead (θ c z)) (tensorBodyRead.contDiff.comp_contDiffOn (hθ c))
      χ hχ hχc (hχL.trans hLU)
    exact ⟨h.1,h.2.1⟩
  have hfm (c : Core →₀ ℝ) (i : Fin 4) : ContDiff ℝ ∞ (fm c i) := by
    let A := LinearMap.toContinuousLinearMap originalAdjointMatrixReadLinear
    have hcoord := (actualFixedTensorEvaluation 1
      (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i)).contDiff.comp_contDiffOn (hθ c)
    exact (full_cover_compact_cutoff_product_smooth U hU _
      (A.contDiff.comp_contDiffOn hcoord) χ hχ hχc (hχL.trans hLU)).1
  have hsum (c : Core →₀ ℝ) (z : Model 4) :
      (∑ i : Fin 4, matrixColorInsertion i (fm c i z)) = f c z := by
    change (∑ i : Fin 4, matrixColorInsertion i
      (χ z • originalAdjointMatrixReadLinear
        (θ c z (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ i)))) =
      χ z • tensorBodyRead (θ c z)
    simp only [map_smul, ← Finset.smul_sum]
    exact congrArg (χ z • ·) (same_four_matrix_values_reconstruct_the_full_one_tensor (θ c z))
  have hder (c : Core →₀ ℝ) (z : Model 4) :
      fderiv ℝ (f c) z = ∑ i : Fin 4,
        (matrixColorInsertion i).comp (fderiv ℝ (fm c i) z) := by
    have h := HasFDerivAt.fun_sum (fun (i : Fin 4) (_ : i ∈ Finset.univ) =>
      (matrixColorInsertion i).hasFDerivAt.comp z
        ((hfm c i).differentiable (by simp) z).hasFDerivAt)
    have heq : (fun z => ∑ i : Fin 4, matrixColorInsertion i (fm c i z)) = f c := funext (hsum c)
    simp only [Function.comp_apply] at h
    rw [heq] at h
    exact h.fderiv
  have hcomponent (c : Core →₀ ℝ) (i : Fin 4) :
      (fun z => J₀ i (e c) z) =ᵐ[volume] fm c i ∧
        ∀ j : Fin 4, (fun z => D₀ i j (e c) z) =ᵐ[volume]
          fun z => fderiv ℝ (fm c i) z (EuclideanSpace.basisFun (Fin 4) ℝ j) :=
    actual_original_source_higher_cutoff_weak_h1_read_coeff_values
      S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL (fun _ => i) c
  have hJ (c : Core →₀ ℝ) : (fun z => J (e c) z) =ᵐ[volume] f c := by
    have hp := packL2_value (fun i => J₀ i (e c))
    have ha := Filter.eventually_all.mpr (fun i => (hcomponent c i).1)
    filter_upwards [hp,ha] with z hz hzi
    change packL2 (fun i => J₀ i (e c)) z = _
    rw [hz]
    calc
      _ = ∑ i : Fin 4, matrixColorInsertion i (fm c i z) := by
        exact Finset.sum_congr rfl (fun i _ => congrArg (matrixColorInsertion i) (hzi i))
      _ = f c z := hsum c z
  have hD (c : Core →₀ ℝ) (j : Fin 4) : (fun z => D j (e c) z) =ᵐ[volume]
      fun z => fderiv ℝ (f c) z (EuclideanSpace.basisFun (Fin 4) ℝ j) := by
    have hp := packL2_value (fun i => D₀ i j (e c))
    have ha := Filter.eventually_all.mpr (fun i => (hcomponent c i).2 j)
    filter_upwards [hp,ha] with z hz hzi
    change packL2 (fun i => D₀ i j (e c)) z = _
    rw [hz,hder c z]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
    exact Finset.sum_congr rfl (fun i _ => congrArg (matrixColorInsertion i) (hzi i))
  refine ⟨J,D,?_,?_,?_,?_⟩
  · apply IsCompactOperator.clm_comp
      (actual_finite_pi_compact_operator (fun i x => J₀ i x) ?_) packL2
    intro i
    exact actual_original_source_higher_compact_matrix_read_isCompactOperator
      S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL (fun _ => i)
  · intro x
    apply full_twelve_dense_smooth_reads_have_the_actual_weak_relation e
      (actual_original_source_coefficient_denseRange S k SX hSX X IX) J D ?_ x
    intro c
    exact ⟨f c,(hf c).1,(hf c).2,hJ c,hD c⟩
  · let R := tensorBodyReturn.compLpL 2 (volume : Measure (Model 4))
    let old := actualOriginalSourceHigherCompactTensorRead
      S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL
    apply ContinuousLinearMap.ext
    intro x
    have hc : IsClosed {x : X | R (J x) = old x} :=
      isClosed_eq (R.continuous.comp J.continuous) old.continuous
    have hgen : Set.range e ⊆ {x : X | R (J x) = old x} := by
      rintro _ ⟨c,rfl⟩
      apply Lp.ext
      have ho := actual_original_source_higher_compact_tensor_read_coeff_value
        S k SX hSX hGeom hP 0 hk s L hL hLU X IX χ hχ hχL c
      filter_upwards [tensorBodyReturn.coeFn_compLpL (J (e c)),hJ c,ho] with z hz hj ho
      change R (J (e c)) z = old (e c) z
      change R (J (e c)) z = tensorBodyReturn (J (e c) z) at hz
      change old (e c) z = χ z • θ c z at ho
      rw [hz,hj,ho]
      change tensorBodyReturn (χ z • tensorBodyRead (θ c z)) = χ z • θ c z
      rw [map_smul,tensorBodyReturn_read]
    exact (hc.closure_subset_iff.mpr hgen)
      (actual_original_source_coefficient_denseRange S k SX hSX X IX x)
  · intro c
    exact ⟨(hf c).1,(hf c).2,hJ c,hD c⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
