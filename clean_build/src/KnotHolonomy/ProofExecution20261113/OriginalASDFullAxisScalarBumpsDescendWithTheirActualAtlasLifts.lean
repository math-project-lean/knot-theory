import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmCoverApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisScalarBumpsDescendWithTheirActualAtlasLifts

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1199:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_337ec956cd2f_B1199_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open scoped Matrix

private def unitCartan : ASDAdjoint.AdjointModel :=
  AdjointModelIdentification.modelIdentification.val.symm FixedCone.referenceColor

private theorem unitCartan_norm : ‖unitCartan‖ = 1 :=
  (AdjointModelIdentification.modelIdentification.val.symm.norm_map _).trans
    FixedCone.referenceColor_norm

private theorem unitCartan_matrix : ASDAdjoint.modelMatrix unitCartan = H := by
  rw [← AdjointModelIdentification.modelIdentification_full_value]
  unfold unitCartan
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact SU2HilbertTrace.toMatrix_symm _

private theorem model_end_matrix_apply (T : ASDAdjoint.AdjointModel) (x : SU2Model) (i : Fin 2) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model T x i =
      ∑ j : Fin 2, ASDAdjoint.modelMatrix T i j * x j := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let A := ASDAdjoint.AdjointFiber.toEnd SU2Model T
  let ev := PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : Fin 2 => ℂ) i
  have hx : ∑ j : Fin 2, x j • b j = x := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr x
  calc
    A x i = ev (A (∑ j : Fin 2, x j • b j)) :=
      congrArg (fun y => ev (A y)) hx.symm
    _ = _ := by
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, map_smul]
      change x j * ASDAdjoint.modelMatrix T i j = _
      exact mul_comm _ _

private theorem cartan_zero_apply (x : SU2Model) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan x 0 = Complex.I * x 0 := by
  rw [model_end_matrix_apply, unitCartan_matrix]
  simp [H, Fin.sum_univ_two]

private theorem cartan_one_apply (x : SU2Model) :
    ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan x 1 = (-Complex.I) * x 1 := by
  rw [model_end_matrix_apply, unitCartan_matrix]
  simp [H, Fin.sum_univ_two]

private def deckPhase (ν ell : ℕ) (k : ℤ) : Circle :=
  ((ASDAdjoint.deckCircle ν k)^ell)⁻¹

private theorem deckPhase_neg (ν ell : ℕ) (k : ℤ) :
    deckPhase ν ell (-k) = (deckPhase ν ell k)⁻¹ := by
  have h : ASDAdjoint.deckCircle ν (-k) = (ASDAdjoint.deckCircle ν k)⁻¹ := by
    unfold ASDAdjoint.deckCircle
    rw [Int.cast_neg, mul_neg, neg_div, Circle.exp_neg]
  simp only [deckPhase, h, inv_pow]

private theorem deck_matrix (ν ell : ℕ) (k : ℤ) :
    (deckGauge ell (ASDAdjoint.deckCircle ν k) : Matrix2) =
      !![(deckPhase ν ell k : ℂ), 0; 0, (deckPhase ν ell k : ℂ)⁻¹] :=
  circleDiagonal_coe _

private theorem deck_zero_apply (ν ell : ℕ) (k : ℤ) (x : SU2Model) :
    ASDAdjoint.deckUnitaryAction ν ell k x 0 = (deckPhase ν ell k : ℂ) * x 0 := by
  change (∑ j : Fin 2, (deckGauge ell (ASDAdjoint.deckCircle ν k) : Matrix2) 0 j * x j) = _
  rw [deck_matrix]
  simp [Fin.sum_univ_two]

private theorem deck_one_apply (ν ell : ℕ) (k : ℤ) (x : SU2Model) :
    ASDAdjoint.deckUnitaryAction ν ell k x 1 = (deckPhase ν ell k : ℂ)⁻¹ * x 1 := by
  change (∑ j : Fin 2, (deckGauge ell (ASDAdjoint.deckCircle ν k) : Matrix2) 1 j * x j) = _
  rw [deck_matrix]
  simp [Fin.sum_univ_two]

private theorem unitCartan_fixed {K : Representative} {disk : ImmersedDisk K}
    {G : Completion.Geometry disk} {E : FramedSU2Bundle.{u} disk G}
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega) (k : ℤ) :
    C.isotropy k unitCartan = unitCartan := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (C.isotropy k unitCartan) =
    ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan
  apply ContinuousLinearMap.ext
  intro x
  rw [C.isotropy_actual]
  apply PiLp.ext
  intro i
  let c : ℂ := deckPhase ν C.ell k
  have hc : c ≠ 0 := Circle.coe_ne_zero _
  fin_cases i
  · change ASDAdjoint.deckUnitaryAction ν C.ell k
      (ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) x)) (0 : Fin 2) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan x (0 : Fin 2)
    simp only [deck_zero_apply, cartan_zero_apply, deckPhase_neg, Circle.coe_inv]
    change c * (Complex.I * (c⁻¹ * x 0)) = Complex.I * x 0
    calc
      _ = (c * c⁻¹) * (Complex.I * x 0) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hc, one_mul]
  · change ASDAdjoint.deckUnitaryAction ν C.ell k
      (ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan
        (ASDAdjoint.deckUnitaryAction ν C.ell (-k) x)) (1 : Fin 2) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model unitCartan x (1 : Fin 2)
    simp only [deck_one_apply, cartan_one_apply, deckPhase_neg, Circle.coe_inv, inv_inv]
    change c⁻¹ * (-Complex.I * (c * x 1)) = -Complex.I * x 1
    calc
      _ = (c⁻¹ * c) * (-Complex.I * x 1) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hc, one_mul]

run_cmd recordBoundary "ACTUAL_DIAGONAL_DECK_FIXES_UNIT_CARTAN"

private abbrev V4 := Model 4
private abbrev Color := ASDAdjoint.AdjointModel
private abbrev Tensor0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V4) Color

private def curryZeroValue : Tensor0 →L[ℝ] Color :=
  ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V4) Color (0 : Fin 0 → V4)

private theorem lifted_norm_sq_smooth {f : V4 → Tensor0} {U : Set V4}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (fun z => ‖f z (0 : Fin 0 → V4)‖ ^ 2) U := by
  have hRead : ContDiffOn ℝ ∞ (fun z => f z (0 : Fin 0 → V4)) U := by
    change ContDiffOn ℝ ∞ (curryZeroValue ∘ f) U
    exact curryZeroValue.contDiff.comp_contDiffOn hf
  exact (contDiff_norm_sq ℝ).comp_contDiffOn hRead

private theorem unit_smul_norm_sq (v : Color) (hv : ‖v‖ = 1) (c : ℝ) :
    ‖c • v‖ ^ 2 = c ^ 2 := by
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]

private def uncurryZero (v : Color) : Tensor0 := ContinuousMultilinearMap.uncurry0 ℝ V4 v

private theorem uncurryZero_bounded : IsBoundedLinearMap ℝ uncurryZero := by
  refine ⟨⟨?_, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
  · intro a b
    exact ContinuousMultilinearMap.ext (fun _ => rfl)
  · intro c a
    exact ContinuousMultilinearMap.ext (fun _ => rfl)
  · intro a
    change ‖ContinuousMultilinearMap.uncurry0 ℝ V4 a‖ ≤ 1 * ‖a‖
    simp only [ContinuousMultilinearMap.uncurry0_norm, one_mul, le_refl]

private theorem tensor_bump_smooth (v : Color) {χ : V4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (fun z => uncurryZero (χ z • v)) := by
  have hv : ContDiff ℝ ∞ (fun _ : V4 => v) := contDiff_const
  have hs : ContDiff ℝ ∞ (fun z : V4 => χ z • v) := hχ.smul hv
  have hu : ContDiff ℝ ∞ uncurryZero := uncurryZero_bounded.contDiff
  change ContDiff ℝ ∞ (uncurryZero ∘ (fun z : V4 => χ z • v))
  exact hu.comp hs

private theorem compact_tensor_bump_support (v : Color) (hv : v ≠ 0) (χ : V4 → ℝ) :
    tsupport (fun z => uncurryZero (χ z • v)) = tsupport χ := by
  apply congrArg closure
  ext z
  change (uncurryZero (χ z • v) ≠ 0) ↔ χ z ≠ 0
  constructor
  · intro h hzero
    apply h
    apply ContinuousMultilinearMap.ext
    intro w
    change χ z • v = 0
    rw [hzero, zero_smul]
  · intro h hzero
    have he := congrArg (fun a : Tensor0 => a (0 : Fin 0 → V4)) hzero
    change χ z • v = 0 at he
    exact h ((smul_eq_zero.mp he).resolve_right hv)

run_cmd recordBoundary "RANK_ZERO_NORM_AND_SUPPORT"

set_option linter.style.haveILetI false in
theorem same_original_full_axis_invariant_bump_has_its_actual_global_scalar_descendant :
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
  let ad := ASDAdjoint.AdjointModel;
  ∀ hGeom : S.GeometryConditions,
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    ∃ v : ad, ‖v‖ = 1 ∧ (∀ k : ℤ, C.isotropy k v = v) ∧
      ∀ (Q : Set V), IsCompact Q → Q ⊆ U →
      ∀ (χ : V → ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
        (∀ (k : ℤ) (z : V), χ (ASDAdjoint.deckCoordinates ν k z) = χ z) →
        let θ := fun z : V => ContinuousMultilinearMap.uncurry0 ℝ V (χ z • v);
        let T := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualOriginalCoverTensorDescend S hGeom s 0 θ;
        let φ := fun q : P => ‖T q (0 : Fin 0 → TangentSpace (𝓡 4) q)‖ ^ 2;
        let A := ASDGeometry.uniformizingMap G ν C.chart '' tsupport χ;
        IsCompact A ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ ∧ (∀ q : P, 0 ≤ φ q) ∧
        (∀ q : P, q.val ∉ A → φ q = 0) ∧
        (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          φ (ASDAdjoint.coverPoint ν C.chart z) = (χ z.val)^2) ∧
        ∀ t : Completion.Surface disk,
          let Ct := S.atlas.charts t;
          let Ut := ASDGeometry.uniformizingSource G ν Ct.chart;
          ∃ ft : V → ℝ, ContDiffOn ℝ ∞ ft Ut ∧
            (∀ z ∈ Ut, 0 ≤ ft z) ∧
            (∀ (k : ℤ) (z : V), z ∈ Ut →
              ft (ASDAdjoint.deckCoordinates ν k z) = ft z) ∧
            (∀ z : ASDAdjoint.OffAxisSource (G := G) ν Ct.chart,
              ft z.val = φ (ASDAdjoint.coverPoint ν Ct.chart z)) ∧
            (t = s → Set.EqOn ft (fun z => (χ z)^2) Ut)

:= by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  run_tac liftM (recordBoundary "ACTUAL_ADJOINT_AND_MANIFOLD_INSTANCES_TYPED")
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom s
  run_tac liftM (recordBoundary "EXACT_LOCAL_CHART_ARGUMENTS_INTRODUCED")
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let phys := ASDGeometry.uniformizingMap G ν C.chart
  let v : Color := unitCartan
  have hv : ‖v‖ = 1 := unitCartan_norm
  have hvDeck (k : ℤ) : C.isotropy k v = v := unitCartan_fixed C k
  run_tac liftM (recordBoundary "SAME_CARTAN_DIRECTION_OF_THE_SELECTED_CHART")
  refine ⟨v, hv, hvDeck, ?_⟩
  intro Q hQ hQU χ hχ hχQ hχDeck
  run_tac liftM (recordBoundary "FULL_INVARIANT_CHI_INPUT_TYPED")
  let θ : V4 → Tensor0 := fun z => uncurryZero (χ z • v)
  have hθ : ContDiff ℝ ∞ θ := tensor_bump_smooth v hχ
  run_tac liftM (recordBoundary "SAME_CHI_TENSOR_SMOOTH")
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hv
    exact zero_ne_one hv
  have hθSupp : tsupport θ = tsupport χ := compact_tensor_bump_support v hv0 χ
  have hComp : HasCompactSupport θ := by
    change IsCompact (tsupport θ)
    rw [hθSupp]
    exact hQ.of_isClosed_subset (isClosed_tsupport _) hχQ
  have hθU : tsupport θ ⊆ U := by
    rw [hθSupp]
    exact hχQ.trans hQU
  have hDeck (k : ℤ) (z : V4) (w : Fin 0 → V4) :
      θ (ASDAdjoint.deckCoordinates ν k z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (w i)) =
      C.isotropy k (θ z w) := by
    change χ (ASDAdjoint.deckCoordinates ν k z) • v = C.isotropy k (χ z • v)
    rw [hχDeck, map_smul, hvDeck]
  run_tac liftM (recordBoundary "SAME_COMPACT_TENSOR_BUMP_TYPED")
  obtain ⟨hAθ, hZeroθ, _hSmooth, hOrb, hRead⟩ :=
    OriginalASDScalarFullAxisCutoffsDescendAcrossTheActualAtlas.the_same_full_axis_equivariant_scalar_cutoff_descends_and_is_smooth_in_the_actual_atlas
      S hGeom s θ hθ hComp hθU hDeck
  run_tac liftM (recordBoundary "ACTUAL_B1148_DESCENT_AND_EVERY_ORBIFOLD_LIFT")
  let T := actualOriginalCoverTensorDescend S hGeom s 0 θ
  let φ : P → ℝ := fun q => ‖T q (0 : Fin 0 → TangentSpace (𝓡 4) q)‖ ^ 2
  let A := phys '' tsupport χ
  have hImage : phys '' tsupport θ = A := congrArg (fun W : Set V4 => phys '' W) hθSupp
  have hA : IsCompact A := hImage ▸ hAθ
  have hZero (q : P) (hq : q.val ∉ A) : φ q = 0 := by
    have h := hZeroθ q (fun hqθ => hq (hImage ▸ hqθ))
    change T q = 0 at h
    simp only [φ, h, zero_apply, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hReadSq (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) :
      φ (ASDAdjoint.coverPoint ν C.chart z) = (χ z.val) ^ 2 := by
    have hr := hRead z (0 : Fin 0 → V4)
    have hw : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → V4) i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν C.chart z)) :=
      Subsingleton.elim _ _
    rw [hw] at hr
    have hrnorm := congrArg (fun a : Color => ‖a‖ ^ 2) hr
    rw [LinearIsometryEquiv.norm_map] at hrnorm
    change φ (ASDAdjoint.coverPoint ν C.chart z) = ‖χ z.val • v‖ ^ 2 at hrnorm
    exact hrnorm.trans (unit_smul_norm_sq v hv (χ z.val))
  run_tac liftM (recordBoundary "LITERAL_SUPPORT_AND_SAME_PHYSICAL_NORM_SQUARE")
  have hχ₂ : ContDiff ℝ ∞ (fun z : V4 => (χ z) ^ 2) := hχ.pow 2
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := by
    intro q
    by_cases hq : ∃ w : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        ASDAdjoint.coverPoint ν C.chart w = q
    · obtain ⟨z, hz⟩ := hq
      obtain ⟨c, hc, hOff, _, _, hSmooth, _, hCover⟩ :=
        actual_original_cover_local_physical_chart G ν (Nat.ne_of_gt C.positive_order)
          C.chart ⟨q⟩ z
      have hqC : q ∈ c.source := by
        rw [← hz, ← hCover z hc]
        exact c.map_target hc
      have hAt := (hSmooth q hqC).contMDiffAt (c.open_source.mem_nhds hqC)
      have hSmoothSq : ContMDiff 𝓘(ℝ,V4) 𝓘(ℝ,ℝ) ∞ (fun z : V4 => (χ z) ^ 2) :=
        hχ₂.contMDiff
      apply (hSmoothSq.contMDiffAt.comp q hAt).congr_of_eventuallyEq
      filter_upwards [c.open_source.mem_nhds hqC] with y hy
      have hcy := c.map_source hy
      let w : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨c y, hOff hcy⟩
      have hp : ASDAdjoint.coverPoint ν C.chart w = y :=
        (hCover w hcy).symm.trans (c.left_inv hy)
      calc
        φ y = φ (ASDAdjoint.coverPoint ν C.chart w) := congrArg φ hp.symm
        _ = (χ (c y)) ^ 2 := hReadSq w
    · have hqA : q.val ∉ A := by
        rintro ⟨z, hz, hEq⟩
        have hOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
          refine ⟨hQU (hχQ hz), ?_⟩
          change phys z ∉ Set.range (Completion.surfaceMap disk)
          rw [hEq]
          exact q.property
        exact hq ⟨⟨z, hOff⟩, Subtype.ext hEq⟩
      have hNoA : ∀ᶠ y : P in 𝓝 q, y.val ∉ A :=
        continuous_subtype_val.continuousAt.tendsto (hA.isClosed.isOpen_compl.mem_nhds hqA)
      apply contMDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hNoA] with y hy
      exact hZero y hy
  run_tac liftM (recordBoundary "PHYSICAL_NORM_SQUARE_SMOOTH_ON_ORIGINAL_COMPLEMENT")
  refine ⟨hA, hφ, (fun q => sq_nonneg ‖T q 0‖), hZero, hReadSq, ?_⟩
  intro t
  let Ct := S.atlas.charts t
  let Ut := ASDGeometry.uniformizingSource G ν Ct.chart
  let Rt := ASDAdjoint.OffAxisSource (G := G) ν Ct.chart
  obtain ⟨f, hf, hfRead, hfDeck⟩ := hOrb t
  let ft := fun z : V4 => ‖f z (0 : Fin 0 → V4)‖ ^ 2
  have hft : ContDiffOn ℝ ∞ ft Ut := lifted_norm_sq_smooth hf
  have hftRead (z : Rt) : ft z.val = φ (ASDAdjoint.coverPoint ν Ct.chart z) := by
    have hr := hfRead z (0 : Fin 0 → V4)
    have hw : (fun i : Fin 0 => ASDAdjoint.coverTangent ν Ct.chart z ((0 : Fin 0 → V4) i)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν Ct.chart z)) :=
      Subsingleton.elim _ _
    rw [hw] at hr
    change ‖f z.val (0 : Fin 0 → V4)‖ ^ 2 = _
    rw [hr, LinearIsometryEquiv.norm_map]
  refine ⟨ft, hft, (fun z _ => sq_nonneg ‖f z 0‖), ?_, hftRead, ?_⟩
  · intro k z hz
    have he := hfDeck k z hz (0 : Fin 0 → V4)
    have hw : (fun i : Fin 0 =>
        fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z ((0 : Fin 0 → V4) i)) = (0 : Fin 0 → V4) :=
      Subsingleton.elim _ _
    rw [hw] at he
    change ‖f (ASDAdjoint.deckCoordinates ν k z) (0 : Fin 0 → V4)‖ ^ 2 = ‖f z 0‖ ^ 2
    rw [he, LinearIsometryEquiv.norm_map]
  · intro ht
    subst t
    have hEq : EqOn ft (fun z : V4 => (χ z) ^ 2) Rt :=
      fun z hz => (hftRead ⟨z, hz⟩).trans (hReadSq ⟨z, hz⟩)
    run_tac liftM (recordBoundary "ALL_LITERAL_ATLAS_SCALAR_LIFTS")
    exact hEq.of_subset_closure hft.continuousOn hχ₂.continuous.continuousOn
      (fun _ hz => hz.1) (actual_full_source_subset_closure_off_axis ν C.chart)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisScalarBumpsDescendWithTheirActualAtlasLifts
