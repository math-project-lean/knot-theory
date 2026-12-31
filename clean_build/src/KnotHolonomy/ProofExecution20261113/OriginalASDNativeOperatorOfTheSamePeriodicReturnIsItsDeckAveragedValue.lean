import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalChartNormalizesItsActualGramAndDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedScalarChartSuppliesItsActualFivePeriodicMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyHasItsExactTwoSquareCutoffDefects

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Matrix.Norms.Elementwise _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 520000
set_option maxHeartbeats 28000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeOperatorOfTheSamePeriodicReturnIsItsDeckAveragedValue

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1190:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_314bd01223aa_B1190_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev V := Model 4
private abbrev Color := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)
private abbrev Tensor := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ASDAdjoint.AdjointModel
private abbrev Slots (F : Type*) := F × ((Fin 4 → F) × (Fin 4 → Fin 4 → F))
private abbrev d (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev axis := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem axis_eq (i : Fin 4) : axis i = d i := by
  exact EuclideanSpace.basisFun_apply (Fin 4) ℝ i

private abbrev along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (w x : V) := fderiv ℝ f x w

-- These are the actual kernel declarations from the published native return.
elab "slot1190% " key:str : term => do
  let mod := "KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2".toName
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private def readD {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → F) : V →L[ℝ] F :=
  ((slot1190% "reconstruct") a).comp L.symm.toContinuousLinearMap

private theorem readD_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → F) (w : V) :
    readD L a w = ∑ i : Fin 4, (L.symm w).ofLp i • a i :=
  (slot1190% "reconstruct_apply") a (L.symm w)

private def readT {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → Fin 4 → F) : V →L[ℝ] V →L[ℝ] F :=
  readD L (fun i => readD L (a i))

private theorem readT_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : V ≃L[ℝ] V) (a : Fin 4 → Fin 4 → F) (w z : V) :
    readT L a w z = ∑ i : Fin 4, ∑ j : Fin 4,
      ((L.symm w).ofLp i * (L.symm z).ofLp j) • a i j := by
  change (readD L (fun i => readD L (a i)) w) z = _
  rw [readD_apply]
  simp only [sum_apply, smul_apply,
    readD_apply, Finset.smul_sum, smul_smul]

private def cutFirst {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) (χ : V → ℝ) (x : V)
    (a : F) (A : V →L[ℝ] F) : V →L[ℝ] G :=
  out.comp (χ x • A + (fderiv ℝ χ x).smulRight a)

private theorem cutFirst_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) (χ : V → ℝ) (x : V)
    (a : F) (A : V →L[ℝ] F) (w : V) :
    cutFirst out χ x a A w = out (χ x • A w + along χ w x • a) := rfl

private def cutSecond {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) (χ : V → ℝ) (x : V)
    (a : F) (A : V →L[ℝ] F) (B : V →L[ℝ] V →L[ℝ] F) : V →L[ℝ] V →L[ℝ] G :=
  let dc := fderiv ℝ χ x
  let ddc := fderiv ℝ (fderiv ℝ χ) x
  (ContinuousLinearMap.compL ℝ V F G out).comp
    (χ x • B + dc.smulRight A + ((ContinuousLinearMap.smulRightL ℝ V F dc).comp A) +
      ((ContinuousLinearMap.smulRightL ℝ V F).flip a).comp ddc)

private theorem cutSecond_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (out : F →L[ℝ] G) {χ : V → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (x : V) (a : F) (A : V →L[ℝ] F)
    (B : V →L[ℝ] V →L[ℝ] F) (w z : V) :
    cutSecond out χ x a A B w z =
      out (χ x • B w z + along χ w x • A z + along χ z x • A w +
        along (along χ z) w x • a) := by
  simp only [cutSecond, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.flip_apply]
  rw [(slot1190% "along_twice") hχ w z x]

run_cmd recordBoundary "LITERAL_DIRECTIONAL_AFFINE_AND_CUTOFF_FIELDS"

set_option maxHeartbeats 7000000 in
private theorem rough_cutoff_slots {H F G : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Q : Set V} (hQ : IsCompact Q)
    {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : V ≃L[ℝ] V) (out : F →L[ℝ] G)
    (read : H →L[ℝ] Lp G 2 ((volume : Measure V).restrict Q)) (y : Slots H)
    (a : V → F) (A : Fin 4 → V → F) (B : Fin 4 → Fin 4 → V → F)
    (h0 : (fun x => read y.1 x) =ᵐ[(volume : Measure V).restrict Q] out ∘ a)
    (h1 : ∀ i, (fun x => read (y.2.1 i) x) =ᵐ[(volume : Measure V).restrict Q] out ∘ A i)
    (h2 : ∀ i j, (fun x => read (y.2.2 i j) x) =ᵐ[(volume : Measure V).restrict Q] out ∘ B i j) :
    let μ := (volume : Measure V).restrict Q;
    let s := (slot1190% "cutoffSlots") hQ χ hχ ((slot1190% "composeSlots") read L y);
    (fun x => s.1 x) =ᵐ[μ] (fun x => out (χ x • a x)) ∧
    (∀ i, (fun x => s.2.1 i x) =ᵐ[μ]
      (fun x => cutFirst out χ x (a x) (readD L (fun j => A j x)) (d i))) ∧
    ∀ i j, (fun x => s.2.2 i j x) =ᵐ[μ]
      (fun x => cutSecond out χ x (a x) (readD L (fun k => A k x))
        (readT L (fun k l => B k l x)) (d i) (d j)) := by
  intro μ s
  let p := (slot1190% "projections") H
  let z := (slot1190% "composeSlots") read L y
  have z0 : (fun x => z.1 x) =ᵐ[μ] out ∘ a := h0
  have z1 (i : Fin 4) : (fun x => z.2.1 i x) =ᵐ[μ]
      fun x => out (readD L (fun j => A j x) (d i)) := by
    change (fun x => (slot1190% "reconstruct") (fun k => read.comp (p.2.1 k))
      (L.symm (d i)) y x) =ᵐ[μ] _
    rw [(slot1190% "apply_reconstruct")]
    have hh := (slot1190% "ae_lp_reconstruct") (fun k => read (y.2.1 k))
      (fun k => out ∘ A k) h1 (L.symm (d i))
    exact hh.trans (Filter.Eventually.of_forall fun x =>
      (slot1190% "reconstruct_map") out (fun k => A k x) (L.symm (d i)))
  have z2 (i j : Fin 4) : (fun x => z.2.2 i j x) =ᵐ[μ]
      fun x => out (readT L (fun k l => B k l x) (d i) (d j)) := by
    change (fun x => (slot1190% "reconstruct")
      (fun k => (slot1190% "reconstruct") (fun l => read.comp (p.2.2 k l)) (L.symm (d j)))
      (L.symm (d i)) y x) =ᵐ[μ] _
    rw [(slot1190% "apply_reconstruct")]
    simp only [(slot1190% "apply_reconstruct")]
    have hh := (slot1190% "ae_lp_reconstruct")
      (fun k => (slot1190% "reconstruct") (fun l => read (y.2.2 k l)) (L.symm (d j)))
      (fun k x => (slot1190% "reconstruct") (fun l => out (B k l x)) (L.symm (d j)))
      (fun k => (slot1190% "ae_lp_reconstruct") _ _ (h2 k) _) (L.symm (d i))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    change (slot1190% "reconstruct")
      (fun k => (slot1190% "reconstruct") (fun l => out (B k l x)) (L.symm (d j)))
      (L.symm (d i)) = out (readT L (fun k l => B k l x) (d i) (d j))
    simp only [readT_apply, (slot1190% "reconstruct_apply"), map_sum, map_smul,
      Finset.smul_sum, smul_smul]
  let m0 := fun {w : Lp G 2 μ} {f : V → G} (hf : (fun x => w x) =ᵐ[μ] f) =>
    (slot1190% "multiplyOn_read") hQ χ hχ.continuous hf
  let m1 := fun (i : Fin 4) {w : Lp G 2 μ} {f : V → G} (hf : (fun x => w x) =ᵐ[μ] f) =>
    (slot1190% "multiplyOn_read") hQ (along χ (d i)) ((slot1190% "along_smooth") hχ (d i)).continuous hf
  let m2 := fun (i j : Fin 4) {w : Lp G 2 μ} {f : V → G} (hf : (fun x => w x) =ᵐ[μ] f) =>
    (slot1190% "multiplyOn_read") hQ (along (along χ (d j)) (d i))
      ((slot1190% "along_smooth") ((slot1190% "along_smooth") hχ (d j)) (d i)).continuous hf
  refine ⟨(m0 z0).trans (Filter.Eventually.of_forall fun x => (map_smul out _ _).symm), ?_, ?_⟩
  · intro i
    have hh := (slot1190% "ae_lp_add") (m0 (z1 i)) (m1 i z0)
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [cutFirst_apply, map_add, map_smul, Function.comp_apply]
  · intro i j
    have hh := (slot1190% "ae_lp_add") ((slot1190% "ae_lp_add") (m0 (z2 i j)) (m1 i (z1 j)))
      ((slot1190% "ae_lp_add") (m1 j (z1 i)) (m2 i j z0))
    refine hh.trans (Filter.Eventually.of_forall fun x => ?_)
    simp only [cutSecond_apply out hχ, map_add, map_smul, add_assoc, Function.comp_apply]

run_cmd recordBoundary "ALL_ROUGH_AFFINE_CUTOFF_SLOTS_CHECKED"

private theorem mem_of_coe_ae {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a : Lp F 2 μ} {f : V → F} (hf : (fun x => a x) =ᵐ[μ] f) : MemLp f 2 μ :=
  (Lp.memLp a).ae_eq hf

private theorem norm_limit_of_slot_limit {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a : ℕ → Lp F 2 μ} {x : Lp F 2 μ} {f : ℕ → V → F} {g : V → F}
    (h : Tendsto a atTop (𝓝 x)) (hf : ∀ n, (fun t => a n t) =ᵐ[μ] f n)
    (hg : (fun t => x t) =ᵐ[μ] g) :
    Tendsto (fun n => eLpNorm (fun t => f n t - g t) 2 μ) atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' a x).mp h).congr' ?_
  exact Filter.Eventually.of_forall fun n => eLpNorm_congr_ae ((hf n).sub hg)

private theorem unique_measured_limit {F : Type*} [NormedAddCommGroup F] {μ : Measure V}
    {a : ℕ → Lp F 2 μ} {x : Lp F 2 μ} {f : ℕ → V → F} {g : V → F}
    (h : Tendsto a atTop (𝓝 x)) (hf : ∀ n, (fun t => a n t) =ᵐ[μ] f n)
    (hg : MemLp g 2 μ)
    (hl : Tendsto (fun n => eLpNorm (fun t => f n t - g t) 2 μ) atTop (𝓝 0)) :
    (fun t => x t) =ᵐ[μ] g := by
  have h' : Tendsto a atTop (𝓝 (hg.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm a g hg).mpr <| hl.congr'
      (Filter.Eventually.of_forall fun n =>
        (eLpNorm_congr_ae ((hf n).sub (Filter.EventuallyEq.rfl : g =ᵐ[μ] g))).symm)
  rw [tendsto_nhds_unique h h']
  exact MemLp.coeFn_toLp hg

run_cmd recordBoundary "NATIVE_LP_LIMIT_UNIQUENESS_CHECKED"

private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Deck := (V ≃ₗᵢ[ℝ] V) × (Ad ≃ₗᵢ[ℝ] Ad)

private def evalZero : Tensor →L[ℝ] Ad :=
  (continuousMultilinearCurryFin0 ℝ V Ad).toLinearIsometry.toContinuousLinearMap

private theorem evalZero_apply (v : Tensor) : evalZero v = v (0 : Fin 0 → V) := rfl

private theorem evalZero_injective : Injective evalZero :=
  (continuousMultilinearCurryFin0 ℝ V Ad).injective

private theorem evalZero_deck (g : Deck) (v : Tensor) :
    evalZero (fullCoverTensorDeckValue 0 g v) = g.2 (evalZero v) := by
  rw [evalZero_apply, full_cover_tensor_deck_value_apply, evalZero_apply]
  exact congrArg (fun w => g.2 (v w)) (Subsingleton.elim _ _)

private theorem evalZero_avg (Γ : Subgroup Deck) [Fintype Γ] (θ : V → Tensor) (x : V) :
    evalZero (fullCoverTensorDeckAverage 0 Γ θ x) =
      (Fintype.card Γ : ℝ)⁻¹ • ∑ h : Γ, h.val.2 (evalZero (θ (h.val.1.symm x))) := by
  change evalZero ((Fintype.card Γ : ℝ)⁻¹ • ∑ h : Γ,
    fullCoverTensorDeckValue 0 h.val (θ (h.val.1.symm x))) = _
  simp only [map_smul, map_sum, evalZero_deck]

private abbrev coverBody (gram : V → Mat) (lower : Fin 4 → V → Ad →L[ℝ] Ad)
    (z : V → Ad →L[ℝ] Ad) (f : V → Ad) (x : V) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat Matrix.inv (gram x)) i j •
    along (along f (d j)) (d i) x) +
  (∑ i : Fin 4, lower i x (along f (d i) x)) + z x (f x)

private abbrev normalizedBody (a : Fin 4 → Fin 4 → V → ℝ)
    (b : Fin 4 → V → Color →L[ℝ] Color) (c : V → Color →L[ℝ] Color)
    (f : V → Color) (x : V) : Color :=
  -(∑ i : Fin 4, along (along f (d i)) (d i) x) +
  (∑ i : Fin 4, ∑ j : Fin 4, a i j x • along (along f (d j)) (d i) x) +
  (∑ i : Fin 4, b i x (along f (d i) x)) + c x (f x)

private theorem normalizedBody_germ (a : Fin 4 → Fin 4 → V → ℝ)
    (b : Fin 4 → V → Color →L[ℝ] Color) (c : V → Color →L[ℝ] Color)
    {f g : V → Color} {x : V} (h : f =ᶠ[𝓝 x] g) :
    normalizedBody a b c f x = normalizedBody a b c g x := by
  have hh (j : Fin 4) : along f (d j) =ᶠ[𝓝 x] along g (d j) :=
    h.fderiv.fun_comp (fun L => L (d j))
  unfold normalizedBody along
  rw [h.fderiv_eq, h.eq_of_nhds]
  simp only [(hh _).fderiv_eq]

private def pointSlots (f : V → Ad) (x : V) : Slots Ad :=
  ⟨f x, fun i => along f (d i) x, fun i j => along (along f (d j)) (d i) x⟩

private def coverEvalAt (gram : V → Mat) (lower : Fin 4 → V → Ad →L[ℝ] Ad)
    (z : V → Ad →L[ℝ] Ad) (x : V) : Slots Ad →L[ℝ] Ad := by
  let p := (slot1190% "projections") Ad
  exact -(∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat Matrix.inv (gram x)) i j • p.2.2 i j) +
    (∑ i : Fin 4, (lower i x).comp (p.2.1 i)) + (z x).comp p.1

private theorem coverEvalAt_apply (gram : V → Mat) (lower : Fin 4 → V → Ad →L[ℝ] Ad)
    (z : V → Ad →L[ℝ] Ad) (x : V) (f : V → Ad) :
    coverEvalAt gram lower z x (pointSlots f x) = coverBody gram lower z f x := by
  simp only [coverEvalAt, add_apply, neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
  rfl

private theorem along_finite_scaled_sum {I F : Type*} [Fintype I] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : ℝ) (f : I → V → F) (hf : ∀ h, ContDiff ℝ ∞ (f h)) (v : V) :
    along (fun x => c • ∑ h, f h x) v = fun x => c • ∑ h, along (f h) v x := by
  have hSum : ContDiff ℝ ∞ (fun x => ∑ h, f h x) := ContDiff.sum (fun h _ => hf h)
  funext x
  unfold along
  rw [fderiv_fun_const_smul (hSum.differentiable (by simp) x) c,
    fderiv_fun_sum (fun h _ => (hf h).differentiable (by simp) x)]
  simp only [smul_apply, sum_apply]

private theorem pointSlots_scaled_sum {I : Type*} [Fintype I] (c : ℝ)
    (f : I → V → Ad) (hf : ∀ h, ContDiff ℝ ∞ (f h)) (x : V) :
    pointSlots (fun x => c • ∑ h, f h x) x = c • ∑ h, pointSlots (f h) x := by
  let p := (slot1190% "projections") Ad
  apply Prod.ext
  · change c • ∑ h, f h x = p.1 (c • ∑ h, pointSlots (f h) x)
    rw [map_smul, map_sum]
    rfl
  · apply Prod.ext
    · funext i
      change along (fun x => c • ∑ h, f h x) (d i) x =
        p.2.1 i (c • ∑ h, pointSlots (f h) x)
      rw [along_finite_scaled_sum c f hf, map_smul, map_sum]
      rfl
    · funext i j
      change along (along (fun x => c • ∑ h, f h x) (d j)) (d i) x =
        p.2.2 i j (c • ∑ h, pointSlots (f h) x)
      rw [along_finite_scaled_sum c f hf, along_finite_scaled_sum c (fun h => along (f h) (d j))
        (fun h => (slot1190% "along_smooth") (hf h) (d j)), map_smul, map_sum]
      rfl

private theorem coverBody_deck_average (Γ : Subgroup Deck) [Fintype Γ]
    (gram : V → Mat) (lower : Fin 4 → V → Ad →L[ℝ] Ad) (z : V → Ad →L[ℝ] Ad)
    (U : Set V)
    (hCov : ∀ (w : V → Ad), ContDiff ℝ ∞ w → ∀ (h : Γ) x, x ∈ U →
      coverBody gram lower z (fun y => h.val.2 (w (h.val.1.symm y))) x =
        h.val.2 (coverBody gram lower z w (h.val.1.symm x)))
    {θ : V → Tensor} (hθ : ContDiff ℝ ∞ θ) {x : V} (hx : x ∈ U) :
    coverBody gram lower z (evalZero ∘ fullCoverTensorDeckAverage 0 Γ θ) x =
      (Fintype.card Γ : ℝ)⁻¹ • ∑ h : Γ, h.val.2
        (coverBody gram lower z (evalZero ∘ θ) (h.val.1.symm x)) := by
  let w := evalZero ∘ θ
  have hw : ContDiff ℝ ∞ w := evalZero.contDiff.comp hθ
  let f (h : Γ) : V → Ad := fun y => h.val.2 (w (h.val.1.symm y))
  have hf (h : Γ) : ContDiff ℝ ∞ (f h) :=
    h.val.2.toContinuousLinearEquiv.contDiff.comp
      (hw.comp h.val.1.symm.toContinuousLinearEquiv.contDiff)
  have he : evalZero ∘ fullCoverTensorDeckAverage 0 Γ θ =
      fun x => (Fintype.card Γ : ℝ)⁻¹ • ∑ h : Γ, f h x :=
    funext (evalZero_avg Γ θ)
  rw [he, ← coverEvalAt_apply, pointSlots_scaled_sum _ f hf, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  exact (coverEvalAt_apply gram lower z x (f h)).trans (hCov w hw h x hx)

private theorem evalMeasured_coverBody {μ : Measure V}
    (Eval : Slots (Lp Tensor 2 μ) →L[ℝ] Lp Tensor 2 μ)
    (gram : V → Mat) (lower : Fin 4 → V → Ad →L[ℝ] Ad) (zero : V → Ad →L[ℝ] Ad)
    (hEval : ∀ y : Slots (Lp Tensor 2 μ), (fun x => evalZero (Eval y x)) =ᵐ[μ]
      (fun x => -(∑ i : Fin 4, ∑ j : Fin 4, (@Inv.inv Mat Matrix.inv (gram x)) i j •
          evalZero (y.2.2 i j x)) +
        (∑ i : Fin 4, lower i x (evalZero (y.2.1 i x))) + zero x (evalZero (y.1 x))))
    {θ : V → Tensor} (hθ : ContDiff ℝ ∞ θ) (y : Slots (Lp Tensor 2 μ))
    (hy : (slot1190% "measuredJets") μ θ y) :
    (fun x => evalZero (Eval y x)) =ᵐ[μ] coverBody gram lower zero (evalZero ∘ θ) := by
  have h1 (i : Fin 4) : along (evalZero ∘ θ) (d i) = evalZero ∘ along θ (d i) :=
    funext (fun x => (slot1190% "along_linear") hθ evalZero (d i) x)
  have h2 (i j : Fin 4) : along (along (evalZero ∘ θ) (d j)) (d i) =
      evalZero ∘ along (along θ (d j)) (d i) := by
    rw [h1]
    exact funext (fun x => (slot1190% "along_linear")
      ((slot1190% "along_smooth") hθ (d j)) evalZero (d i) x)
  refine (hEval y).trans ?_
  have ae1 : ∀ᵐ x ∂μ, ∀ i, y.2.1 i x = along θ (d i) x := ae_all_iff.mpr hy.2.1
  have ae2 : ∀ᵐ x ∂μ, ∀ i j, y.2.2 i j x = along (along θ (d j)) (d i) x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hy.2.2 i))
  filter_upwards [hy.1, ae1, ae2] with x hx0 hx1 hx2
  have h1x (i : Fin 4) : along (evalZero ∘ θ) (d i) x =
      evalZero (along θ (d i) x) := congrFun (h1 i) x
  have h2x (i j : Fin 4) : along (along (evalZero ∘ θ) (d j)) (d i) x =
      evalZero (along (along θ (d j)) (d i) x) := congrFun (h2 i j) x
  simp only [coverBody, hx0, hx1, hx2, h1x, h2x, Function.comp_apply]

run_cmd recordBoundary "EXACT_SMOOTH_PHYSICAL_EVALUATION_AND_DECK_COVARIANCE"

private abbrev Torus := UnitAddTorus (Fin 4)

private theorem lpAdd {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    {μ : Measure A} {a b : Lp F 2 μ} {f g : A → F}
    (ha : (fun x => a x) =ᵐ[μ] f) (hb : (fun x => b x) =ᵐ[μ] g) :
    (fun x => (a + b) x) =ᵐ[μ] fun x => f x + g x :=
  (Lp.coeFn_add a b).trans (ha.add hb)

private theorem lpSum {I A F : Type*} [Fintype I] [MeasurableSpace A] [NormedAddCommGroup F]
    {μ : Measure A} (a : I → Lp F 2 μ) (f : I → A → F)
    (ha : ∀ i, (fun x => a i x) =ᵐ[μ] f i) :
    (fun x => (∑ i, a i) x) =ᵐ[μ] fun x => ∑ i, f i x :=
  (Lp.coeFn_finsetSum _ a).trans <| by
    have h : ∀ᵐ x ∂μ, ∀ i, a i x = f i x := ae_all_iff.mpr ha
    filter_upwards [h] with x hx
    simp only [Finset.sum_apply, hx]

private def cutGraphMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H) :
    Slots H →L[ℝ] Slots H :=
  let p := (slot1190% "projections") H
  (slot1190% "pack")
    ⟨M.comp p.1, fun i => M.comp (p.2.1 i) + (M1 i).comp p.1,
      fun i j => M.comp (p.2.2 i j) +
        ((M1 i).comp (p.2.1 j) + (M1 j).comp (p.2.1 i) + (M2 i j).comp p.1)⟩

private def evalGraphMap {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H) :
    Slots H →L[ℝ] H := by
  let p := (slot1190% "projections") H
  exact -(∑ i : Fin 4, p.2.2 i i) + (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (p.2.2 i j)) +
    (∑ i : Fin 4, (Bu i).comp (p.2.1 i)) + Cu.comp p.1

private theorem evalGraphMap_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H)
    (y : Slots H) :
    evalGraphMap Au Bu Cu y =
      -(∑ i : Fin 4, y.2.2 i i) + (∑ i : Fin 4, ∑ j : Fin 4, Au i j (y.2.2 i j)) +
      (∑ i : Fin 4, Bu i (y.2.1 i)) + Cu y.1 := by
  simp only [evalGraphMap, add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
  rfl

private def HaarJets (μ : Measure Torus) (xp : Torus → V) (w : V → Color)
    (y : Slots (Lp Color 2 μ)) : Prop :=
  (fun z => y.1 z) =ᵐ[μ] w ∘ xp ∧
  (∀ i, (fun z => y.2.1 i z) =ᵐ[μ] along w (d i) ∘ xp) ∧
  ∀ i j, (fun z => y.2.2 i j z) =ᵐ[μ] along (along w (d j)) (d i) ∘ xp

private theorem cutoffGraph_read {μ : Measure Torus} (xp : Torus → V) (k : V → ℝ)
    (hk : ContDiff ℝ ∞ k) {w : V → Color} (hw : ContDiff ℝ ∞ w)
    (M : Lp Color 2 μ →L[ℝ] Lp Color 2 μ)
    (M1 : Fin 4 → Lp Color 2 μ →L[ℝ] Lp Color 2 μ)
    (M2 : Fin 4 → Fin 4 → Lp Color 2 μ →L[ℝ] Lp Color 2 μ)
    (hM : ∀ v, (fun z => M v z) =ᵐ[μ] fun z => k (xp z) • v z)
    (hM1 : ∀ v i, (fun z => M1 i v z) =ᵐ[μ] fun z => along k (d i) (xp z) • v z)
    (hM2 : ∀ v i j, (fun z => M2 i j v z) =ᵐ[μ]
      fun z => along (along k (d j)) (d i) (xp z) • v z)
    (y : Slots (Lp Color 2 μ)) (hy : HaarJets μ xp w y) :
    HaarJets μ xp (fun x => k x • w x) (cutGraphMap M M1 M2 y) := by
  let m0 {v : Lp Color 2 μ} {f : Torus → Color} (h : (fun z => v z) =ᵐ[μ] f) :=
    (hM v).trans (h.mono fun z hz => congrArg (fun s : Color => k (xp z) • s) hz)
  let m1 (i : Fin 4) {v : Lp Color 2 μ} {f : Torus → Color} (h : (fun z => v z) =ᵐ[μ] f) :=
    (hM1 v i).trans (h.mono fun z hz => congrArg (fun s : Color => along k (d i) (xp z) • s) hz)
  let m2 (i j : Fin 4) {v : Lp Color 2 μ} {f : Torus → Color} (h : (fun z => v z) =ᵐ[μ] f) :=
    (hM2 v i j).trans (h.mono fun z hz =>
      congrArg (fun s : Color => along (along k (d j)) (d i) (xp z) • s) hz)
  have hFirst (i : Fin 4) : along (fun x => k x • w x) (d i) =
      fun x => k x • along w (d i) x + along k (d i) x • w x :=
    funext ((slot1190% "along_mul") hk hw _)
  refine ⟨m0 hy.1, ?_, ?_⟩
  · intro i
    rw [hFirst i]
    exact lpAdd (m0 (hy.2.1 i)) (m1 i hy.1)
  · intro i j
    rw [hFirst j]
    have hl := (slot1190% "along_smooth") hw (d j)
    have hr := (slot1190% "along_smooth") hk (d j)
    have h2 (x : V) :
        along (fun t => k t • along w (d j) t + along k (d j) t • w t) (d i) x =
          (k x • along (along w (d j)) (d i) x + along k (d i) x • along w (d j) x) +
          (along k (d j) x • along w (d i) x + along (along k (d j)) (d i) x • w x) :=
      ((slot1190% "along_add") (hk.smul hl) (hr.smul hw) (d i) x).trans <|
        congrArg₂ (· + ·) ((slot1190% "along_mul") hk hl (d i) x)
          ((slot1190% "along_mul") hr hw (d i) x)
    refine (lpAdd (m0 (hy.2.2 i j)) (lpAdd (lpAdd (m1 i (hy.2.1 j)) (m1 j (hy.2.1 i)))
      (m2 i j hy.1))).trans ?_
    exact Filter.Eventually.of_forall fun z => by
      change _ = along (fun t => k t • along w (d j) t + along k (d j) t • w t) (d i) (xp z)
      rw [h2]
      simp only [Function.comp_apply, add_assoc]

private theorem normalizedGraph_read {μ : Measure Torus} (xp : Torus → V)
    (a : Fin 4 → Fin 4 → V → ℝ) (b : Fin 4 → V → Color →L[ℝ] Color)
    (c : V → Color →L[ℝ] Color)
    (Au : Fin 4 → Fin 4 → Lp Color 2 μ →L[ℝ] Lp Color 2 μ)
    (Bu : Fin 4 → Lp Color 2 μ →L[ℝ] Lp Color 2 μ) (Cu : Lp Color 2 μ →L[ℝ] Lp Color 2 μ)
    (hAu : ∀ f i j, (fun z => Au i j f z) =ᵐ[μ] fun z => a i j (xp z) • f z)
    (hBu : ∀ f i, (fun z => Bu i f z) =ᵐ[μ] fun z => b i (xp z) (f z))
    (hCu : ∀ f, (fun z => Cu f z) =ᵐ[μ] fun z => c (xp z) (f z))
    (y : Slots (Lp Color 2 μ)) (w : V → Color) (hy : HaarJets μ xp w y) :
    (fun z => evalGraphMap Au Bu Cu y z) =ᵐ[μ] normalizedBody a b c w ∘ xp := by
  have ha (i j : Fin 4) : (fun z => Au i j (y.2.2 i j) z) =ᵐ[μ]
      fun z => a i j (xp z) • along (along w (d j)) (d i) (xp z) :=
    (hAu _ i j).trans ((hy.2.2 i j).mono fun z hz => congrArg (fun s => a i j (xp z) • s) hz)
  have hb (i : Fin 4) : (fun z => Bu i (y.2.1 i) z) =ᵐ[μ]
      fun z => b i (xp z) (along w (d i) (xp z)) :=
    (hBu _ i).trans ((hy.2.1 i).mono fun z hz => congrArg (b i (xp z)) hz)
  have hc : (fun z => Cu y.1 z) =ᵐ[μ] fun z => c (xp z) (w (xp z)) :=
    (hCu _).trans (hy.1.mono fun z hz => congrArg (c (xp z)) hz)
  have hd0 := lpSum _ _ (fun i => hy.2.2 i i)
  have hd : (fun z => (-∑ i : Fin 4, y.2.2 i i) z) =ᵐ[μ]
      fun z => -(∑ i : Fin 4, along (along w (d i)) (d i) (xp z)) :=
    (Lp.coeFn_neg _).trans hd0.neg
  rw [evalGraphMap_apply]
  exact lpAdd (lpAdd (lpAdd hd (lpSum _ _ (fun i => lpSum _ _ (ha i)))) (lpSum _ _ hb)) hc

run_cmd recordBoundary "EXACT_PERIODIC_CUTOFF_AND_OPERATOR_GRAPH_JETS"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  ∀ hGeom : S.GeometryConditions,
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    ∀ (basePoint : P) (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let V := Model 4;
    let Ctor := EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension);
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let Tor := UnitAddTorus (Fin 4);
    let muT := (volume : Measure Tor);
    let H := Lp Ctor 2 muT;
    let HC := Lp ℂ 2 muT;
    let F : HilbertBasis (Fin 4 → ℤ) ℂ HC := UnitAddTorus.mFourierBasis;
    let coeff := fun k : Fin ASDDomains.coefficientDimension =>
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).compLpL 2 muT;
    let q := fun k : Fin 4 → ℤ => 1 + ∑ i : Fin 4, (k i : ℝ)^2;
    let period := 2 * Real.pi;
    let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : V);
    let physRead := fun z : Tor => (WithLp.toLp 2
      (period • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val) : V);
    let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi};
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V) ad;
    let muQ := (volume : Measure V).restrict Q;
    let LQ := Lp Cf 2 muQ;
    let Z := LQ × ((Fin 4 → LQ) × (Fin 4 → Fin 4 → LQ));
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
      ∀ (read : X →L[ℝ] Z),
        (∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ theta : V → Cf, ContDiffOn ℝ ∞ theta U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → V),
              theta z.val v = C.fiberIsometry z
                (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                  (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : V => (read x).1 z) =ᵐ[muQ] theta ∧
            (∀ i : Fin 4, (fun z : V => (read x).2.1 i z) =ᵐ[muQ]
              (fun z => fderiv ℝ theta z (dir i))) ∧
            ∀ i j : Fin 4, (fun z : V => (read x).2.2 i j z) =ᵐ[muQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ theta y (dir j)) z (dir i))) →
        ∀ (ads : Ctor ≃ₗᵢ[ℝ] ad) (x0 : V) (L : V ≃L[ℝ] V),
      let coord := fun x : V => x0 + L x;
      let back := fun x : V => L.symm (x-x0);
      let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
      0 < jac → Measure.map coord (volume : Measure V) = ENNReal.ofReal (jac⁻¹) • volume →
      Q ⊆ coord '' box →
      ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
        (∀ h : Gamma, MapsTo (h.val.1 : V → V) Q Q ∧ MeasurePreserving (h.val.1.symm : V → V)
          ((volume : Measure V).restrict Q) ((volume : Measure V).restrict Q)) →
        (∀ j : ℤ, ∃ h : Gamma,
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
          (∀ a : ad, h.val.2 a = C.isotropy j a)) →
        ∀ chi : V → ℝ, ContDiff ℝ ∞ chi → tsupport chi ⊆ Q →
        ∀ (J0 : H →L[ℝ] H) (D : Fin 4 → H →L[ℝ] H) (T : Fin 4 → Fin 4 → H →L[ℝ] H),
          (∀ (f : H) k m, F.repr (coeff k (J0 f)) m = ((q m : ℂ)⁻¹) * F.repr (coeff k f) m) →
          (∀ (f : H) k i m, F.repr (coeff k (D i f)) m =
            (Complex.I * (m i : ℂ)) * F.repr (coeff k (J0 f)) m) →
          (∀ (f : H) k i j m, F.repr (coeff k (T i j f)) m =
            (Complex.I * (m i : ℂ)) * (Complex.I * (m j : ℂ)) * F.repr (coeff k (J0 f)) m) →
          let tor := fun (x : V) (i : Fin 4) => ((x.ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle);
          let tau := tor ∘ back;
          let enc := fun (c : Ctor) => ContinuousMultilinearMap.uncurry0 ℝ V (ads c);
          let fd := fun (f : H) (x u : V) =>
            ∑ j : Fin 4, (L.symm u).ofLp j • D j f (tau x);
          let fdd := fun (f : H) (x u v : V) =>
            ∑ i : Fin 4, ∑ j : Fin 4, ((L.symm u).ofLp i * (L.symm v).ofLp j) • T i j f (tau x);
          let val0 := fun (f : H) (x : V) => enc ((chi x) • J0 f (tau x));
          let val1 := fun (f : H) (x u : V) =>
            enc ((chi x) • fd f x u + (fderiv ℝ chi x u) • J0 f (tau x));
          let val2 := fun (f : H) (x u v : V) =>
            enc ((chi x) • fdd f x u v +
              (fderiv ℝ chi x u) • fd f x v + (fderiv ℝ chi x v) • fd f x u +
              (fderiv ℝ (fun y => fderiv ℝ chi y v) x u) • J0 f (tau x));
          let avg1 := fun (f : H) (i : Fin 4) (x : V) =>
            (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
              (val1 f (h.val.1.symm x) (h.val.1.symm (dir i)));
          let avg2 := fun (f : H) (i j : Fin 4) (x : V) =>
            (Fintype.card Gamma : ℝ)⁻¹ • ∑ h : Gamma, fullCoverTensorDeckValue 0 h.val
              (val2 f (h.val.1.symm x) (h.val.1.symm (dir i)) (h.val.1.symm (dir j)));
          ∀ (Rnative : H →L[ℝ] X),
            (∀ f : H,
              (fun x : V => (read (Rnative f)).1 x) =ᵐ[muQ] fullCoverTensorDeckAverage 0 Gamma (val0 f) ∧
              (∀ i : Fin 4, (fun x : V => (read (Rnative f)).2.1 i x) =ᵐ[muQ] avg1 f i) ∧
              (∀ i j : Fin 4, (fun x : V => (read (Rnative f)).2.2 i j x) =ᵐ[muQ] avg2 f i j)) →
          let YJet := ASDDomains.JetSpace μ 0 0;
          let Ynative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 0;
          ∀ (Y : Submodule ℝ YJet), (Y : Set YJet) = Ynative →
          ∀ (readY : Y →L[ℝ] LQ) (N0 : X →L[ℝ] Y) (Eval : Z →L[ℝ] LQ),
            readY.comp N0 = Eval.comp read →
          let End := ad →L[ℝ] ad;
          let Mat := Matrix (Fin 4) (Fin 4) ℝ;
          let mi := fun (M : Mat) => @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv M;
          ∀ (gram : V → Mat) (lower : Fin 4 → V → End) (zero : V → End),
            let Pcover := fun (θ : V → ad) (x : V) =>
              -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j •
                  fderiv ℝ (fun y => fderiv ℝ θ y (dir j)) x (dir i)) +
              (∑ i : Fin 4, lower i x (fderiv ℝ θ x (dir i))) + zero x (θ x);
            let act := fun (h : Gamma) (θ : V → ad) x => h.val.2 (θ (h.val.1.symm x));
            let e0 := fun (f : LQ) (x : V) => f x (0 : Fin 0 → V);
            (∀ v : Z, (fun x => e0 (Eval v) x) =ᵐ[muQ]
              (fun x => -(∑ i : Fin 4, ∑ j : Fin 4, mi (gram x) i j • e0 (v.2.2 i j) x) +
                (∑ i : Fin 4, lower i x (e0 (v.2.1 i) x)) + zero x (e0 v.1 x))) →
            (∀ (θ : V → ad), ContDiff ℝ ∞ θ → ∀ (h : Gamma) x, x ∈ U →
              Pcover (act h θ) x = act h (Pcover θ) x) →
          ∀ (a : Fin 4 → Fin 4 → V → ℝ)
            (b : Fin 4 → V → (Ctor →L[ℝ] Ctor)) (c : V → Ctor →L[ℝ] Ctor),
            let Pnormalized := fun (v : V → Ctor) x =>
              -(∑ i : Fin 4, fderiv ℝ (fun y => fderiv ℝ v y (dir i)) x (dir i)) +
              (∑ i : Fin 4, ∑ j : Fin 4, a i j x • fderiv ℝ (fun y => fderiv ℝ v y (dir j)) x (dir i)) +
              (∑ i : Fin 4, b i x (fderiv ℝ v x (dir i))) + c x (v x);
            (∀ (θ : V → ad), ContDiff ℝ ∞ θ → ∀ x : V, coord x ∈ Q →
              ads (Pnormalized (ads.symm ∘ θ ∘ coord) x) = Pcover θ (coord x)) →
          ∀ (Au : Fin 4 → Fin 4 → H →L[ℝ] H) (Bu : Fin 4 → H →L[ℝ] H) (Cu : H →L[ℝ] H),
            (∀ (f : H) i j, (fun z : Tor => Au i j f z) =ᵐ[muT] fun z => a i j (physRead z) • f z) →
            (∀ (f : H) i, (fun z : Tor => Bu i f z) =ᵐ[muT] fun z => b i (physRead z) (f z)) →
            (∀ f : H, (fun z : Tor => Cu f z) =ᵐ[muT] fun z => c (physRead z) (f z)) →
            let Pper := -(∑ i : Fin 4, T i i) +
              (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
              (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0;
          ∀ (χper : V → ℝ), ContDiff ℝ ∞ χper →
            (∀ k x, χper (x + lattice k) = χper x) →
            (∀ x : V, coord x ∈ Q → χper =ᶠ[𝓝 x] chi ∘ coord) →
          ∀ (M : H →L[ℝ] H) (M1 : Fin 4 → H →L[ℝ] H) (M2 : Fin 4 → Fin 4 → H →L[ℝ] H)
            (Scut : H →L[ℝ] H),
            (∀ f : H, (fun z : Tor => M f z) =ᵐ[muT] fun z => χper (physRead z) • f z) →
            (∀ (f : H) i, (fun z : Tor => M1 i f z) =ᵐ[muT]
              fun z => fderiv ℝ χper (physRead z) (dir i) • f z) →
            (∀ (f : H) i j, (fun z : Tor => M2 i j f z) =ᵐ[muT]
              fun z => fderiv ℝ (fun y => fderiv ℝ χper y (dir j)) (physRead z) (dir i) • f z) →
            J0.comp Scut = M.comp J0 →
            (∀ i, (D i).comp Scut = M.comp (D i) + (M1 i).comp J0) →
            (∀ i j, (T i j).comp Scut = M.comp (T i j) +
              ((M1 i).comp (D j) + (M1 j).comp (D i) + (M2 i j).comp J0)) →
            ∀ f : H,
              (fun x : V => readY (N0 (Rnative f)) x) =ᵐ[muQ]
                fullCoverTensorDeckAverage 0 Gamma (fun x : V => enc (Pper (Scut f) (tau x)))

run_cmd recordBoundary "ORIGINAL_LITERAL_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
/-- Evaluate the native scalar operator on the given return using its actual
physical chart, its same periodic cutoff products and its finite deck average. -/
theorem same_native_operator_after_the_literal_periodic_return_is_its_deck_averaged_cut_value :
    literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  dsimp only
  intro hGeom hAdj hTan s basePoint Q hQ hQU X hX read hCoreRead ads x0 L hjac hvol hBox
    Gamma instGamma hDeck hDeckExact χ hχ hχQ J0 D T hJ hD hT Rnative hRread
    Y hY readY N0 Eval hReadEval gram lower zero hEval hCov aCoef bCoef cCoef hNorm
    Au Bu Cu hAu hBu hCu χper hχper hPer hGerm M M1 M2 Scut hM hM1 hM2 hCut0 hCut1 hCut2 f
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let μQ := (volume : Measure V).restrict Q
  let Tor := UnitAddTorus (Fin 4)
  let μT := (volume : Measure Tor)
  let H := Lp Color 2 μT
  let Local := Slots (Lp Tensor 2 μQ)
  let xPhys (z : Tor) : V := WithLp.toLp 2 ((2 * Real.pi) •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let coord (x : V) : V := x0 + L x
  let back (x : V) : V := L.symm (x-x0)
  let chart := coord ∘ xPhys
  let tau (x : V) : Tor := fun i => ((back x).ofLp i / (2 * Real.pi) : ℝ)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹
  obtain ⟨R0, hRimage, hRAp⟩ :=
    OriginalASDScalarBodyFourierInverseReturnsToItsActualPhysicalH2.the_same_physical_Haar_inverse_has_a_literal_bounded_original_full_axis_H2_return
      S hGeom hAdj hTan s Q hQ hQU ads x0 L hjac hvol hBox Gamma hDeck hDeckExact χ hχ hχQ J0 D T hJ hD hT
  obtain ⟨vseq,V0,V1,V2,core,hv,h0,h1,h2,t0,t1,t2,hCoreValue,hCoreTendsto⟩ := hRAp f
  run_tac liftM (recordBoundary "ACTUAL_B1168_SAME_PERIODIC_APPROXIMANTS_SELECTED")
  obtain ⟨hEmb, hMP, hLeft, hRight, readColor0, _, hRead, _, _, _, _, _⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      Color x0 L hjac hvol Q hQ hBox
  have hEmb' : MeasurableEmbedding chart := hEmb
  have hMP' : MeasurePreserving chart (μT.restrict (chart ⁻¹' Q))
      (ENNReal.ofReal mass • μQ) := hMP
  have hLeft' (z : Tor) : tau (chart z) = z := hLeft z
  have hm : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hjac)
  have hBack (x : V) (hx : x ∈ Q) : xPhys (tau x) = back x := by
    have he : x0 + L (xPhys (tau x)) = x := hRight x hx
    have hEq := congrArg (fun y : V => L.symm (y - x0)) he
    simpa only [add_sub_cancel_left, L.symm_apply_apply, back] using hEq
  let out : Color →L[ℝ] Tensor := (slot1190% "encodeTensor") ads
  let readColor : H →L[ℝ] Lp Color 2 μQ := readColor0
  letI : NormedAddCommGroup Color := inferInstance
  letI : NormedSpace ℝ Color := inferInstance
  letI : NormedAddCommGroup Tensor := inferInstance
  letI : NormedSpace ℝ Tensor := inferInstance
  letI : NormedAddCommGroup H := inferInstance
  letI : NormedSpace ℝ H := inferInstance
  let readTensor : H →L[ℝ] Lp Tensor 2 μQ := (slot1190% "mapMeasured") μQ out readColor
  have encEq (a : Color) : out a = ContinuousMultilinearMap.uncurry0 ℝ V (ads a) := rfl
  have hTensorRaw (a : H) : (fun x => readTensor a x) =ᵐ[μQ] fun x => out (a (tau x)) :=
    (slot1190% "mapMeasured_ae") μQ out readColor a (hRead a)
  have hTensor (a : H) (w : V → Color)
      (ha : (fun z : Tor => a z) =ᵐ[μT] fun z => w (xPhys z)) :
      (fun x => readTensor a x) =ᵐ[μQ] out ∘ w ∘ (slot1190% "affineBack") L x0 := by
    have hx := (slot1190% "exactAffineCoe") hm hEmb' hMP' hLeft' ha
    have hy : (fun x => readColor a x) =ᵐ[μQ] fun x => w (xPhys (tau x)) := (hRead a).trans hx
    have hz : (fun x => readColor a x) =ᵐ[μQ] w ∘ back := by
      refine hy.trans ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hQx
      exact congrArg w (hBack x hQx)
    exact (slot1190% "mapMeasured_ae") μQ out readColor a hz
  run_tac liftM (recordBoundary "ACTUAL_HAAR_READ_OF_SAME_VALUES_AND_EXACT_BACK_POINT")
  let prep : Slots H →L[ℝ] Local :=
    ((slot1190% "cutoffSlots") hQ χ hχ).comp ((slot1190% "composeSlots") readTensor L)
  let cut (w : V → Color) : V → Tensor := fun x => χ x • out (w (back x))
  let theta (n : ℕ) : V → Tensor := fullCoverTensorDeckAverage 0 Gamma (cut (vseq n))
  let y (n : ℕ) : Slots H := ⟨V0 n, fun i => V1 i n, fun i j => V2 i j n⟩
  let zf : Slots H := ⟨J0 f, fun i => D i f, fun i j => T i j f⟩
  have ht : Tendsto y atTop (𝓝 zf) := (slot1190% "measureSlotTendsto") t0 t1 t2
  have hPreTendsto : Tendsto (fun n => prep (y n)) atTop (𝓝 (prep zf)) :=
    (prep.continuous.tendsto zf).comp ht
  have hSmoothCut (n : ℕ) : ContDiff ℝ ∞ (cut (vseq n)) :=
    hχ.smul (out.contDiff.comp ((hv n).1.comp ((slot1190% "affineBack_smooth") L x0)))
  have hSuppCut (n : ℕ) : tsupport (cut (vseq n)) ⊆ Q :=
    (slot1190% "support_cutoff") hQ hχQ (out ∘ vseq n ∘ back)
  have hPre (n : ℕ) :
      (slot1190% "measuredJets") μQ (cut (vseq n)) (prep (y n)) := by
    have hSmooth : ContDiff ℝ ∞ (out ∘ vseq n ∘ (slot1190% "affineBack") L x0) :=
      out.contDiff.comp ((hv n).1.comp ((slot1190% "affineBack_smooth") L x0))
    have ha := (slot1190% "composeSlots_read") readTensor L x0 out (hv n).1 (y n)
      (hTensor _ _ (h0 n)) (fun i => hTensor _ _ (h1 i n))
      (fun i j => hTensor _ _ (h2 i j n))
    exact (slot1190% "cutoffSlots_read") hQ hχ hSmooth ha
  let a (x : V) : Color := J0 f (tau x)
  let A (i : Fin 4) (x : V) : Color := D i f (tau x)
  let B (i j : Fin 4) (x : V) : Color := T i j f (tau x)
  let fv (x : V) : Tensor := out (χ x • a x)
  let fA (x : V) : V →L[ℝ] Tensor := cutFirst out χ x (a x) (readD L (fun j => A j x))
  let fB (x : V) : V →L[ℝ] V →L[ℝ] Tensor :=
    cutSecond out χ x (a x) (readD L (fun j => A j x)) (readT L (fun i j => B i j x))
  have hz := rough_cutoff_slots hQ hχ L out readTensor zf a A B (hTensorRaw _)
    (fun _ => hTensorRaw _) (fun _ _ => hTensorRaw _)
  have hz0 : (fun x => (prep zf).1 x) =ᵐ[μQ] fv := hz.1
  have hz1 (i : Fin 4) : (fun x => (prep zf).2.1 i x) =ᵐ[μQ] (fun x => fA x (d i)) := hz.2.1 i
  have hz2 (i j : Fin 4) : (fun x => (prep zf).2.2 i j x) =ᵐ[μQ] (fun x => fB x (d i) (d j)) := hz.2.2 i j
  have p0 : Continuous (fun w : Local => w.1) := continuous_fst
  have p1 (i : Fin 4) : Continuous (fun w : Local => w.2.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have p2 (i j : Fin 4) : Continuous (fun w : Local => w.2.2 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
  have hpre0 := norm_limit_of_slot_limit ((p0.tendsto _).comp hPreTendsto)
    (fun n => (hPre n).1) hz0
  have hpre1 (i : Fin 4) := norm_limit_of_slot_limit (((p1 i).tendsto _).comp hPreTendsto)
    (fun n => (hPre n).2.1 i) (hz1 i)
  have hpre2 (i j : Fin 4) := norm_limit_of_slot_limit (((p2 i j).tendsto _).comp hPreTendsto)
    (fun n => (hPre n).2.2 i j) (hz2 i j)
  have hCutMem (n : ℕ) : ContDiff ℝ ∞ (cut (vseq n)) ∧ tsupport (cut (vseq n)) ⊆ Q ∧
      MemLp (cut (vseq n)) 2 μQ ∧ (∀ i, MemLp (along (cut (vseq n)) (axis i)) 2 μQ) ∧
      ∀ i j, MemLp (along (along (cut (vseq n)) (axis j)) (axis i)) 2 μQ := by
    simp only [axis_eq]
    exact ⟨hSmoothCut n, hSuppCut n, mem_of_coe_ae (hPre n).1,
      fun i => mem_of_coe_ae ((hPre n).2.1 i),
      fun i j => mem_of_coe_ae ((hPre n).2.2 i j)⟩
  run_tac liftM (recordBoundary "SAME_PRE_AVERAGE_21_MEASURED_JETS_CONVERGE")
  have hAvg :=
    OriginalASDScalarFullAxisDeckAveragingPreservesAllThreeMeasuredJets.the_same_finite_full_axis_average_preserves_value_and_both_derivative_limits
      Gamma μQ (fun g => (hDeck g).2) Q hQ (fun g => (hDeck g).1)
      (fun n => cut (vseq n)) fv fA fB hCutMem (mem_of_coe_ae hz0)
      (fun i => by simpa only [axis_eq] using mem_of_coe_ae (hz1 i))
      (fun i j => by simpa only [axis_eq] using mem_of_coe_ae (hz2 i j))
      hpre0 (fun i => by simpa only [axis_eq] using hpre1 i)
      (fun i j => by simpa only [axis_eq] using hpre2 i j)
  let avg := (slot1190% "averageSlots") μQ Gamma (fun h => (hDeck h).2)
  let avSeq (n : ℕ) : Local := avg (prep (y n))
  let avLim : Local := avg (prep zf)
  have havt : Tendsto avSeq atTop (𝓝 avLim) := (avg.continuous.tendsto _).comp hPreTendsto
  have havGood (n : ℕ) := (slot1190% "averageSlots_smooth_read") hQ Gamma (fun g => (hDeck g).1)
    (fun g => (hDeck g).2) (hSmoothCut n) (hSuppCut n) (hPre n)
  have havRep (n : ℕ) : (slot1190% "measuredJets") μQ (theta n) (avSeq n) := (havGood n).2.2
  have hEq0 := unique_measured_limit ((p0.tendsto _).comp havt)
    (fun n => (havRep n).1) hAvg.2.1 hAvg.2.2.2.2.1
  have hEq1 (i : Fin 4) := unique_measured_limit (((p1 i).tendsto _).comp havt)
    (fun n => (havRep n).2.1 i)
    (by simpa only [axis_eq] using hAvg.2.2.1 i)
    (by simpa only [axis_eq] using hAvg.2.2.2.2.2.1 i)
  have hEq2 (i j : Fin 4) := unique_measured_limit (((p2 i j).tendsto _).comp havt)
    (fun n => (havRep n).2.2 i j)
    (by simpa only [axis_eq] using hAvg.2.2.2.1 i j)
    (by simpa only [axis_eq] using hAvg.2.2.2.2.2.2 i j)
  have havExact : avLim = read (Rnative f) := by
    apply Prod.ext
    · exact Lp.ext (hEq0.trans (hRread f).1.symm)
    · apply Prod.ext
      · funext i
        apply Lp.ext
        refine Filter.EventuallyEq.trans ?_ ((hRread f).2.1 i).symm
        simpa only [axis_eq, fA, cutFirst_apply, readD_apply, encEq, a, A,
          d, along, tau, back, Function.comp_apply] using hEq1 i
      · funext i j
        apply Lp.ext
        refine Filter.EventuallyEq.trans ?_ ((hRread f).2.2 i j).symm
        simpa only [axis_eq, fB, cutSecond_apply out hχ, readD_apply, readT_apply, encEq,
          a, A, B, d, along, tau, back, Function.comp_apply] using hEq2 i j
  run_tac liftM (recordBoundary "SAME_B1181_NATIVE_READ_IDENTIFIED_IN_ALL_21_SLOTS")
  let graph := (evalGraphMap Au Bu Cu).comp (cutGraphMap M M1 M2)
  let Pper : H →L[ℝ] H := -(∑ i : Fin 4, T i i) +
    (∑ i : Fin 4, ∑ j : Fin 4, (Au i j).comp (T i j)) +
    (∑ i : Fin 4, (Bu i).comp (D i)) + Cu.comp J0
  have hCutAtZf : cutGraphMap M M1 M2 zf =
      (⟨J0 (Scut f), fun i => D i (Scut f), fun i j => T i j (Scut f)⟩ : Slots H) := by
    apply Prod.ext
    · exact (DFunLike.congr_fun hCut0 f).symm
    · apply Prod.ext
      · funext i
        exact (DFunLike.congr_fun (hCut1 i) f).symm
      · funext i j
        exact (DFunLike.congr_fun (hCut2 i j) f).symm
  have hGraph : graph zf = Pper (Scut f) := by
    simp only [graph, ContinuousLinearMap.comp_apply, hCutAtZf, evalGraphMap_apply]
    simp only [Pper, add_apply, neg_apply, sum_apply, ContinuousLinearMap.comp_apply]
  have hGraphSmooth (n : ℕ) : (fun z : Tor => graph (y n) z) =ᵐ[μT]
      normalizedBody aCoef bCoef cCoef (fun x => χper x • vseq n x) ∘ xPhys := by
    have hj : HaarJets μT xPhys (vseq n) (y n) :=
      ⟨h0 n, fun i => h1 i n, fun i j => h2 i j n⟩
    have hc := cutoffGraph_read xPhys χper hχper (hv n).1 M M1 M2 hM hM1 hM2 (y n) hj
    exact normalizedGraph_read xPhys aCoef bCoef cCoef Au Bu Cu hAu hBu hCu
      (cutGraphMap M M1 M2 (y n)) (fun x => χper x • vseq n x) hc
  run_tac liftM (recordBoundary "EXACT_B1177_SAME_CUT_PERIODIC_GRAPH_AND_SMOOTH_OUTPUT")
  have hCoordBack (x : V) : coord (back x) = x := by
    change x0 + L (L.symm (x-x0)) = x
    rw [L.apply_symm_apply, add_comm, sub_add_cancel]
  have hBackCoord (x : V) : back (coord x) = x := by
    change L.symm (x0 + L x - x0) = x
    rw [add_sub_cancel_left, L.symm_apply_apply]
  have hOutEval (a : Color) : evalZero (out a) = ads a := rfl
  have hNormInput (n : ℕ) :
      ads.symm ∘ (evalZero ∘ cut (vseq n)) ∘ coord =
      fun x => χ (coord x) • vseq n x := by
    funext x
    change ads.symm (evalZero (χ (coord x) • out (vseq n (back (coord x))))) =
      χ (coord x) • vseq n x
    simp only [hBackCoord, map_smul, hOutEval, LinearIsometryEquiv.symm_apply_apply]
  let periodicValue (n : ℕ) := normalizedBody aCoef bCoef cCoef (fun x => χper x • vseq n x)
  have hPhysicalNorm (n : ℕ) (x : V) (hx : x ∈ Q) :
      evalZero (out (periodicValue n (back x))) = coverBody gram lower zero (evalZero ∘ cut (vseq n)) x := by
    have hx' : coord (back x) ∈ Q := by rw [hCoordBack]; exact hx
    have hg : (fun y => χper y • vseq n y) =ᶠ[𝓝 (back x)]
        fun y => χ (coord y) • vseq n y :=
      (hGerm (back x) hx').mono fun y hy => congrArg (fun k : ℝ => k • vseq n y) hy
    have h := hNorm (evalZero ∘ cut (vseq n)) (evalZero.contDiff.comp (hSmoothCut n)) (back x) hx'
    change ads (normalizedBody aCoef bCoef cCoef
      (ads.symm ∘ (evalZero ∘ cut (vseq n)) ∘ coord) (back x)) =
      coverBody gram lower zero (evalZero ∘ cut (vseq n)) (coord (back x)) at h
    rw [hNormInput n, hCoordBack x] at h
    rw [hOutEval]
    exact (congrArg ads (normalizedBody_germ aCoef bCoef cCoef hg)).trans h
  run_tac liftM (recordBoundary "EXACT_AFFINE_COEFFICIENT_AND_SQUARE_CUTOFF_GERM")
  let avgValue : Lp Tensor 2 μQ →L[ℝ] Lp Tensor 2 μQ :=
    (slot1190% "deckSum") (fun h : Gamma => (slot1190% "deckRead") μQ h.val (hDeck h).2)
  have hAvgValue (v : Lp Tensor 2 μQ) (w : V → Tensor)
      (hw : (fun x => v x) =ᵐ[μQ] w) :
      (fun x => avgValue v x) =ᵐ[μQ] fullCoverTensorDeckAverage 0 Gamma w :=
    (slot1190% "deckSum_read")
      (fun h : Gamma => (slot1190% "deckRead") μQ h.val (hDeck h).2) v
      (fun h x => fullCoverTensorDeckValue 0 h.val (w (h.val.1.symm x)))
      (fun h => (slot1190% "deckRead_ae") μQ h.val (hDeck h).2 hw)
  let rightMap := avgValue.comp (readTensor.comp graph)
  have hSmoothEqual (n : ℕ) : Eval (avSeq n) = rightMap (y n) := by
    have hRight : (fun x => rightMap (y n) x) =ᵐ[μQ]
        fullCoverTensorDeckAverage 0 Gamma (fun x => out (periodicValue n (back x))) :=
      hAvgValue (readTensor (graph (y n))) _ (hTensor _ _ (hGraphSmooth n))
    have hLeft := evalMeasured_coverBody Eval gram lower zero hEval (havGood n).1 (avSeq n) (havRep n)
    apply Lp.ext
    filter_upwards [hLeft, hRight, ae_restrict_mem (μ := (volume : Measure V)) hQ.isClosed.measurableSet] with x hl hr hx
    apply evalZero_injective
    rw [hl, hr, evalZero_avg]
    have hComm := coverBody_deck_average Gamma gram lower zero U hCov (hSmoothCut n) (hQU hx)
    change coverBody gram lower zero (evalZero ∘ theta n) x = _ at hComm
    rw [hComm]
    congr 1
    apply Finset.sum_congr rfl
    intro h _
    apply congrArg h.val.2
    have hh : h.val.1.symm x ∈ Q := (hDeck h⁻¹).1 hx
    exact (hPhysicalNorm n (h.val.1.symm x) hh).symm
  run_tac liftM (recordBoundary "SAME_SMOOTH_PHYSICAL_OPERATOR_EQUALS_ACTUAL_PERIODIC_DECK_OUTPUT")
  have hLeft := (Eval.continuous.tendsto avLim).comp havt
  have hRight := (rightMap.continuous.tendsto zf).comp ht
  have hlim : Eval avLim = rightMap zf :=
    tendsto_nhds_unique hLeft (hRight.congr' (Filter.Eventually.of_forall fun n => (hSmoothEqual n).symm))
  rw [havExact] at hlim
  have he := DFunLike.congr_fun hReadEval (Rnative f)
  change readY (N0 (Rnative f)) = Eval (read (Rnative f)) at he
  rw [he, hlim]
  change (fun x => avgValue (readTensor (graph zf)) x) =ᵐ[μQ] _
  rw [hGraph]
  exact hAvgValue _ _ (hTensorRaw _)
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeOperatorOfTheSamePeriodicReturnIsItsDeckAveragedValue
