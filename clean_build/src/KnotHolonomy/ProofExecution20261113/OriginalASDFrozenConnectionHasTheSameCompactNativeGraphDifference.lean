import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationHasItsActualPointwiseNativeRows
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreEstimatesConstructTheActualClosedLinearization
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
universe u

section CompactMultiplication

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ENNReal.HolderTriple 4 4 2 :=
  ⟨by
    have h := congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ by norm_num)
    simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
      ENNReal.coe_inv_two, ENNReal.coe_ofNat] using h⟩

variable {P X U V W : Type*} [MeasurableSpace P] (μ : Measure P)
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private abbrev RowProduct := WithLp 2 (Lp V 2 μ × Lp W 2 μ)

private def rowProductL : Lp (WithLp 2 (V × W)) 2 μ →L[ℝ] RowProduct (V := V) (W := W) μ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp V 2 μ) (Lp W 2 μ)).symm.toContinuousLinearMap.comp
    ((((ContinuousLinearMap.fst ℝ V W).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap).compLpL 2 μ).prod
     (((ContinuousLinearMap.snd ℝ V W).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ V W).toContinuousLinearMap).compLpL 2 μ))

private theorem rowProductL_read (u : Lp (WithLp 2 (V × W)) 2 μ) :
    (fun q => WithLp.toLp 2 (((rowProductL μ u).ofLp.1) q, ((rowProductL μ u).ofLp.2) q))
      =ᵐ[μ] u := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V W
  filter_upwards [((ContinuousLinearMap.fst ℝ V W).comp e.toContinuousLinearMap).coeFn_compLp u,
    ((ContinuousLinearMap.snd ℝ V W).comp e.toContinuousLinearMap).coeFn_compLp u] with q h₁ h₂
  change WithLp.toLp 2
    ((((ContinuousLinearMap.fst ℝ V W).comp e.toContinuousLinearMap).compLp u) q,
      (((ContinuousLinearMap.snd ℝ V W).comp e.toContinuousLinearMap).compLp u) q) = u q
  rw [h₁, h₂]
  rfl

private def liftFour (J : X →L[ℝ] Lp U 2 μ)
    (hJ : ∀ x, MemLp (J x) 4 μ)
    (C : ℝ) (hC : 0 ≤ C) (hbd : ∀ x, eLpNorm (J x) 4 μ ≤ ENNReal.ofReal (C * ‖x‖)) :
    X →L[ℝ] Lp U 4 μ :=
  LinearMap.mkContinuous
    { toFun := fun x => (hJ x).toLp (J x)
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [(hJ (x+y)).coeFn_toLp, (hJ x).coeFn_toLp, (hJ y).coeFn_toLp,
          Lp.coeFn_add ((hJ x).toLp (J x)) ((hJ y).toLp (J y)), Lp.coeFn_add (J x) (J y)] with
          q hxy hx hy hadd hjadd
        change ((hJ (x+y)).toLp (J (x+y))) q =
          (((hJ x).toLp (J x)) + ((hJ y).toLp (J y))) q
        rw [hxy, hadd, Pi.add_apply, hx, hy, map_add, hjadd, Pi.add_apply]
      map_smul' := by
        intro c x
        apply Lp.ext
        filter_upwards [(hJ (c • x)).coeFn_toLp, (hJ x).coeFn_toLp,
          Lp.coeFn_smul c ((hJ x).toLp (J x)), Lp.coeFn_smul c (J x)] with q hcx hx hsm hjsm
        change ((hJ (c • x)).toLp (J (c • x))) q = (c • (hJ x).toLp (J x)) q
        rw [hcx, hsm, Pi.smul_apply, hx, map_smul, hjsm, Pi.smul_apply] }
    C (fun x => by
      change ‖(hJ x).toLp (J x)‖ ≤ C * ‖x‖
      rw [Lp.norm_def, eLpNorm_congr_ae (hJ x).coeFn_toLp]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd x)).trans
        (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg x))).le)

omit [NormedSpace ℝ U] in
private theorem normLp_four_eq (f : Lp U 4 μ) :
    ‖f‖ = (∫ q, ‖f q‖ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
  have hnonneg : 0 ≤ ∫ q, ‖f q‖ ^ (4 : ℝ) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (Lp.memLp f)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _)]
  rw [one_div]

omit [NormedSpace ℝ U] in
private theorem memLp_cut (f : P → U) {p : ℝ≥0∞} (hf : MemLp f p μ)
    {A : Set P} (hA : NullMeasurableSet A μ) : MemLp (A.indicator f) p μ :=
  hf.mono (hf.aestronglyMeasurable.indicator₀ hA) (.of_forall fun q => by
    by_cases h : q ∈ A <;> simp [h])

omit [NormedSpace ℝ U] in
private theorem fourCutTendsto (f : P → U) (hf : MemLp f 4 μ)
    (F : ℕ → Set P) (hF : ∀ n, NullMeasurableSet (F n) μ)
    (hexhaust : ∀ q, ∀ᶠ n in atTop, q ∈ F n) :
    Tendsto (fun n => (memLp_cut μ f hf (hF n)).toLp ((F n).indicator f)) atTop
      (𝓝 (hf.toLp f)) := by
  let d (n : ℕ) := (memLp_cut μ f hf (hF n)).toLp ((F n).indicator f) - hf.toLp f
  have hd (n : ℕ) : (fun q => ‖d n q‖ ^ (4 : ℝ)) =ᵐ[μ]
      fun q => (F n)ᶜ.indicator (fun p => ‖f p‖ ^ (4 : ℝ)) q := by
    filter_upwards [Lp.coeFn_sub ((memLp_cut μ f hf (hF n)).toLp ((F n).indicator f)) (hf.toLp f),
      (memLp_cut μ f hf (hF n)).coeFn_toLp, hf.coeFn_toLp] with q hd ht hf'
    dsimp only [d]
    rw [hd, Pi.sub_apply, ht, hf']
    by_cases hq : q ∈ F n <;> simp [hq, Real.zero_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  have hDom : Integrable (fun q => ‖f q‖ ^ (4 : ℝ)) μ := by
    simpa only [ENNReal.toReal_ofNat] using hf.integrable_norm_rpow (by norm_num) (by simp)
  have hPos (q : P) : 0 ≤ ‖f q‖ ^ (4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hInt := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n q => ‖d n q‖ ^ (4 : ℝ)) (f := fun _ : P => (0 : ℝ))
      (fun q => ‖f q‖ ^ (4 : ℝ))
      (fun n => ((Lp.aestronglyMeasurable (d n)).norm.aemeasurable.pow_const 4).aestronglyMeasurable)
      hDom (fun n => by
        filter_upwards [hd n] with q hq
        rw [hq]
        by_cases h : q ∈ F n <;> simp [h]) (by
      filter_upwards [ae_all_iff.mpr hd] with q hq
      apply tendsto_const_nhds.congr'
      filter_upwards [hexhaust q] with n hn
      simp [hq n, hn])
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [integral_zero] at hInt
  have hc := (Real.continuousAt_rpow_const 0 (1/4 : ℝ)
    (Or.inr (by norm_num))).tendsto.comp hInt
  rw [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] at hc
  exact hc.congr' (Eventually.of_forall fun n => (normLp_four_eq μ (d n)).symm)

private theorem compact_multiplication
    [CompleteSpace V] [CompleteSpace W]
    (c : P → U →L[ℝ] WithLp 2 (V × W)) (hc : MemLp c 4 μ)
    (J : X →L[ℝ] Lp U 2 μ) (J₄ : X →L[ℝ] Lp U 4 μ)
    (hJ₄ : ∀ x, (fun q => J₄ x q) =ᵐ[μ] (fun q => J x q))
    (B : ℕ → Set P) (hB : ∀ n, MeasurableSet (B n))
    (hBex : ∀ q, ∀ᶠ n in atTop, q ∈ B n)
    (jK : ℕ → X →L[ℝ] Lp U 2 μ)
    (hjK : ∀ n, IsCompactOperator (jK n : X → Lp U 2 μ))
    (hjKread : ∀ n x, (fun q => jK n x q) =ᵐ[μ] (B n).indicator (fun q => J x q)) :
    ∃ (M : ℕ → Lp U 2 μ →L[ℝ] RowProduct (V := V) (W := W) μ)
      (out : X →L[ℝ] RowProduct (V := V) (W := W) μ),
      (∀ n x, (fun q => WithLp.toLp 2 ((M n x).ofLp.1 q, (M n x).ofLp.2 q)) =ᵐ[μ]
        (fun q => if ‖c q‖ ≤ (n : ℝ) + 1 then c q (x q) else 0)) ∧
      (∀ x, (fun q => WithLp.toLp 2 ((out x).ofLp.1 q, (out x).ofLp.2 q)) =ᵐ[μ]
        (fun q => c q (J x q))) ∧
      IsCompactOperator (out : X → RowProduct (V := V) (W := W) μ) ∧
      Tendsto (fun n => (M n).comp (jK n)) atTop (𝓝 out) := by
  classical
  let L := WithLp 2 (V × W)
  let E : (U →L[ℝ] L) →L[ℝ] U →L[ℝ] L := (ContinuousLinearMap.apply ℝ L).flip
  let G (n : ℕ) : Set P := {q | ‖c q‖ ≤ (n : ℝ) + 1}
  have hG (n : ℕ) : NullMeasurableSet (G n) μ :=
    nullMeasurableSet_le hc.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
  have hGex (q : P) : ∀ᶠ n in atTop, q ∈ G n := by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖c q‖
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))
  let cG (n : ℕ) := (G n).indicator c
  have hcG (n : ℕ) : MemLp (cG n) ∞ μ := by
    apply memLp_top_of_bound (hc.aestronglyMeasurable.indicator₀ (hG n)) ((n : ℝ) + 1)
    filter_upwards with q
    by_cases hq : q ∈ G n
    · change ‖(G n).indicator c q‖ ≤ _
      rw [Set.indicator_of_mem hq]
      exact hq
    · have : 0 ≤ (n : ℝ) + 1 := by positivity
      simpa only [cG, Set.indicator_of_notMem hq, norm_zero] using this
  let : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
  let M (n : ℕ) : Lp U 2 μ →L[ℝ] RowProduct (V := V) (W := W) μ :=
    (rowProductL μ).comp (E.holderL μ ∞ 2 2 ((hcG n).toLp (cG n)))
  let F (n : ℕ) := G n ∩ B n
  have hF (n : ℕ) : NullMeasurableSet (F n) μ := (hG n).inter (hB n).nullMeasurableSet
  have hFex (q : P) : ∀ᶠ n in atTop, q ∈ F n := (hGex q).and (hBex q)
  let f (n : ℕ) := (memLp_cut μ c hc (hF n)).toLp ((F n).indicator c)
  let T : Lp (U →L[ℝ] L) 4 μ →L[ℝ] X →L[ℝ] RowProduct (V := V) (W := W) μ :=
    ((ContinuousLinearMap.compL ℝ X (Lp L 2 μ) (RowProduct (V := V) (W := W) μ))
      (rowProductL μ)).comp ((E.holderL μ 4 4 2).flip.precompL X J₄)
  let out := T (hc.toLp c)
  have hM (n : ℕ) (x : Lp U 2 μ) :
      (fun q => WithLp.toLp 2 ((M n x).ofLp.1 q, (M n x).ofLp.2 q)) =ᵐ[μ]
        (fun q => if ‖c q‖ ≤ (n : ℝ) + 1 then c q (x q) else 0) := by
    filter_upwards [rowProductL_read μ (E.holder 2 ((hcG n).toLp (cG n)) x),
      E.coeFn_holder (r := 2) ((hcG n).toLp (cG n)) x, (hcG n).coeFn_toLp] with q hr he hg
    change WithLp.toLp 2
      (((rowProductL μ) (E.holder 2 ((hcG n).toLp (cG n)) x)).ofLp.1 q,
       ((rowProductL μ) (E.holder 2 ((hcG n).toLp (cG n)) x)).ofLp.2 q) = _
    rw [hr, he, hg]
    by_cases hq : ‖c q‖ ≤ (n : ℝ) + 1 <;> simp [E, cG, G, hq]
    rfl
  have hT (u : Lp (U →L[ℝ] L) 4 μ) (x : X) :
      (fun q => WithLp.toLp 2 ((T u x).ofLp.1 q, (T u x).ofLp.2 q)) =ᵐ[μ]
        (fun q => u q (J x q)) := by
    filter_upwards [rowProductL_read μ (E.holder 2 u (J₄ x)),
      E.coeFn_holder (r := 2) u (J₄ x), hJ₄ x] with q hr he hj
    change WithLp.toLp 2
      (((rowProductL μ) (E.holder 2 u (J₄ x))).ofLp.1 q,
       ((rowProductL μ) (E.holder 2 u (J₄ x))).ofLp.2 q) = _
    rw [hr, he, hj]
    rfl
  have heq (n : ℕ) : (M n).comp (jK n) = T (f n) := by
    ext x : 1
    have hpair :
        (fun q => WithLp.toLp 2 ((M n (jK n x)).ofLp.1 q, (M n (jK n x)).ofLp.2 q))
        =ᵐ[μ] (fun q => WithLp.toLp 2 ((T (f n) x).ofLp.1 q, (T (f n) x).ofLp.2 q)) := by
      filter_upwards [hM n (jK n x), hT (f n) x, hjKread n x,
        (memLp_cut μ c hc (hF n)).coeFn_toLp] with q hm ht hj hf'
      rw [hm, ht, hj, hf']
      by_cases hg : ‖c q‖ ≤ (n : ℝ) + 1 <;> by_cases hb : q ∈ B n <;> simp [F, G, hg, hb]
      rfl
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp V 2 μ) (Lp W 2 μ)).injective
    apply Prod.ext
    · exact Lp.ext (hpair.mono fun q h => congrArg (fun z : L => z.ofLp.1) h)
    · exact Lp.ext (hpair.mono fun q h => congrArg (fun z : L => z.ofLp.2) h)
  have hlim : Tendsto (fun n => (M n).comp (jK n)) atTop (𝓝 out) := by
    simp_rw [heq]
    exact T.continuous.continuousAt.tendsto.comp (fourCutTendsto μ c hc F hF hFex)
  refine ⟨M, out, hM, fun x => (hT (hc.toLp c) x).trans (hc.coeFn_toLp.mono
    (fun q hq => congrArg (fun m : U →L[ℝ] L => m (J x q)) hq)), ?_, hlim⟩
  exact isCompactOperator_of_tendsto hlim (.of_forall fun n => (hjK n).clm_comp (M n))

end CompactMultiplication

section TargetReindexing

private def singletonLpEquiv (A : Fin 1 → Type*)
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] :
    PiLp 2 A ≃ₗᵢ[ℝ] A 0 where
  toFun y := y.ofLp 0
  invFun y := WithLp.toLp 2 fun i => (Fin.eq_zero i).symm ▸ y
  left_inv := by
    intro y
    apply PiLp.ext
    intro i
    have h : i = 0 := Fin.eq_zero i
    subst i
    rfl
  right_inv y := rfl
  map_add' x y := rfl
  map_smul' c y := rfl
  norm_map' := by
    intro y
    change ‖y.ofLp 0‖ = ‖y‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private def nativeTargetEquiv {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (μ : ASDGeometry.VolumeMeasure G) :
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ASDLinearization.TargetSpace μ 1 ≃ₗᵢ[ℝ]
      WithLp 2 (Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0) 2 μ ×
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 2 0) 2 μ) :=
  by
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    exact (singletonLpEquiv _).withLpProdCongr 2 (singletonLpEquiv _)

private theorem targetRead_compact
    {A X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (I : A ≃ₗᵢ[ℝ] Y) (W : Submodule ℝ A) (hW : IsClosed (W : Set A))
    (D : X →L[ℝ] W) (out : X →L[ℝ] Y)
    (hD : out = I.toContinuousLinearEquiv.toContinuousLinearMap.comp (W.subtypeL.comp D))
    (hout : IsCompactOperator (out : X → Y)) :
    IsCompactOperator (D : X → W) := by
  have hc := hout.clm_comp I.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : (fun x : X => I.symm (out x)) = fun x => (D x).val := by
    funext x
    rw [hD]
    exact I.symm_apply_apply (D x).val
  change IsCompactOperator (fun x : X => I.symm (out x)) at hc
  rw [he] at hc
  exact hc.codRestrict (fun x => (D x).property) hW

private theorem dense_core_map
    {A Core : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (j : Core → A) (S : Submodule ℝ A) (hS : (S : Set A) = closure (range j)) :
    let lift (b : Core) : S := ⟨j b, by
      change j b ∈ (S : Set A)
      rw [hS]
      exact subset_closure (mem_range_self b)⟩;
    DenseRange lift := by
  intro lift
  have hr : (fun x : S => x.val) '' range lift = range j := by
    rw [← range_comp]
    rfl
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hr, ← hS]
  exact x.property

end TargetReindexing

section LiteralRows

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

private abbrev NativeOne := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => X) A
private abbrev NativeTwo := X [⋀^Fin 2]→L[ℝ] A

private def oneSlot (T : NativeOne (X := X) (A := A)) : X →L[ℝ] A :=
  T.toContinuousLinearMap 0 0

private theorem oneSlot_read (T : NativeOne (X := X) (A := A)) (x : X) :
    oneSlot T x = T ![x] := by
  change T (Function.update 0 0 x) = T ![x]
  congr 1
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  simp

private def bracketTensor (C : A →L[ℝ] A →L[ℝ] A)
    (a b : NativeOne (X := X) (A := A)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A where
  toFun w := C (oneSlot a (w 0)) (oneSlot b (w 1))
  map_update_add' := by
    intro _ w i x y
    fin_cases i <;> simp [map_add]
  map_update_smul' := by
    intro _ w i s x
    fin_cases i <;> simp [map_smul]
  cont := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := A) (F := A)).continuous.comp
    ((C.continuous.comp ((oneSlot a).continuous.comp (continuous_apply 0))).prodMk
      ((oneSlot b).continuous.comp (continuous_apply 1)))

private def exteriorRow (C : A →L[ℝ] A →L[ℝ] A)
    (a b : NativeOne (X := X) (A := A)) : NativeTwo (X := X) (A := A) := by
  let T := bracketTensor C a b
  refine ⟨T - T.domDomCongr (Equiv.swap 0 1), ?_⟩
  intro w i j he hne
  have he01 : w 0 = w 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have hs : (fun i => w (Equiv.swap (0 : Fin 2) 1 i)) = w := by
    funext i
    fin_cases i <;> simp [he01]
  change T w - T (fun i => w (Equiv.swap (0 : Fin 2) 1 i)) = 0
  rw [hs, sub_self]

private theorem exteriorRow_read (C : A →L[ℝ] A →L[ℝ] A)
    (a b : NativeOne (X := X) (A := A)) (x y : X) :
    exteriorRow C a b ![x,y] = C (a ![x]) (b ![y]) - C (a ![y]) (b ![x]) := by
  have hs : (fun i => ![x,y] (Equiv.swap (0 : Fin 2) 1 i)) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  change bracketTensor C a b ![x,y] -
    bracketTensor C a b (fun i => ![x,y] (Equiv.swap (0 : Fin 2) 1 i)) = _
  rw [hs]
  change C (oneSlot a x) (oneSlot b y) - C (oneSlot a y) (oneSlot b x) = _
  simp only [oneSlot_read]

private def traceRow (C : A →L[ℝ] A →L[ℝ] A) (v : Fin 4 → X)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (a b : NativeOne (X := X) (A := A)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 => X) A :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ _
    (∑ i : Fin 4, ∑ j : Fin 4, Q i j • C (a ![v i]) (b ![v j]))

end LiteralRows

section FourDimensionalHodge

open scoped Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Vec4 := Fin 4 → ℝ

private def wedgeCoeff (x y : Vec4) (i : Fin 6) : ℝ :=
  x (ASDGeometry.pairFirst i) * y (ASDGeometry.pairSecond i) -
    x (ASDGeometry.pairSecond i) * y (ASDGeometry.pairFirst i)

private def rowsDet (x y z w : Vec4) : ℝ :=
  (Matrix.of (![x, y, z, w] : Fin 4 → Fin 4 → ℝ)).det

private theorem rowsDet_wedges (x y z w : Vec4) :
    rowsDet x y z w = ∑ i : Fin 6,
      wedgeCoeff x y i * wedgeCoeff z w (ASDGeometry.complementaryPair i) := by
  unfold rowsDet
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.sum_univ_succ, wedgeCoeff,
    ASDGeometry.pairFirst, ASDGeometry.pairSecond, ASDGeometry.complementaryPair]
  norm_num [Fin.succAbove, Matrix.of_apply]
  ring

private theorem rowsDet_mulVec (Q : Mat4) (x y z w : Vec4) :
    rowsDet (Q *ᵥ x) (Q *ᵥ y) (Q *ᵥ z) (Q *ᵥ w) = rowsDet x y z w * Q.det := by
  let A : Mat4 := Matrix.of ![x, y, z, w]
  have he : Matrix.of ![Q *ᵥ x, Q *ᵥ y, Q *ᵥ z, Q *ᵥ w] = A * Qᵀ := by
    ext i j
    fin_cases i <;> simp [A, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  unfold rowsDet
  rw [he, Matrix.det_mul, Matrix.det_transpose]

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

private def raisedRow (R : Mat4) (T : Fin 4 → Fin 4 → A) (i j : Fin 4) : A :=
  ∑ k : Fin 4, ∑ l : Fin 4, (R i k * R j l) • T k l

private theorem raisedRow_swap (R : Mat4) (T : Fin 4 → Fin 4 → A)
    (hT : ∀ k l, T l k = -T k l) (i j : Fin 4) :
    raisedRow R T j i = -raisedRow R T i j := by
  unfold raisedRow
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← smul_neg]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [hT, mul_comm (R j l) (R i k)]

private def coordinateHodge (R : Mat4) (T : Fin 4 → Fin 4 → A) (x y : Vec4) : A :=
  ∑ i : Fin 6, wedgeCoeff x y i •
    raisedRow R T (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))

private theorem determinant_contracts_two_indices (R : Mat4) (T : Fin 4 → Fin 4 → A)
    (hT : ∀ k l, T l k = -T k l) (x y : Vec4) :
    (∑ k : Fin 4, ∑ l : Fin 4, rowsDet x y (fun i => R i k) (fun i => R i l) • T k l) =
      (2 : ℝ) • coordinateHodge R T x y := by
  have hrow (i j : Fin 4) :
      (∑ k : Fin 4, ∑ l : Fin 4, (R i k * R j l - R j k * R i l) • T k l) =
        (2 : ℝ) • raisedRow R T i j := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    change raisedRow R T i j - raisedRow R T j i = _
    rw [raisedRow_swap R T hT i j, sub_neg_eq_add, two_smul]
  let f (k l : Fin 4) (i : Fin 6) :=
    wedgeCoeff x y i • (wedgeCoeff (fun j => R j k) (fun j => R j l)
      (ASDGeometry.complementaryPair i) • T k l)
  calc
    _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 6, f k l i := by
      simp only [rowsDet_wedges, Finset.sum_smul, mul_smul, f]
    _ = ∑ k : Fin 4, ∑ i : Fin 6, ∑ l : Fin 4, f k l i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin 6, ∑ k : Fin 4, ∑ l : Fin 4, f k l i := Finset.sum_comm
    _ = _ := by
      simp only [coordinateHodge, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, ← Finset.smul_sum]
      have he := hrow (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i))
      change wedgeCoeff x y i • (∑ k : Fin 4, ∑ l : Fin 4,
        (R (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) k *
          R (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) l -
        R (ASDGeometry.pairSecond (ASDGeometry.complementaryPair i)) k *
          R (ASDGeometry.pairFirst (ASDGeometry.complementaryPair i)) l) • T k l) = _
      rw [he, smul_comm]

private theorem coordinateHodge_change (Q : Mat4) (T : Fin 4 → Fin 4 → A)
    (hT : ∀ k l, T l k = -T k l) (x y : Vec4) :
    coordinateHodge (Q * Qᵀ) T (Q *ᵥ x) (Q *ᵥ y) =
      Q.det • coordinateHodge Qᵀ T x y := by
  have hcol (k : Fin 4) :
      (fun i => (Q * Qᵀ) i k) = Q *ᵥ (fun i => Qᵀ i k) := by
    funext i
    rfl
  have h := determinant_contracts_two_indices (Q * Qᵀ) T hT (Q *ᵥ x) (Q *ᵥ y)
  simp only [hcol, rowsDet_mulVec, mul_comm _ Q.det, mul_smul, ← Finset.smul_sum] at h
  rw [determinant_contracts_two_indices Qᵀ T hT, smul_comm Q.det (2 : ℝ)] at h
  have he := congrArg (fun z : A => (2 : ℝ)⁻¹ • z) h
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_smul, one_mul] using he.symm

private theorem inverse_sqrt_gram (G : Mat4) (hG : G.PosDef) :
    let S := CFC.sqrt G;
    let Q := S⁻¹;
    G⁻¹ = Q * Qᵀ ∧ Real.sqrt G.det * Q.det = 1 := by
  intro S Q
  have hS₀ := CFC.sqrt_nonneg G
  have hS₂ : S * S = G := CFC.sqrt_mul_sqrt_self G hG.posSemidef.nonneg
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).2 hG.isUnit
  have hDetUnit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hSunit
  have hST : Sᵀ = S := by
    have h := (Matrix.nonneg_iff_posSemidef.mp hS₀).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_nonsing_inv, hST]
  have hSQ : S * Q = 1 := Matrix.mul_nonsing_inv S hDetUnit
  have hdet : 0 ≤ S.det := (Matrix.nonneg_iff_posSemidef.mp hS₀).det_nonneg
  constructor
  · apply Matrix.inv_eq_right_inv
    rw [← hS₂, hQT]
    calc
      (S * S) * (Q * Q) = S * ((S * Q) * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp only [hSQ, Matrix.one_mul]
  · rw [← hS₂, Matrix.det_mul, ← pow_two, Real.sqrt_sq_eq_abs, abs_of_nonneg hdet, mul_comm]
    exact Matrix.det_nonsing_inv_mul_det S hDetUnit

private def unitVec (i : Fin 4) : Vec4 := fun j => if j = i then 1 else 0

private theorem mulVec_unitVec (Q : Mat4) (i : Fin 4) :
    Q *ᵥ unitVec i = fun j => Q j i := by
  funext j
  simp [Matrix.mulVec, dotProduct, unitVec, mul_ite]

private theorem wedge_value {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    (l r : X →L[ℝ] ℝ) (x y : X) :
    realCovectorWedge l r ![x,y] = l x * r y - l y * r x := by
  change Complex.orthonormalBasisOneI.toBasis.det (fun a : Fin 2 =>
    (l (![x,y] a) : ℂ) + Complex.I * (r (![x,y] a) : ℝ)) = _
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]

private theorem alternating_swap {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace A] (T : X [⋀^Fin 2]→L[ℝ] A) (x y : X) :
    T ![y,x] = -T ![x,y] := by
  have h : (![x,y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  exact h ▸ T.toAlternatingMap.map_swap ![x,y] (by decide : (0 : Fin 2) ≠ 1)

private theorem bilinear_slots {X : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace A] (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) A)
    (v : Fin 4 → X) (x y : Vec4) :
    T ![∑ i, x i • v i, ∑ j, y j • v j] =
      ∑ i : Fin 4, ∑ j : Fin 4, (x i * y j) • T ![v i,v j] := by
  let L (w : X) : X →L[ℝ] A := T.toContinuousLinearMap ![0,w] 0
  let R (w : X) : X →L[ℝ] A := T.toContinuousLinearMap ![w,0] 1
  have hL (s t : X) : L t s = T ![s,t] := by
    change T (Function.update ![0,t] 0 s) = _
    congr 1
    funext i
    fin_cases i <;> simp
  have hR (s t : X) : R s t = T ![s,t] := by
    change T (Function.update ![s,0] 1 t) = _
    congr 1
    funext i
    fin_cases i <;> simp
  rw [← hL, map_sum]
  simp only [hL]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hR, map_sum]
  have hss (w : X) : T ![x i • v i,w] = x i • T ![v i,w] := by
    rw [← hL, map_smul, hL]
  have hsr (j : Fin 4) : T ![v i,y j • v j] = y j • T ![v i,v j] := by
    rw [← hR, map_smul, hR]
  simp only [hR, hss, hsr, smul_smul]

private def preferredOrientationSign {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (q : ASDGeometry.Complement G) : ℝ :=
  if 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) then 1 else -1

set_option linter.style.haveILetI false in
private theorem native_hodge_on_metricFrame
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (i j : Fin 4),
      let e := CovariantSobolev.metricFrame g q;
      ASDGeometry.hodgeAt G g q T ![e i,e j] =
        preferredOrientationSign G q • (∑ k : Fin 6, wedgeCoeff (unitVec i) (unitVec j) k •
          T ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
            e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))]) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ T i j e
  let v := ASDGeometry.tangentFrame G q
  let H := CovariantSobolev.metricGram g q
  let Q := (CFC.sqrt H)⁻¹
  let read (k l : Fin 4) := T ![v k,v l]
  let eval (x : Vec4) := ∑ k : Fin 4, x k • v k
  have hcov (x : Vec4) (k : Fin 4) :
      ASDGeometry.tangentCovector G q k (eval x) = x k := by
    have hv (i j : Fin 4) :
        ASDGeometry.tangentCovector G q i (v j) = if i = j then 1 else 0 := by
      change inner ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)
        (ASDGeometry.tangentCoordinates G q ((ASDGeometry.tangentCoordinates G q).symm
          (EuclideanSpace.basisFun (Fin 4) ℝ j))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
    simp [eval, hv, mul_ite]
  have hf (k : Fin 4) : e k = eval (Q *ᵥ unitVec k) := by
    rw [mulVec_unitVec]
    rfl
  have hraw (x y : Vec4) : ASDGeometry.hodgeAt G g q T ![eval x,eval y] =
      ASDGeometry.volumeCoefficient G g q • coordinateHodge H⁻¹ read x y := by
    unfold ASDGeometry.hodgeAt coordinateHodge
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply,
      ASDGeometry.twoFormBasis, wedge_value, hcov]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm (y (ASDGeometry.pairFirst k)) (x (ASDGeometry.pairSecond k))]
    exact smul_comm (wedgeCoeff x y k) (ASDGeometry.volumeCoefficient G g q) (raisedRow H⁻¹ read
      (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
      (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))
  obtain ⟨hInv, hDet⟩ := inverse_sqrt_gram H (CFCMetricReadout.metricGram_posDef g q)
  rw [hf i, hf j, hraw, hInv, coordinateHodge_change Q read
    (fun k l => alternating_swap T (v k) (v l)), smul_smul]
  have hsign : ASDGeometry.volumeCoefficient G g q * Q.det = preferredOrientationSign G q := by
    change (preferredOrientationSign G q * Real.sqrt H.det) * Q.det = _
    rw [mul_assoc, hDet, mul_one]
  rw [hsign]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp only [hf, mulVec_unitVec, eval]
  exact (bilinear_slots T.toContinuousMultilinearMap v _ _).symm

set_option linter.style.haveILetI false in
private theorem native_trace_on_metricFrame
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) F),
      let v := CovariantSobolev.tangentFrame q;
      let e := CovariantSobolev.metricFrame g q;
      (∑ k : Fin 4, ∑ l : Fin 4, ((CovariantSobolev.metricGram g q)⁻¹ k l) • T ![v k,v l]) =
        ∑ i : Fin 4, T ![e i,e i] := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro F _ _ T v e
  let H := CovariantSobolev.metricGram g q
  let Q := (CFC.sqrt H)⁻¹
  obtain ⟨hInv, _⟩ := inverse_sqrt_gram H (CFCMetricReadout.metricGram_posDef g q)
  let term (i k l : Fin 4) := (Q k i * Q l i) • T ![v k,v l]
  symm
  calc
    _ = ∑ i : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, term i k l := by
      apply Finset.sum_congr rfl
      intro i _
      exact bilinear_slots T v (fun k => Q k i) (fun k => Q k i)
    _ = ∑ k : Fin 4, ∑ i : Fin 4, ∑ l : Fin 4, term i k l := Finset.sum_comm
    _ = ∑ k : Fin 4, ∑ l : Fin 4, ∑ i : Fin 4, term i k l :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      rw [hInv]
      simp only [term, Q, ← Finset.sum_smul, Matrix.mul_apply, Matrix.transpose_apply]

end FourDimensionalHodge

section NativeOrientation

open scoped Matrix

set_option linter.style.haveILetI false in
private theorem measurable_preferred_orientation
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := G.ambientSecondCountable;
    letI : MeasurableSpace P := borel P;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let Lin := Model 4 →L[ℝ] Model 4;
    (∀ a : P, @Measurable P Lin (borel P) (borel Lin)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    MeasurableSet {q : P | 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)} := by
  classical
  intro P
  let A := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle (𝓡 4) P) := borel _
  letI : BorelSpace (TangentBundle (𝓡 4) P) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle (𝓡 4) A) := borel _
  letI : BorelSpace (TangentBundle (𝓡 4) A) := ⟨rfl⟩
  letI : MeasurableSpace Mat4 := inferInstanceAs (MeasurableSpace (Fin 4 → Fin 4 → ℝ))
  letI : BorelSpace Mat4 := inferInstanceAs (BorelSpace (Fin 4 → Fin 4 → ℝ))
  intro Tan Lin hframe
  by_cases hP : Nonempty P
  · letI : Nonempty A := ⟨(Classical.choice hP : P).val⟩
    let incl : P → A := Subtype.val
    let w (i : Fin 4) (q : P) : TangentBundle (𝓡 4) P :=
      ⟨q, ASDGeometry.tangentFrame G q i⟩
    have hw (i : Fin 4) : Measurable (w i) := by
      have hm := actual_preferred_TVS_section_from_measurable_coordinates
        (H := Model 4) (V := Tan) (fun _ : P => EuclideanSpace.basisFun (Fin 4) ℝ i)
        measurable_const hframe
      change Measurable (fun q => (⟨q, (CovariantSobolev.tangentCoordinates q).symm
        (EuclideanSpace.basisFun (Fin 4) ℝ i)⟩ : TangentBundle (𝓡 4) P))
      simp_rw [original_native_tangent_preferred_inverse_value]
      exact hm
    have hincl : ContMDiff (𝓡 4) (𝓡 4) ∞ incl := contMDiff_subtype_val
    let W (i : Fin 4) (q : P) : TangentBundle (𝓡 4) A :=
      tangentMap (𝓡 4) (𝓡 4) incl (w i q)
    have hW (i : Fin 4) : Measurable (W i) :=
      (hincl.continuous_tangentMap (by simp)).measurable.comp (hw i)
    let val (q : P) := ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)
    have hval : Measurable val := by
      let U (a : A) := (extChartAt (𝓡 4) a).source
      obtain ⟨a, ha⟩ := isLindelof_univ.indexed_countable_subcover U
        (fun a => isOpen_extChartAt_source (I := 𝓡 4) a) (by
          intro z _
          exact mem_iUnion.mpr ⟨z, mem_extChartAt_source (I := 𝓡 4) z⟩)
      let O (n : ℕ) := incl ⁻¹' U (a n)
      have hO (n : ℕ) : MeasurableSet (O n) := by
        have hopen : IsOpen (O n) :=
          (isOpen_extChartAt_source (I := 𝓡 4) (a n)).preimage continuous_subtype_val
        exact hopen.measurableSet
      have hcover (q : P) : ∃ n, q ∈ O n := by
        obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (by simp : q.val ∈ (univ : Set A)))
        exact ⟨n, hn⟩
      apply CountableBorelPatch.patch_measurable O hcover hO (fun _ => val)
      intro n
      change Measurable (fun q : O n => val q.val)
      let c := extChartAt (𝓡 4) (a n)
      let tr := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := A)) (a n)
      let z (q : O n) := c q.val.val
      let base : Module.Basis (Fin 4) ℝ (Model 4) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let f (x : Model 4) := G.ambientOrientation.topForm (c.symm x) (chartFrame (a n) x)
      have hz (q : O n) : z q ∈ c.target := c.map_source q.property
      have hmZ : Measurable (fun q : O n => (⟨z q, hz q⟩ : c.target)) := by
        apply Measurable.subtype_mk
        have hcont : Continuous (fun q : O n => z q) := by
          exact (continuousOn_extChartAt (a n)).comp_continuous
            (continuous_subtype_val.comp continuous_subtype_val) (fun q => q.property)
        exact hcont.measurable
      have hMf : Measurable (fun q : O n => f (z q)) :=
        ((G.ambientOrientation.coefficients_smooth (a n)).continuousOn.domRestrict.measurable).comp hmZ
      let coord (i : Fin 4) (q : O n) := (tr (W i q.val)).2
      have hBase (i : Fin 4) (q : O n) : W i q.val ∈ tr.source := by
        rw [Bundle.Trivialization.source_eq, TangentBundle.trivializationAt_baseSet]
        change q.val.val ∈ (chartAt (Model 4) (a n)).source
        simpa only [O, incl, U, mem_preimage, extChartAt_source] using q.property
      have hcoord (i : Fin 4) : Measurable (coord i) := by
        have hWX := ((hW i).comp measurable_subtype_coe).subtype_mk (h := hBase i)
        exact measurable_snd.comp (tr.continuousOn.domRestrict.measurable.comp hWX)
      let M (q : O n) : Mat4 := Matrix.of fun i j => coord j q i
      have hM : Measurable M := by
        apply Measurable.of_eval
        intro i
        apply Measurable.of_eval
        intro j
        exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 4 => ℝ) i).measurable.comp (hcoord j)
      have hformula (q : O n) : val q.val = f (z q) * (M q).det := by
        let x := q.val.val
        let u (i : Fin 4) : TangentSpace (𝓡 4) x := (W i q.val).2
        let L := tr.symmL ℝ x
        let Aform := (G.ambientOrientation.topForm x).compContinuousLinearMap L
        have hb : x ∈ tr.baseSet := tr.mem_source.mp (hBase 0 q)
        have hL (i : Fin 4) : L (coord i q) = u i := by
          change tr.symmL ℝ x (tr (⟨x,u i⟩ : TangentBundle (𝓡 4) A)).2 = u i
          rw [← tr.continuousLinearMapAt_apply_of_mem ℝ hb, tr.symmL_continuousLinearMapAt hb]
        have hval' : val q.val = Aform (fun i => coord i q) := by
          change G.ambientOrientation.topForm x u = _
          change G.ambientOrientation.topForm x u =
            G.ambientOrientation.topForm x (fun i => L (coord i q))
          simp only [hL]
        have hf' : Aform (fun i => base i) = f (z q) := by
          have hh : c.symm (z q) = x := c.left_inv q.property
          change G.ambientOrientation.topForm x (fun i => L (base i)) =
            G.ambientOrientation.topForm (c.symm (z q)) (chartFrame (a n) (z q))
          have hxs : x ∈ (chartAt (Model 4) (a n)).source := by
            simpa only [x, O, incl, U, mem_preimage, extChartAt_source] using q.property
          have hd := TangentBundle.symmL_trivializationAt (I := 𝓡 4) hxs
          rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at hd
          have hs (i : Fin 4) : L (base i) = chartFrame (a n) (z q) i :=
            DFunLike.congr_fun hd (base i)
          simp only [hs]
          exact congrArg (fun y : A => G.ambientOrientation.topForm y (chartFrame (a n) (z q))) hh.symm
        rw [hval']
        have hdet := DFunLike.congr_fun (Aform.toAlternatingMap.eq_smul_basis_det base)
          (fun i => coord i q)
        rw [AlternatingMap.smul_apply] at hdet
        change Aform (fun i => coord i q) = Aform (fun i => base i) •
          base.det (fun i => coord i q) at hdet
        rw [hf', smul_eq_mul, Module.Basis.det_apply] at hdet
        have heM : base.toMatrix (fun i => coord i q) = M q := by
          ext i j
          exact Module.Basis.toMatrix_apply base (fun i => coord i q) i j
        rwa [heM] at hdet
      rw [show (fun q : O n => val q.val) = (fun q => f (z q) * (M q).det) from funext hformula]
      exact hMf.mul (continuous_id.matrix_det.measurable.comp hM)
    exact measurableSet_lt measurable_const hval
  · letI : IsEmpty P := not_nonempty_iff.mp hP
    simp [Set.eq_empty_of_isEmpty]

end NativeOrientation

section FixedModelRows

private abbrev Coordinate (r p : ℕ) := CovariantSobolev.JetValue (n := 4) (r := r) p 0
private abbrev PointRows (r : ℕ) := WithLp 2 (Coordinate r 0 × Coordinate r 2)

private def modelBracketAt (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (x y : Coordinate r 1) (i j : Fin 4) : EuclideanSpace ℝ (Fin r) :=
  originalModelCFCCommutator r b (originalCFCCoefficientSlot r 1 (fun _ => i) x)
    (originalCFCCoefficientSlot r 1 (fun _ => j) y)

private def modelAntisym (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (x y : Coordinate r 1) (i j : Fin 4) : EuclideanSpace ℝ (Fin r) :=
  modelBracketAt r b x y i j - modelBracketAt r b x y j i

private def modelRowsValue (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (sign : ℝ) (x y : Coordinate r 1) : PointRows r :=
  WithLp.toLp 2
    (WithLp.toLp 2 (fun idx => (∑ i : Fin 4, modelBracketAt r b x y i i) idx.2),
      WithLp.toLp 2 (fun idx =>
        let t : Fin 2 → Fin 4 := idx.1
        ((1 / 2 : ℝ) • (modelAntisym r b x y (t 0) (t 1) +
          sign • (∑ k : Fin 6, wedgeCoeff (unitVec (t 0)) (unitVec (t 1)) k •
            modelAntisym r b x y
              (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
              (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))) idx.2))

private def modelRows (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (sign : ℝ) : Coordinate r 1 →L[ℝ] Coordinate r 1 →L[ℝ] PointRows r :=
  (LinearMap.mk₂ ℝ (modelRowsValue r b sign)
    (by
      intro x y z
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelAntisym, modelBracketAt, WithLp.equiv_apply,
          WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.toLp_apply,
          PiLp.add_apply, map_add, add_apply, add_sub_add_comm,
          smul_add, Finset.sum_add_distrib]; all_goals abel)
    (by
      intro a x y
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelAntisym, modelBracketAt, WithLp.equiv_apply,
          WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.toLp_apply,
          PiLp.smul_apply, map_smul, smul_apply, ← smul_sub, ← Finset.smul_sum,
          smul_comm _ a, ← smul_add])
    (by
      intro x y z
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelAntisym, modelBracketAt, WithLp.equiv_apply,
          WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.toLp_apply,
          PiLp.add_apply, map_add, add_sub_add_comm,
          smul_add, Finset.sum_add_distrib]; all_goals abel)
    (by
      intro a x y
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;>
        simp only [modelRowsValue, modelAntisym, modelBracketAt, WithLp.equiv_apply,
          WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, PiLp.toLp_apply,
          PiLp.smul_apply, map_smul, ← smul_sub, ← Finset.smul_sum, smul_comm _ a,
          ← smul_add])).toContinuousBilinearMap

private theorem modelRows_read (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (sign : ℝ) (x y : Coordinate r 1) :
    modelRows r b sign x y = modelRowsValue r b sign x y := rfl

private theorem split_model_coefficient_memLp
    {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
    (a : P → Coordinate r 1) (ha : MemLp a 4 μ)
    (good : Set P) [DecidablePred (· ∈ good)] (hgood : MeasurableSet good) :
    let c := good.piecewise (fun q => modelRows r b 1 (a q)) (fun q => modelRows r b (-1) (a q));
    MemLp c 4 μ ∧
      ∃ C > (0 : ℝ), ∀ q, ‖c q‖ ≤ C * ‖a q‖ := by
  classical
  intro c
  let pos := modelRows r b 1
  let neg := modelRows r b (-1)
  let C := max ‖pos‖ ‖neg‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hbd (q : P) : ‖c q‖ ≤ C * ‖a q‖ := by
    by_cases hq : q ∈ good
    · change ‖if q ∈ good then pos (a q) else neg (a q)‖ ≤ _
      rw [ite_eq_left hq]
      apply (pos.le_opNorm (a q)).trans
      exact mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    · change ‖if q ∈ good then pos (a q) else neg (a q)‖ ≤ _
      rw [ite_eq_right hq]
      apply (neg.le_opNorm (a q)).trans
      exact mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
  have hc : AEStronglyMeasurable c μ := by
    exact ((pos.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self).piecewise hgood
      ((neg.continuous.comp_aestronglyMeasurable ha.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self)
  refine ⟨(ha.norm.const_smul C).mono' hc (.of_forall fun q => ?_), C, hC, hbd⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using hbd q

end FixedModelRows

section NativeCFCIdentity

set_option linter.style.haveILetI false in
private theorem bracket_in_CFC_fiber
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (q : ASDGeometry.Complement G)
      (C : ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q),
      (∀ (x y : ASDAdjoint.Fiber E q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (C x y) s =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y s) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x s)) →
      ∀ (r : ℕ) (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel) (x y : ASDAdjoint.Fiber E q),
        let f := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q b;
        f (C x y) = originalModelCFCCommutator r b (f x) (f y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro q C hC r b x y f
  change CFCMetricReadout.originalFiberIsometry ASDAdjoint.AdjointModel q b (C x y) = _
  simp only [f, original_actual_native_CFC_fiber_coefficients_equal_fixed_model_CFC E J r b q,
    originalModelCFCCommutator_full_value, ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  let U := J.unitaryFrame q q (mem_baseSet_trivializationAt _ _ q)
  let L := AdjointUnitaryConjugation.adjointConjugation E q U
  have he (a : ASDAdjoint.Fiber E q) :
      CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel q a = L a :=
    original_actual_native_adjoint_trivialization_equals_unitary_conjugation
      E J q q (mem_baseSet_trivializationAt _ _ q) a
  rw [he, he, he]
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (L (C x y)) =
    ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutator (L x) (L y))
  rw [originalModelCommutator_full_value]
  apply ContinuousLinearMap.ext
  intro s
  have hL (A : ASDAdjoint.Fiber E q) (z : ASDSectors.SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd _ (L A) z =
        U (ASDAdjoint.AdjointFiber.toEnd _ A (U.symm z)) :=
    DFunLike.congr_fun (congrFun
      (AdjointUnitaryConjugation.adjointConjugation_full_value E q U) A) z
  change ASDAdjoint.AdjointFiber.toEnd _ (L (C x y)) s =
      ASDAdjoint.AdjointFiber.toEnd _ (L x) (ASDAdjoint.AdjointFiber.toEnd _ (L y) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (L y) (ASDAdjoint.AdjointFiber.toEnd _ (L x) s)
  simp only [hL, LinearIsometryEquiv.symm_apply_apply]
  rw [hC, map_sub]

set_option linter.style.haveILetI false in
private theorem literal_model_rows
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    let P := ASDGeometry.Complement G;
    let F := ASDAdjoint.Fiber E;
    ∀ (C : ∀ q : P, F q →L[ℝ] F q →L[ℝ] F q),
      (∀ (q : P) (x y : F q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (C q x y) s =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y s) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x s)) →
      ∀ (r : ℕ) (basis : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
        (a b : ASDAdjoint.CovariantTensor E 1) (q : P),
        let val := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) =>
          CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel g q basis (T q);
        let tr : ASDAdjoint.CovariantTensor E 0 := fun z =>
          traceRow (C z) (CovariantSobolev.tangentFrame z)
            (CovariantSobolev.metricGram g z)⁻¹ (a z) (b z);
        let d : ASDClosedGraph.TwoForm E := fun z => exteriorRow (C z) (a z) (b z);
        modelRows r basis (preferredOrientationSign G q) (val 1 a) (val 1 b) =
          WithLp.toLp 2 (val 0 tr, val 2 (fun z =>
            (ASDClosedGraph.selfDualPart E g d z).toContinuousMultilinearMap)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro P F C hC r basis a b q val tr d
  let e := CovariantSobolev.metricFrame g q
  let I := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q basis
  have hslot (T : ASDAdjoint.CovariantTensor E 1) (i : Fin 4) :
      originalCFCCoefficientSlot r 1 (fun _ => i) (val 1 T) = I (T q ![e i]) := by
    apply PiLp.ext
    intro j
    have he : (fun _ : Fin 1 => e i) = ![e i] := by
      funext k
      have hk : k = 0 := Fin.eq_zero k
      subst k
      rfl
    change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel basis q
      (T q (fun _ : Fin 1 => e i)) j = _
    rw [he]
    rfl
  have hbil (i j : Fin 4) :
      modelBracketAt r basis (val 1 a) (val 1 b) i j =
        I (C q (a q ![e i]) (b q ![e j])) := by
    unfold modelBracketAt
    rw [hslot, hslot]
    exact (bracket_in_CFC_fiber E J q (C q) (hC q) r basis _ _).symm
  have hanti (i j : Fin 4) :
      modelAntisym r basis (val 1 a) (val 1 b) i j = I (d q ![e i,e j]) := by
    simp only [modelAntisym, hbil]
    change _ = I (exteriorRow (C q) (a q) (b q) ![e i,e j])
    rw [exteriorRow_read, map_sub]
  rw [modelRows_read]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · apply PiLp.ext
    intro idx
    change (∑ i : Fin 4, modelBracketAt r basis (val 1 a) (val 1 b) i i) idx.2 =
      I (tr q (fun j => e (idx.1 j))) idx.2
    simp only [hbil, ← map_sum]
    let T := bracketTensor (C q) (a q) (b q)
    have hT (x y : TangentSpace (𝓡 4) q) : T ![x,y] = C q (a q ![x]) (b q ![y]) := by
      change C q (oneSlot (a q) x) (oneSlot (b q) y) = _
      simp only [oneSlot_read]
    have hTrace := native_trace_on_metricFrame G g q T
    dsimp only at hTrace
    simp only [hT] at hTrace
    have ht (w : Fin 0 → TangentSpace (𝓡 4) q) : tr q w =
        ∑ i : Fin 4, C q (a q ![e i]) (b q ![e i]) := hTrace
    rw [ht]
  · apply PiLp.ext
    intro idx
    let t : Fin 2 → Fin 4 := idx.1
    have hw : (fun j : Fin 2 => e (t j)) = ![e (t 0),e (t 1)] := by
      funext j
      fin_cases j <;> simp
    change ((1 / 2 : ℝ) • (modelAntisym r basis (val 1 a) (val 1 b) (t 0) (t 1) +
      preferredOrientationSign G q • (∑ k : Fin 6,
        wedgeCoeff (unitVec (t 0)) (unitVec (t 1)) k •
          modelAntisym r basis (val 1 a) (val 1 b)
            (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
            (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))))) idx.2 =
      I ((ASDClosedGraph.selfDualPart E g d q) (fun j : Fin 2 => e (t j))) idx.2
    rw [hw]
    have hstar :
        ASDGeometry.hodgeAt G g q (d q) ![e (t 0),e (t 1)] =
          preferredOrientationSign G q • (∑ k : Fin 6,
            wedgeCoeff (unitVec (t 0)) (unitVec (t 1)) k •
              d q ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k)),
                e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k))]) :=
      native_hodge_on_metricFrame G g q (d q) (t 0) (t 1)
    have hstarI := congrArg (fun x : F q => I x) hstar
    simp only [map_smul, map_sum] at hstarI
    simp only [ASDClosedGraph.selfDualPart, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hanti, map_smul, map_add]
    rw [hstarI]

end NativeCFCIdentity

section NativeInput

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem original_body_eventually_mem {K : Representative} (disk : ImmersedDisk K)
    (q : Completion.Ambient disk) :
    ∀ᶠ n : ℕ in atTop, q ∈ originalCompletionCompactBody disk ((n : ℝ) + 3) := by
  induction q using Quotient.inductionOn with
  | h z =>
    cases z with
    | inl z =>
      exact .of_forall fun n => Or.inl ⟨z, rfl⟩
    | inr z =>
      obtain ⟨N, hN⟩ := exists_nat_ge z.2.val
      filter_upwards [eventually_ge_atTop N] with n hn
      exact Or.inr ⟨z, ⟨mem_univ _, hN.trans
        ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right (by norm_num)))⟩, rfl⟩

set_option linter.style.haveILetI false in
private theorem source_four_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let μ := S.measure;
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0;
    ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1)),
      (SX : Set (ASDLinearization.SourceSpace μ 1)) =
        ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
          μ S.reference S.nativeAdjoint 1 →
      let J := (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
          (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
        (0 : Fin 2)).comp SX.subtypeL;
      ∃ J₄ : SX →L[ℝ] Lp Z 4 μ, ∀ x, (fun q => J₄ x q) =ᵐ[μ] (fun q => J x q) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro μ Z SX hSX J
  obtain ⟨C, hC, hbd⟩ := same_original_raw_global_Sobolev_zeroJet_L4_bound S hS 1
  let ass (x : SX) :
      ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric μ S.reference.val.val
        S.nativeAdjoint 1 1 :=
    ⟨x.val, by
      change x.val ∈ ASDLinearization.SourceSet S.bundle S.adjoint S.atlas S.metricData.metric
        μ S.reference S.nativeAdjoint 1
      rw [← hSX]
      exact x.property⟩
  have hJ (x : SX) :
      eLpNorm (J x : P → Z) 4 μ ≤ ENNReal.ofReal (C.toReal * ‖x‖) := by
    have hx := hbd 1 le_rfl (ass x)
    change eLpNorm (J x : P → Z) 4 μ ≤ C * ENNReal.ofReal ‖x‖ at hx
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    exact hx
  have hm (x : SX) : MemLp (J x : P → Z) 4 μ :=
    (hJ x).trans_lt ENNReal.ofReal_lt_top
  refine ⟨liftFour μ J hm C.toReal ENNReal.toReal_nonneg hJ, fun x => ?_⟩
  exact (hm x).coeFn_toLp

end NativeInput

section NativeCoreComparison

private def nativeHodgeLinear
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) →ₗ[ℝ]
      (TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) where
  toFun := ASDGeometry.hodgeAt G g q
  map_add' := by
    intro x y
    ext w
    simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    ext w
    simp only [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply]
    simp only [← Finset.smul_sum, smul_comm _ t, RingHom.id_apply]

private def nativeSelfDualLinear
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) →ₗ[ℝ]
      (TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) :=
  (1 / 2 : ℝ) • (LinearMap.id + nativeHodgeLinear G g q F)

set_option linter.style.haveILetI false in
private theorem native_tensor_CFC_injective
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ),
      Function.Injective (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
        (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g q p A B h
  let bas : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (CFCMetricReadout.originalMetricONB g q).toBasis.map
      (PhysicalTangentMetric.PhysicalTangent.toNative g q)
  have hbas (i : Fin 4) : bas i = CovariantSobolev.metricFrame g q i := by
    simp [bas, CFCMetricReadout.originalMetricONB_full_value]
  let f := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ : Fin p => bas)
  intro a
  apply f.injective
  apply PiLp.ext
  intro i
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
      (A (fun j => bas (a j))) i =
    CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis q
      (B (fun j => bas (a j))) i
  have he := congrArg (fun z : EuclideanSpace ℝ ((Fin p → Fin 4) × Fin ASDDomains.coefficientDimension) =>
    z (a, i)) h
  simp only [hbas]
  exact he

set_option linter.style.haveILetI false in
private theorem equal_core_jets_give_same_weighted_derivative
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let φ := S.weight;
    let Core := ASDLinearization.InputCore E J S.atlas g S.measure S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g S.measure S.reference.val.val D 1 1;
    let physical := ASDLinearization.physicalVariation E J S.atlas g S.measure S.reference D 1 φ;
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
    ∀ b d : Core, jet b = jet d →
      ∀ᵐ q ∂S.measure, b.val.val q = d.val.val q ∧
        CovariantSobolev.jetAt ad g D.val (physical b) 1 q =
          CovariantSobolev.jetAt ad g D.val (physical d) 1 q := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D ad φ Core jet physical hφ b d heq
  let basis := ASDDomains.coefficientBasis
  let wd (c : Core) (i : Fin 2) :=
    CovariantSobolev.weightedJet ad g D.val basis (fun _ => 1) c.val.val i.val
  have hread (c : Core) (i : Fin 2) : (fun q => (jet c).ofLp i q) =ᵐ[S.measure] wd c i :=
    (c.val.property.2 i).coeFn_toLp
  have heta (i : Fin 2) : wd b i =ᵐ[S.measure] wd d i := by
    have h := hread b i
    rw [heq] at h
    exact h.symm.trans (hread d i)
  have hzero (c : Core) : wd c 0 = fun q => CFCMetricReadout.originalTensorReadout ad g q basis
      (c.val.val q) := by
    have h := original_smooth_native_jet_readout_is_actual_weighted_jet E J g
      S.reference.val.val D c.val.val c.val.property.1 0
    change CovariantSobolev.weightedJet ad g D.val basis (fun _ => 1) c.val.val 0 = _
    rw [← h, AdjointHigherCovariantJets.smoothJetTensor_zero]
    rfl
  have hone (c : Core) : wd c 1 = fun q => CFCMetricReadout.originalTensorReadout ad g q basis
      (AdjointHigherCovariantJets.smoothJetTensor E J g S.reference.val.val D c.val.val
        c.val.property.1 1 q) := by
    exact (original_smooth_native_jet_readout_is_actual_weighted_jet E J g
      S.reference.val.val D c.val.val c.val.property.1 1).symm
  have h₀ := heta 0
  have h₁ := heta 1
  rw [hzero, hzero] at h₀
  rw [hone, hone] at h₁
  filter_upwards [h₀, h₁] with q h₀q h₁q
  have hz : b.val.val q = d.val.val q :=
    native_tensor_CFC_injective E J g q 1 h₀q
  have hs := native_tensor_CFC_injective E J g q 2 h₁q
  have hj : CovariantSobolev.jetAt ad g D.val b.val.val 1 q =
      CovariantSobolev.jetAt ad g D.val d.val.val 1 q := by
    have hv := congrArg (fun t : ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) => ⇑t) hs
    exact (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g S.reference.val.val D
      b.val.val b.val.property.1 1 q).symm.trans (hv.trans
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g S.reference.val.val D
        d.val.val d.val.property.1 1 q))
  refine ⟨hz, ?_⟩
  funext w
  let Y : Fin 2 → CovariantSobolev.VectorField (n := 4) (M := P) :=
    fun i => FiberBundle.extend (Model 4) (w i)
  have hY (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p, Y i p⟩ : TangentBundle (𝓡 4) P)) q :=
    (FiberBundle.contMDiffAt_extend (k := 1) (𝓡 4) (Model 4) (w i)).mdifferentiableAt one_ne_zero
  have hφjet (c : Core) :=
    actual_covariant_tensor_step_weight_leibniz E J g S.reference.val.val D φ hφ
      1 c.val.val c.val.property.1 q Y hY
  change CovariantSobolev.covariantStep ad g D.val 1
      (fun X p => φ p • b.val.val p (fun j => X j p)) Y q =
    CovariantSobolev.covariantStep ad g D.val 1
      (fun X p => φ p • d.val.val p (fun j => X j p)) Y q
  rw [hφjet b, hφjet d, hz]
  congr 2
  exact congrFun hj w

set_option linter.style.haveILetI false in
private theorem actual_core_pair_sub_readout
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let D := S.nativeAdjoint;
    let ad := ASDAdjoint.AdjointModel;
    let φ := S.weight;
    let μ := S.measure;
    let TY := ASDLinearization.TargetSpace μ 1;
    let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
    let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
    let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
    let R := fun (y : TY) (q : P) => WithLp.toLp 2
      (y.ofLp.1.ofLp (0 : Fin 1) q, y.ofLp.2.ofLp (0 : Fin 1) q);
    (∀ q, 0 < φ q) → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ →
    ∀ (C : ∀ q : P, ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q),
      (∀ (q : P) (x y : ASDAdjoint.Fiber E q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (C q x y) s =
          ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y s) -
          ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x s)) →
      ∀ (a a₀ : ASDAdjoint.CovariantTensor E 1) (b : Core) (ya y₀ : TY),
      (jet b, ya) ∈ CG a → (jet b, y₀) ∈ CG a₀ →
        let diff : ASDAdjoint.CovariantTensor E 1 := fun q => a q - a₀ q;
        (fun q => R (ya - y₀) q) =ᵐ[μ] (fun q =>
          modelRows ASDDomains.coefficientDimension ASDDomains.coefficientBasis
            (preferredOrientationSign G q)
            (CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (diff q))
            ((jet b).ofLp (0 : Fin 2) q)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro E J g D ad φ μ TY Core jet CG R hpos hφ C hC a a₀ b ya y₀ hga hg₀ diff
  let var := ASDLinearization.physicalVariation E J S.atlas g μ S.reference D 1 φ
  let act := ASDLinearization.covariantAction E J g S.reference D
  let bas := ASDDomains.coefficientBasis
  let val (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (q : P) :=
    CFCMetricReadout.originalTensorReadout ad g q bas (T q)
  let tr : ASDAdjoint.CovariantTensor E 0 := fun q =>
    traceRow (C q) (CovariantSobolev.tangentFrame q) (CovariantSobolev.metricGram g q)⁻¹
      (diff q) (b.val.val q)
  let d : ASDClosedGraph.TwoForm E := fun q => exteriorRow (C q) (diff q) (b.val.val q)
  rcases hga with ⟨ba, ua, wa, ta, sa, fa, hba, rya, _, hta, hsa, hfa, hca, hpa⟩
  rcases hg₀ with ⟨b₀, u₀, w₀, t₀, s₀, f₀, hb₀, ry₀, _, ht₀, hs₀, hf₀, hc₀, hp₀⟩
  have ha := equal_core_jets_give_same_weighted_derivative S hφ ba b hba.symm
  have h₀ := equal_core_jets_give_same_weighted_derivative S hφ b₀ b hb₀.symm
  have hb : (fun q => (jet b).ofLp (0 : Fin 2) q) =ᵐ[μ] val 1 b.val.val := by
    have h := (b.val.property.2 (0 : Fin 2)).coeFn_toLp
    have he := original_smooth_native_jet_readout_is_actual_weighted_jet E J g S.reference.val.val
      D b.val.val b.val.property.1 0
    rw [AdjointHigherCovariantJets.smoothJetTensor_zero] at he
    exact h.trans (Eventually.of_forall (congrFun he.symm))
  have to_read (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g bas (fun _ => 1) T q = val p T q := by
    simp [CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout, val]
  change ya = WithLp.toLp 2 (ua.val, wa.val) at rya
  change y₀ = WithLp.toLp 2 (u₀.val, w₀.val) at ry₀
  rw [rya, ry₀]
  filter_upwards [ha, h₀, hb, hfa, hf₀, hca, hc₀, hpa, hp₀, hta, ht₀, hsa, hs₀,
    Lp.coeFn_sub (ua.val.ofLp (0 : Fin 1)) (u₀.val.ofLp (0 : Fin 1)),
    Lp.coeFn_sub (wa.val.ofLp (0 : Fin 1)) (w₀.val.ofLp (0 : Fin 1))] with
    q ha h₀ hbq hfa hf₀ hca hc₀ hpa hp₀ hta ht₀ hsa hs₀ hl₀ hl₂
  let eqV (s : E.Fiber q) : ASDAdjoint.Fiber E q →L[ℝ] E.Fiber q :=
    (ContinuousLinearMap.apply ℝ (E.Fiber q) s).comp (ASDAdjoint.AdjointFiber.realEndInclusion _)
  let v : Fin 4 → TangentSpace (𝓡 4) q := CovariantSobolev.tangentFrame q
  let Tan := TangentSpace (𝓡 4) q
  have hact (x y : Tan) (s : E.Fiber q) :
      act a (var ba) q x y s - act a₀ (var b₀) q x y s =
        eqV s (φ q • C q (diff q ![x]) (b.val.val q ![y])) := by
    have h1 (z : ASDAdjoint.CovariantTensor E 1) (e : Core) :
        eqV s (C q (z q ![x]) (var e q ![y])) =
          act z (var e) q x y s -
            ASDAdjoint.AdjointFiber.toEnd _
              (CovariantSobolev.jetAt ad g D.val (var e) 1 q ![x,y]) s := by
      change ASDAdjoint.AdjointFiber.toEnd _ (C q (z q ![x]) (var e q ![y])) s = _
      rw [hC]
      unfold act ASDLinearization.covariantAction
      abel
    calc
      _ = eqV s (C q (a q ![x]) (var ba q ![y]) - C q (a₀ q ![x]) (var b₀ q ![y])) := by
        rw [map_sub, h1, h1, ha.2, h₀.2]
        abel
      _ = _ := by
        change eqV s (C q (a q ![x]) ((φ q • ba.val.val q) ![y]) -
          C q (a₀ q ![x]) ((φ q • b₀.val.val q) ![y])) =
          eqV s (φ q • C q ((a q - a₀ q) ![x]) (b.val.val q ![y]))
        simp only [ha.1, h₀.1, smul_apply, sub_apply, map_smul, map_sub, smul_sub]
  have htr : ta q - t₀ q = φ q • tr q := by
    apply ContinuousMultilinearMap.ext
    intro w
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    change eqV s (ta q 0 - t₀ q 0) = eqV s (φ q • (tr q 0))
    rw [map_sub]
    change ASDAdjoint.AdjointFiber.toEnd _ (ta q 0) s - ASDAdjoint.AdjointFiber.toEnd _ (t₀ q 0) s = _
    have hz : (0 : Fin 0 → Tan) = Fin.elim0 := Subsingleton.elim _ _
    rw [hz, hca s, hc₀ s]
    let weight (i j : Fin 4) : ℝ := (CovariantSobolev.metricGram g q)⁻¹ i j
    let Aa (i j : Fin 4) := act a (var ba) q (v i) (v j) s
    let A₀ (i j : Fin 4) := act a₀ (var b₀) q (v i) (v j) s
    let comm (i j : Fin 4) := C q (diff q ![v i]) (b.val.val q ![v j])
    change (∑ i : Fin 4, ∑ j : Fin 4, weight i j • Aa i j) -
        (∑ i : Fin 4, ∑ j : Fin 4, weight i j • A₀ i j) =
      eqV s (φ q • (∑ i : Fin 4, ∑ j : Fin 4, weight i j • comm i j))
    calc
      _ = ∑ i : Fin 4, ∑ j : Fin 4, weight i j • (Aa i j - A₀ i j) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
      _ = ∑ i : Fin 4, ∑ j : Fin 4, weight i j • eqV s (φ q • comm i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun x : E.Fiber q => weight i j • x) (hact (v i) (v j) s)
      _ = _ := by simp only [map_smul, map_sum, Finset.smul_sum, smul_comm _ (φ q)]
  have hfd : fa q - f₀ q = φ q • d q := by
    apply ContinuousAlternatingMap.ext
    intro w
    have hw : w = ![w 0,w 1] := by
      funext k
      fin_cases k <;> simp
    rw [hw]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    change eqV s (fa q ![w 0,w 1] - f₀ q ![w 0,w 1]) =
      eqV s (φ q • exteriorRow (C q) (diff q) (b.val.val q) ![w 0,w 1])
    rw [map_sub, exteriorRow_read, smul_sub, map_sub]
    change ASDAdjoint.AdjointFiber.toEnd _ (fa q ![w 0,w 1]) s -
      ASDAdjoint.AdjointFiber.toEnd _ (f₀ q ![w 0,w 1]) s = _
    rw [hfa, hf₀, ← hact, ← hact]
    abel
  have hsr : sa q - s₀ q = φ q • (ASDClosedGraph.selfDualPart E g d q).toContinuousMultilinearMap := by
    rw [hpa, hp₀]
    have hsd := congrArg (nativeSelfDualLinear G g q (ASDAdjoint.Fiber E q)) hfd
    rw [map_sub, map_smul] at hsd
    exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap hsd
  have hdiff (p : ℕ) (A B T : ASDAdjoint.CovariantTensor E p)
      (f f₀ : CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0)
      (ha : CovariantWeakSobolev.weightedTensor ad g bas (fun _ => 1) A q = φ q • f)
      (hb : CovariantWeakSobolev.weightedTensor ad g bas (fun _ => 1) B q = φ q • f₀)
      (h : A q - B q = φ q • T q) :
      f - f₀ = val p T q := by
    apply smul_right_injective _ (ne_of_gt (hpos q))
    change φ q • (f - f₀) = φ q • val p T q
    rw [smul_sub, ← ha, ← hb, to_read, to_read]
    let L := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ad g q bas
    change L (A q) - L (B q) = φ q • L (T q)
    exact (map_sub L _ _).symm.trans ((congrArg L h).trans (map_smul L _ _))
  have h0 := hdiff 0 ta t₀ tr _ _ hta ht₀ htr
  have h2 := hdiff 2 sa s₀ (fun z => (ASDClosedGraph.selfDualPart E g d z).toContinuousMultilinearMap)
    _ _ hsa hs₀ hsr
  change ua.val.ofLp (0 : Fin 1) q - u₀.val.ofLp (0 : Fin 1) q = val 0 tr q at h0
  change wa.val.ofLp (0 : Fin 1) q - w₀.val.ofLp (0 : Fin 1) q =
    val 2 (fun z => (ASDClosedGraph.selfDualPart E g d z).toContinuousMultilinearMap) q at h2
  change WithLp.toLp 2 (((ua.val.ofLp (0 : Fin 1) - u₀.val.ofLp (0 : Fin 1)) q),
    ((wa.val.ofLp (0 : Fin 1) - w₀.val.ofLp (0 : Fin 1)) q)) =
      modelRows ASDDomains.coefficientDimension bas (preferredOrientationSign G q)
        (val 1 diff q) ((jet b).ofLp (0 : Fin 2) q)
  rw [hl₀, hl₂, Pi.sub_apply, Pi.sub_apply, h0, h2, hbq]
  exact (literal_model_rows E J g C hC ASDDomains.coefficientDimension bas diff b.val.val q).symm

end NativeCoreComparison

private def the_original_frozen_native_graph_difference_is_its_actual_compact_zeroth_order_mapExpected : Prop :=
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
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let μ := S.measure;
  let D := S.nativeAdjoint;
  let φ := S.weight;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P,
    @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
    @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
    @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
    @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Z := fun p : ℕ => CovariantSobolev.JetValue (n := 4)
    (r := ASDDomains.coefficientDimension) p 0;
  let val := fun (p : ℕ) (b : Tensor p) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
      ASDDomains.coefficientBasis (b q) : Z p);
  let SX₀ := ASDLinearization.SourceSpace μ 1;
  let TY₀ := ASDLinearization.TargetSpace μ 1;
  let Y := WithLp 2 (Lp (Z 0) 2 μ × Lp (Z 2) 2 μ);
  let ZY := WithLp 2 (Z 0 × Z 2);
  let Core := ASDLinearization.InputCore E J S.atlas g μ S.reference D 1;
  let jet := ASDDomains.jetMap E J S.atlas g μ S.reference.val.val D 1 1;
  let CG := ASDLinearization.CoreGraph E J S.atlas g μ S.reference D 1 φ;
  0 < ν → S.GeometryConditions → 1 ≤ S.order →
  S.EndWeightConditions (fun e : Bool => e = false) →
  ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ → (∀ q : P, 0 < φ q) →
  ∀ (a : Tensor 1) (aH : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val D 1 S.order),
    ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D 1 S.order φ aH a →
    ∀ (freeze : P → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ freeze →
      (∀ q : P, 0 ≤ freeze q ∧ freeze q ≤ 1) →
      let a₀ : Tensor 1 := fun q => freeze q • a q;
      let diff : Tensor 1 := fun q => a q - a₀ q;
      ∀ (SX : Submodule ℝ SX₀) (TY : Submodule ℝ TY₀)
        (Pa P₀ : SX →L[ℝ] TY),
        ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a SX TY Pa →
        ASDLinearization.Realizes E J S.atlas g μ S.reference D 1 φ a₀ SX TY P₀ →
        (∀ b : Core, ∃ ya y₀ : TY₀, (jet b, ya) ∈ CG a ∧ (jet b, y₀) ∈ CG a₀) →
        let Jx := (PiLp.proj (p := 2) (𝕜 := ℝ)
          (β := fun j : Fin 2 => Lp (CovariantSobolev.JetValue (n := 4)
            (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ)
          (0 : Fin 2)).comp SX.subtypeL;
        let R := fun (y : TY) (q : P) => WithLp.toLp 2
          (y.val.ofLp.1.ofLp (0 : Fin 1) q, y.val.ofLp.2.ofLp (0 : Fin 1) q);
        let A := fun n : ℕ => originalCompletionCompactBody disk ((n : ℝ) + 3);
        let B := fun n : ℕ => (fun q : P => q.val) ⁻¹' A n;
        ∃ (bracket : ∀ q : P, ASDAdjoint.Fiber E q →L[ℝ]
              ASDAdjoint.Fiber E q →L[ℝ] ASDAdjoint.Fiber E q)
          (coeff : P → Z 1 →L[ℝ] ZY) (Dfreeze : SX →L[ℝ] TY),
          (∀ (q : P) (x y : ASDAdjoint.Fiber E q) (s : E.Fiber q),
            ASDAdjoint.AdjointFiber.toEnd _ (bracket q x y) s =
              ASDAdjoint.AdjointFiber.toEnd _ x (ASDAdjoint.AdjointFiber.toEnd _ y s) -
              ASDAdjoint.AdjointFiber.toEnd _ y (ASDAdjoint.AdjointFiber.toEnd _ x s)) ∧
          (∀ (b : Tensor 1) (q : P),
            let c := fun (X Y : Tan q) => bracket q (diff q ![X]) (b q ![Y]);
            let trace := ∑ i : Fin 4, ∑ j : Fin 4,
                ((CovariantSobolev.metricGram g q)⁻¹ i j) •
                  c (CovariantSobolev.tangentFrame q i) (CovariantSobolev.tangentFrame q j);
            ∃ (r0 : Tensor 0) (F : ASDClosedGraph.TwoForm E),
              r0 q 0 = trace ∧ (∀ (X Y : Tan q), F q ![X,Y] = c X Y - c Y X) ∧
              coeff q (val 1 b q) = WithLp.toLp 2
                (val 0 r0 q, val 2 (fun p => (ASDClosedGraph.selfDualPart E g F p).toContinuousMultilinearMap) q)) ∧
          MemLp coeff 4 μ ∧
          (∃ C > (0 : ℝ), ∀ᵐ q ∂μ, ‖coeff q‖ ≤ C * ‖val 1 diff q‖) ∧
          Dfreeze = Pa - P₀ ∧ IsCompactOperator (Dfreeze : SX → TY) ∧
          (∀ x : SX, R (Dfreeze x) =ᵐ[μ] fun q => coeff q (Jx x q)) ∧
          ∃ (jK : ℕ → SX →L[ℝ] Lp (Z 1) 2 μ)
            (M : ℕ → Lp (Z 1) 2 μ →L[ℝ] Y) (out : SX →L[ℝ] Y),
            (∀ n, IsCompactOperator (jK n : SX → Lp (Z 1) 2 μ) ∧
              ∀ x : SX, (fun q => jK n x q) =ᵐ[μ] (B n).indicator (fun q => Jx x q)) ∧
            (∀ n x, (fun q => WithLp.toLp 2 ((M n x).ofLp.1 q, (M n x).ofLp.2 q)) =ᵐ[μ]
              (fun q => if ‖coeff q‖ ≤ (n : ℝ) + 1 then coeff q (x q) else 0)) ∧
            (∀ x : SX, (fun q => WithLp.toLp 2 ((out x).ofLp.1 q, (out x).ofLp.2 q)) =ᵐ[μ]
              R (Dfreeze x)) ∧
            Tendsto (fun n => (M n).comp (jK n)) atTop (𝓝 out)

set_option linter.style.haveILetI false in
theorem the_original_frozen_native_graph_difference_is_its_actual_compact_zeroth_order_map :
    the_original_frozen_native_graph_difference_is_its_actual_compact_zeroth_order_mapExpected := by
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
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro E J g μ D φ ad Tan Adj AdjV AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    Tensor Z val SX₀ TY₀ Y ZY Core jet CG hν hGeom hOrd hWt hφ hpos a aH ha
    freeze hfreeze hFreeze a₀ diff SX TY Pa P₀ hPa hP₀ hCore Jx R A B
  obtain ⟨bracket, hBracket, _, _⟩ :=
    OriginalASDLinearizationHasItsActualPointwiseNativeRows.the_original_weighted_variation_has_actual_trace_and_exterior_rows_on_its_core S
  obtain ⟨C, hC, hBound⟩ := same_original_raw_global_weighted_physical_L4_bound S hGeom hWt 1
  have hAlp : MemLp (val 1 a) 4 μ :=
    (hBound S.order hOrd aH a ha).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
  have hDiffEq : val 1 diff = fun q => (1 - freeze q) • val 1 a q := by
    funext q
    change CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis
      (a q - freeze q • a q) = _
    simp only [map_sub, map_smul, sub_smul, one_smul, val]
    rfl
  have hDiff : MemLp (val 1 diff) 4 μ := by
    rw [hDiffEq]
    apply hAlp.mono
      ((continuous_const.sub hfreeze.continuous).aestronglyMeasurable.smul hAlp.aestronglyMeasurable)
    apply Eventually.of_forall
    intro q
    change ‖(1 - freeze q) • val 1 a q‖ ≤ ‖val 1 a q‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hFreeze q).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 (hFreeze q).1)
  let good : Set P := {q | 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q)}
  have hGood : MeasurableSet good :=
    measurable_preferred_orientation G (fun p => (hFrames p).2.2.2)
  let bas := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let coeff : P → Z 1 →L[ℝ] ZY := good.piecewise
    (fun q => modelRows r bas 1 (val 1 diff q)) (fun q => modelRows r bas (-1) (val 1 diff q))
  have hcoeff (q : P) :
      coeff q = modelRows r bas (preferredOrientationSign G q) (val 1 diff q) := by
    by_cases hq : q ∈ good
    · have hp : 0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) := hq
      simp [coeff, hq, preferredOrientationSign, hp]
    · have hp : ¬0 < ASDGeometry.orientationForm G q (ASDGeometry.tangentFrame G q) := hq
      simp [coeff, hq, preferredOrientationSign, hp]
  obtain ⟨hLp, Cb, hCb, hNorm⟩ := split_model_coefficient_memLp μ r bas _ hDiff good hGood
  let Dfreeze : SX →L[ℝ] TY := Pa - P₀
  obtain ⟨J₄, hJ₄⟩ := source_four_bound S hGeom SX hPa.1
  have hA (n : ℕ) : IsCompact (A n) := original_completion_compact_body_isCompact disk _
  have hB (n : ℕ) : MeasurableSet (B n) := by
    have hclosed : IsClosed (B n) := (hA n).isClosed.preimage continuous_subtype_val
    exact hclosed.measurableSet
  have hEx (q : P) : ∀ᶠ n in atTop, q ∈ B n := original_body_eventually_mem disk q.val
  have hJK (n : ℕ) :=
    OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich.the_same_original_order_one_source_has_compact_native_zero_read_on_every_physical_compact
      S hν hGeom SX hPa.1 (A n) (hA n)
  choose jK _hjNorm hjComp hjRead using hJK
  obtain ⟨M, out, hM, hOut, hOutCompact, hlim⟩ :=
    compact_multiplication μ coeff hLp Jx J₄ hJ₄ B hB hEx jK hjComp hjRead
  have hSX : (SX : Set SX₀) = closure (range jet) := hPa.1
  let lift (b : Core) : SX := ⟨jet b, by
    change jet b ∈ (SX : Set SX₀)
    rw [hSX]
    exact subset_closure (mem_range_self b)⟩
  have hDense : DenseRange lift := dense_core_map jet SX hSX
  let I := nativeTargetEquiv μ
  let read : SX →L[ℝ] Y :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.comp (TY.subtypeL.comp Dfreeze)
  have hread (x : SX) : (fun q => WithLp.toLp 2 ((read x).ofLp.1 q, (read x).ofLp.2 q)) =
      R (Dfreeze x) := rfl
  have hOn (b : Core) : out (lift b) = read (lift b) := by
    obtain ⟨ya, y₀, ha, h₀⟩ := hCore b
    have hYa : (Pa (lift b)).val = ya := by
      have h : (jet b, ya) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D 1 φ a :=
        subset_closure ha
      rw [← hPa.2.2.2.2] at h
      rcases h with ⟨x, hx⟩
      have hx' : x = lift b := Subtype.ext (congrArg Prod.fst hx)
      simpa only [hx'] using congrArg Prod.snd hx
    have hY₀ : (P₀ (lift b)).val = y₀ := by
      have h : (jet b, y₀) ∈ ASDLinearization.ClosedGraph E J S.atlas g μ S.reference D 1 φ a₀ :=
        subset_closure h₀
      rw [← hP₀.2.2.2.2] at h
      rcases h with ⟨x, hx⟩
      have hx' : x = lift b := Subtype.ext (congrArg Prod.fst hx)
      simpa only [hx'] using congrArg Prod.snd hx
    have eq₀ (q : P) : R (Dfreeze (lift b)) q = WithLp.toLp 2
        ((ya - y₀).ofLp.1.ofLp (0 : Fin 1) q, (ya - y₀).ofLp.2.ofLp (0 : Fin 1) q) := by
      change WithLp.toLp 2
        ((((Pa (lift b)).val - (P₀ (lift b)).val).ofLp.1.ofLp (0 : Fin 1)) q,
         (((Pa (lift b)).val - (P₀ (lift b)).val).ofLp.2.ofLp (0 : Fin 1)) q) = _
      rw [hYa, hY₀]
    have hdiff := actual_core_pair_sub_readout S hpos hφ bracket hBracket a a₀ b ya y₀ ha h₀
    have hEq : (fun q => WithLp.toLp 2 ((out (lift b)).ofLp.1 q, (out (lift b)).ofLp.2 q))
        =ᵐ[μ] (fun q => WithLp.toLp 2 ((read (lift b)).ofLp.1 q, (read (lift b)).ofLp.2 q)) := by
      rw [hread]
      filter_upwards [hOut (lift b), hdiff] with q hO hd
      rw [hO, eq₀, hd, hcoeff]
      rfl
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · exact Lp.ext (hEq.mono (fun q h => congrArg (fun z : ZY => z.ofLp.1) h))
    · exact Lp.ext (hEq.mono (fun q h => congrArg (fun z : ZY => z.ofLp.2) h))
  have hSame : out = read := by
    have hclosed : IsClosed {x | out x = read x} := isClosed_eq out.continuous read.continuous
    apply ContinuousLinearMap.ext
    intro x
    exact closure_minimal (range_subset_iff.mpr hOn) hclosed (hDense x)
  have hCompact : IsCompactOperator (Dfreeze : SX → TY) :=
    targetRead_compact I TY hPa.2.2.2.1 Dfreeze out hSame hOutCompact
  refine ⟨bracket, coeff, Dfreeze, hBracket, ?_, hLp,
    ⟨Cb, hCb, .of_forall hNorm⟩, rfl, hCompact, ?_, jK, M, out,
    fun n => ⟨hjComp n, hjRead n⟩, hM, ?_, hlim⟩
  · intro b q c trace
    let r₀ : Tensor 0 := fun z => traceRow (bracket z) (CovariantSobolev.tangentFrame z)
      (CovariantSobolev.metricGram g z)⁻¹ (diff z) (b z)
    let F : ASDClosedGraph.TwoForm E := fun z => exteriorRow (bracket z) (diff z) (b z)
    refine ⟨r₀, F, rfl, exteriorRow_read _ _ _, ?_⟩
    rw [hcoeff]
    exact literal_model_rows E J g bracket hBracket r bas diff b q
  · intro x
    have h := hOut x
    rw [hSame, hread] at h
    exact h
  · intro x
    rw [hSame, hread]

end KnotHolonomy.ProofExecution20261113.OriginalASDFrozenConnectionHasTheSameCompactNativeGraphDifference
