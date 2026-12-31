import KnotHolonomy.ProofExecution20261113.OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalLocalStrongPhysicalWordsAreAnAlgebraAtEveryOrderOnNormalizedGaugeWindows
set_option maxHeartbeats 760000000
set_option maxRecDepth 146000
def KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts.StrongReadAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (x : V) (f : ℕ → V → E) : Prop :=
  ∀ L : E →L[ℝ] C, StrongColorAt k x (fun n z => L (f n z))

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts

private def readScalar : C →L[ℝ] ℝ := EuclideanSpace.proj (0, 0)

private def encode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} (b : Module.Basis ι ℝ E) (i : ι) : E →L[ℝ] C :=
  (b.coord i).toContinuousLinearMap.smulRight (EuclideanSpace.single (0, 0) 1)

private theorem decode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} (b : Module.Basis ι ℝ E) (i : ι) (u : E) :
    readScalar (encode b i u) = b.repr u i := by
  have h : readScalar (EuclideanSpace.single (0, 0) 1) = 1 := by
    change (EuclideanSpace.single (0, 0) (1 : ℝ) : C) (0, 0) = 1
    simp
  rw [encode, ContinuousLinearMap.smulRight_apply, map_smul, h, smul_eq_mul, mul_one]
  rfl

private def pairCoeff : C →L[ℝ] C →L[ℝ] C →L[ℝ] C :=
  (ContinuousLinearMap.smulRightL ℝ C (C →L[ℝ] C) readScalar).comp
    (ContinuousLinearMap.smulRightL ℝ C C readScalar)

private theorem pairCoeff_eval (c u v : C) :
    pairCoeff c u v = readScalar u • readScalar v • c := by
  rfl

private theorem expand_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ E) (A : E →L[ℝ] C) (u : E) :
    (∑ i, b.repr u i • A (b i)) = A u := by
  simpa only [map_sum, map_smul] using congrArg A (b.sum_repr u)

theorem local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation :
  ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : ℕ → V → E),
      StrongReadAt k x f → (∀ᶠ z in 𝓝 x, ∀ n, f n z = g n z) → StrongReadAt k x g) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E),
      StrongReadAt k x (fun _ _ => b)) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (A : E →L[ℝ] F) (f : ℕ → V → E),
      StrongReadAt k x f → StrongReadAt k x (fun n z => A (f n z))) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type} [Fintype ι] (f : ι → ℕ → V → E),
      (∀ i, StrongReadAt k x (f i)) → StrongReadAt k x (fun n z => ∑ i, f i n z)) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : ℕ → V → E) (g : ℕ → V → F)
      (U : Set V) (T : V → E →L[ℝ] F →L[ℝ] G),
      StrongReadAt k x f → StrongReadAt k x g →
      IsOpen U → x ∈ U → ContDiffOn ℝ ∞ T U →
      StrongReadAt k x (fun n z => T z (f n z) (g n z)) := by
  intro k x hx
  obtain ⟨_, hcongr, hconst, hsum, hprod⟩ :=
    bounded_continuous_strong_color_germs_allow_restriction_finite_sums_and_smooth_bilinear_products
      k x hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ f g hf he L
    refine hcongr _ _ (hf L) ?_
    filter_upwards [he] with z hz
    exact fun n => congrArg L (hz n)
  · intro E _ _ b L
    exact hconst (L b)
  · intro E _ _ F _ _ A f hf L
    exact hf (L.comp A)
  · intro E _ _ ι _ f hf L
    refine hcongr _ _ (hsum (fun i n z => L (f i n z)) (fun i => hf i L)) ?_
    exact Eventually.of_forall fun z n => (map_sum L (fun i => f i n z) Finset.univ).symm
  · intro E _ _ _ F _ _ _ G _ _ f g U T hf hg hU hxU hT L
    let b := Module.finBasis ℝ E
    let d := Module.finBasis ℝ F
    let Q := fun i j (z : V) => pairCoeff (L (T z (b i) (d j)))
    let w := fun i j (n : ℕ) (z : V) =>
      Q i j z (encode b i (f n z)) (encode d j (g n z))
    have hw : ∀ i j, StrongColorAt k x (w i j) := by
      intro i j
      refine hprod _ _ U (Q i j) (hf (encode b i)) (hg (encode d j)) hU hxU ?_
      have ht : ContDiffOn ℝ ∞ (fun z => T z (b i) (d j)) U :=
        (hT.clm_apply contDiffOn_const).clm_apply contDiffOn_const
      have hp : ContDiff ℝ ∞ (fun c : C => pairCoeff c) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C) (F := C →L[ℝ] C →L[ℝ] C) pairCoeff
      have hl : ContDiff ℝ ∞ (fun u : G => L u) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := G) (F := C) L
      exact hp.comp_contDiffOn (hl.comp_contDiffOn ht)
    refine hcongr _ _ (hsum (fun i n z => ∑ j, w i j n z)
      (fun i => hsum (w i) (hw i))) ?_
    refine Eventually.of_forall fun z n => ?_
    simp only [w, Q, pairCoeff_eval, decode, ← Finset.smul_sum]
    refine Eq.trans ?_ (expand_read b (L.comp ((T z).flip (g n z))) (f n z))
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun c : C => b.repr (f n z) i • c)
      (expand_read d (L.comp (T z (b i))) (g n z))

end KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
