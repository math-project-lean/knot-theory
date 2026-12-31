import KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator

noncomputable section
open Bundle Manifold Set MeasureTheory Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open scoped Manifold ContDiff Topology MatrixOrder Matrix.Norms.L2Operator BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2511 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let E := fun q : P => CovariantSobolev.metricFrame g q
    ActualSourceFrameReads S →
    ∀ (U : TopologicalSpace.Opens P) (m : ℕ)
      (V : ∀ i : Fin m, (q : U) → TangentSpace (𝓡 4) q.val),
      (∀ i, Continuous (fun q : U => (⟨q.val, V i q⟩ : TangentBundle (𝓡 4) P))) →
      ∃ c : P → Fin m → Fin 4 → ℝ,
        (∀ i j, Measurable (fun q => c q i j)) ∧
        (∀ q, q ∉ (U : Set P) → ∀ i j, c q i j = 0) ∧
        (∀ (q : U) i j, c q.val i j = g.tensor q.val (V i q) (E q.val j)) ∧
        (∀ (q : U) i, V i q = ∑ j : Fin 4, c q.val i j • E q.val j) ∧
        (∀ (q : U) i k, g.tensor q.val (V i q) (V k q) =
          ∑ j : Fin 4, c q.val i j * c q.val k j) ∧
        ((∀ (q : U) i, g.tensor q.val (V i q) (V i q) ≤ 1) →
          ∀ q i j, |c q i j| ≤ 1)

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric

local instance realFourMatrixMeasurableSpace : MeasurableSpace (Matrix (Fin 4) (Fin 4) ℝ) :=
  inferInstanceAs (MeasurableSpace (Fin 4 → Fin 4 → ℝ))

set_option linter.style.haveILetI false in
/-- Read the actual preferred tangent coordinates of a continuous local section. -/
private theorem preferredCoordinates_measurable
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (U : TopologicalSpace.Opens M) (v : (q : U) → TangentSpace (𝓡 4) q.val)
    (hv : Continuous (fun q : U => (⟨q.val, v q⟩ : TangentBundle (𝓡 4) M)))
    (hframe : ∀ a : M,
      @Measurable M (Model 4 →L[ℝ] Model 4) ‹MeasurableSpace M› (borel (Model 4 →L[ℝ] Model 4))
        (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := M)) a).symmL ℝ q))) :
    @Measurable U (Model 4) _ (borel (Model 4))
      (fun q => CovariantSobolev.tangentCoordinates q.val (v q)) := by
  let F := Model 4
  let Tan := TangentSpace (𝓡 4) (M := M)
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  letI : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  let patches (n : ℕ) : Set U := (Subtype.val : U → M) ⁻¹'
    CountableChartCover.patches (H := F) (F := F) (V := Tan) n
  let read (q : U) := CovariantSobolev.tangentCoordinates q.val (v q)
  have hCover (q : U) : ∃ n, q ∈ patches n :=
    CountableChartCover.patches_cover (H := F) (F := F) (V := Tan) q.val
  have hMeas (n : ℕ) : MeasurableSet (patches n) :=
    measurable_subtype_coe (CountableChartCover.patches_measurable (H := F) (F := F) (V := Tan) n)
  have hPatch (n : ℕ) : CountableBorelPatch.LocalMeasurable (patches n) read := by
    change Measurable (fun q : patches n => read q.val)
    cases hCenter : CountableChartCover.centers (H := F) (F := F) (V := Tan) n with
    | none =>
      have hEmpty (q : patches n) : False := by
        have hq := q.property
        simp only [patches, Set.mem_preimage, CountableChartCover.patches, hCenter, Set.mem_empty_iff_false] at hq
      letI : IsEmpty (patches n) := ⟨hEmpty⟩
      exact measurable_of_empty _
    | some a =>
      let e := trivializationAt F Tan a
      have hBase (q : patches n) : q.val.val ∈ e.baseSet := by
        have hq : q.val.val ∈ (chartAt F a).source ∩ e.baseSet := by
          simpa only [patches, Set.mem_preimage, CountableChartCover.patches, hCenter,
            CountableChartCover.neighborhood] using q.property
        exact hq.2
      let fixed (q : patches n) := e.continuousLinearMapAt ℝ q.val.val (v q.val)
      have hFixed : Continuous fixed := by
        have he : fixed = fun q : patches n => (e (⟨q.val.val, v q.val⟩ : TotalSpace F Tan)).2 :=
          funext fun q => e.continuousLinearMapAt_apply_of_mem ℝ (hBase q) (v q.val)
        rw [he]
        exact (e.continuousOn.comp_continuous (hv.comp continuous_subtype_val)
          (fun q => e.mem_source.mpr (hBase q))).snd
      let transition (q : patches n) :=
        ((trivializationAt F Tan q.val.val).continuousLinearMapAt ℝ q.val.val).comp
          (e.symmL ℝ q.val.val)
      have hTransition : Measurable transition :=
        (hframe a).comp (measurable_subtype_coe.comp measurable_subtype_coe)
      have hEval : Measurable (fun q : patches n => transition q (fixed q)) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.measurable.comp
          (hTransition.prodMk hFixed.measurable)
      have hRead (q : patches n) : read q.val = transition q (fixed q) := by
        dsimp only [transition, fixed, ContinuousLinearMap.comp_apply]
        rw [e.symmL_continuousLinearMapAt (hBase q)]
        change (trivializationAt F Tan q.val.val).continuousLinearEquivAt ℝ q.val.val
          (mem_baseSet_trivializationAt _ _ _) (v q.val) = _
        exact congrFun ((trivializationAt F Tan q.val.val).coe_continuousLinearEquivAt_eq
          (R := ℝ) (mem_baseSet_trivializationAt _ _ _)) (v q.val)
      simpa only [← hRead] using hEval
  exact CountableBorelPatch.patch_measurable patches hCover hMeas (fun _ => read) hPatch

/-- The actual metric coefficient is a finite contraction of the original Gram,
its inverse square root, and the preferred tangent coordinates. -/
private theorem metricFrame_coefficient_formula
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (q : M) (x : TangentSpace (𝓡 4) q) (j : Fin 4) :
    g.tensor q x (CovariantSobolev.metricFrame g q j) =
      ∑ a : Fin 4, ∑ b : Fin 4, (CovariantSobolev.tangentCoordinates q x) a *
        (CovariantSobolev.metricGram g q a b) * ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ b j) := by
  let z := CovariantSobolev.tangentCoordinates q x
  have hx : (∑ a : Fin 4, z a • CovariantSobolev.tangentFrame q a) = x := by
    have h := congrArg (CovariantSobolev.tangentCoordinates q).symm
      ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr z)
    simpa only [map_sum, map_smul, CovariantSobolev.tangentFrame, EuclideanSpace.basisFun_repr, z,
      ContinuousLinearEquiv.symm_apply_apply] using h
  calc
    _ = g.tensor q (∑ a : Fin 4, z a • CovariantSobolev.tangentFrame q a)
          (∑ b : Fin 4, ((CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹ b j) •
            CovariantSobolev.tangentFrame q b) := by
      rw [hx]
      rfl
    _ = _ := by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        CovariantSobolev.metricGram, z]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- The original CFC frame gives reconstruction and Parseval in the given metric. -/
private theorem metricFrame_identities
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (q : M) :
    (∀ x : TangentSpace (𝓡 4) q, x = ∑ j : Fin 4,
      g.tensor q x (CovariantSobolev.metricFrame g q j) • CovariantSobolev.metricFrame g q j) ∧
    ∀ x y : TangentSpace (𝓡 4) q, g.tensor q x y = ∑ j : Fin 4,
      g.tensor q x (CovariantSobolev.metricFrame g q j) * g.tensor q y (CovariantSobolev.metricFrame g q j) := by
  let e := PhysicalTangent.toNative g q
  let b := CFCMetricReadout.originalMetricONB g q
  have hBasis (j : Fin 4) : e (b j) = CovariantSobolev.metricFrame g q j := by
    rw [show b j = e.symm (CovariantSobolev.metricFrame g q j) from
      congrFun (CFCMetricReadout.originalMetricONB_full_value g q) j, e.apply_symm_apply]
  have hInner (x : TangentSpace (𝓡 4) q) (j : Fin 4) :
      inner ℝ (e.symm x) (b j) = g.tensor q x (CovariantSobolev.metricFrame g q j) := by
    calc
      _ = g.tensor q (e (e.symm x)) (e (b j)) := PhysicalTangent.inner_eq_g g q _ _
      _ = _ := by rw [e.apply_symm_apply, hBasis]
  constructor
  · intro x
    have hCoord (j : Fin 4) : b.repr (e.symm x) j = g.tensor q x (CovariantSobolev.metricFrame g q j) := by
      rw [b.repr_apply_apply, real_inner_comm]
      exact hInner x j
    have hx := congrArg e (b.sum_repr (e.symm x))
    simpa only [map_sum, map_smul, hCoord, hBasis, e.apply_symm_apply] using hx.symm
  · intro x y
    calc
      g.tensor q x y = inner ℝ (e.symm x) (e.symm y) := (PhysicalTangent.inner_eq_g g q _ _).symm
      _ = ∑ j : Fin 4, inner ℝ (e.symm x) (b j) * inner ℝ (b j) (e.symm y) :=
        (b.sum_inner_mul_inner _ _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← real_inner_comm (b j) (e.symm y), hInner x j, hInner y j]

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
theorem the_same_original_physical_tangent_fields_have_their_actual_measurable_metric_coordinates :
    ExpectedWholeB2511.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace (Model 4) := borel (Model 4)
  letI : BorelSpace (Model 4) := ⟨rfl⟩
  intro g E hFrames U m V hV
  let coefficient (q : U) (i : Fin m) (j : Fin 4) := g.tensor q.val (V i q) (E q.val j)
  let c (q : P) (i : Fin m) (j : Fin 4) :=
    if hq : q ∈ (U : Set P) then coefficient ⟨q,hq⟩ i j else 0
  have hAt (q : U) (i : Fin m) (j : Fin 4) : c q.val i j = coefficient q i j := dite_eq_left q.property
  have hOutside (q : P) (hq : q ∉ (U : Set P)) (i : Fin m) (j : Fin 4) : c q i j = 0 := dite_eq_right hq
  have hGram := original_actual_preferred_metric_gram_measurable g (fun a => (hFrames a).2.2.2)
  have hInv : Measurable (fun q : P => (CFC.sqrt (CovariantSobolev.metricGram g q))⁻¹) :=
    original_real_matrix_nonsingular_inverse_measurable.comp
      (original_real_four_matrix_cfc_sqrt_measurable.comp hGram)
  have hCoords (i : Fin m) (a : Fin 4) :
      Measurable (fun q : U => (CovariantSobolev.tangentCoordinates q.val (V i q)) a) :=
    (EuclideanSpace.proj a).continuous.measurable.comp
      (preferredCoordinates_measurable U (V i) (hV i) (fun x => (hFrames x).2.2.1))
  have hCoefficient (i : Fin m) (j : Fin 4) : Measurable (fun q : U => coefficient q i j) := by
    have hFormula : (fun q : U => coefficient q i j) =
        fun q : U => ∑ a : Fin 4, ∑ b : Fin 4, (CovariantSobolev.tangentCoordinates q.val (V i q)) a *
          CovariantSobolev.metricGram g q.val a b * ((CFC.sqrt (CovariantSobolev.metricGram g q.val))⁻¹ b j) :=
      funext fun q => metricFrame_coefficient_formula g q.val (V i q) j
    rw [hFormula]
    apply Finset.measurable_sum
    intro a _
    apply Finset.measurable_sum
    intro b _
    exact ((hCoords i a).mul (((hGram.eval (a := a)).eval (a := b)).comp measurable_subtype_coe)).mul
      (((hInv.eval (a := b)).eval (a := j)).comp measurable_subtype_coe)
  have hc (i : Fin m) (j : Fin 4) : Measurable (fun q => c q i j) := by
    apply measurable_of_restrict_of_restrict_compl U.isOpen.measurableSet
    · change Measurable (fun q : U => c q.val i j)
      simpa only [hAt] using hCoefficient i j
    · change Measurable (fun q : ↥((U : Set P)ᶜ) => c q.val i j)
      have he : (fun q : ↥((U : Set P)ᶜ) => c q.val i j) = fun _ => (0 : ℝ) :=
        funext fun q => hOutside q.val q.property i j
      rw [he]
      exact measurable_const
  have hParseval (q : U) (i k : Fin m) : g.tensor q.val (V i q) (V k q) =
      ∑ j : Fin 4, c q.val i j * c q.val k j := by
    simpa only [hAt] using (metricFrame_identities g q.val).2 (V i q) (V k q)
  refine ⟨c, hc, hOutside, hAt, ?_, hParseval, ?_⟩
  · intro q i
    simpa only [hAt] using (metricFrame_identities g q.val).1 (V i q)
  · intro hUnit q i j
    by_cases hq : q ∈ (U : Set P)
    · apply abs_le_of_sq_le_sq _ zero_le_one
      rw [pow_two, one_pow]
      have hSingle : c q i j * c q i j ≤ ∑ k : Fin 4, c q i k * c q i k :=
        Finset.single_le_sum (fun k _ => mul_self_nonneg (c q i k)) (Finset.mem_univ j)
      exact hSingle.trans ((hParseval ⟨q,hq⟩ i i).ge.trans (hUnit ⟨q,hq⟩ i))
    · rw [hOutside q hq i j, abs_zero]
      exact zero_le_one

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates
