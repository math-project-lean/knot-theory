import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherClosedFibers

noncomputable section
open Set Filter Function MeasureTheory ContinuousLinearMap
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
universe u v

/-- A support already present in every same dense generator is retained by its
continuous L2 read. No measurability of the pointwise support field is assumed. -/
theorem same_continuous_L2_read_retains_the_dense_core_support
    {A X P F : Type*} [TopologicalSpace X] [MeasurableSpace P]
    [NormedAddCommGroup F] (μ : Measure P) (e : A → X) (he : DenseRange e)
    (J : X → Lp F 2 μ) (hJ : Continuous J) (K : Set P)
    (hs : ∀ a, ∀ᵐ q ∂μ, q ∉ K → J (e a) q = 0) (x : X) :
    ∀ᵐ q ∂μ, q ∉ K → J x q = 0 := by
  classical
  let C (q : P) : Set F := if q ∉ K then {0} else Set.univ
  have hC (q : P) : IsClosed (C q) := by
    by_cases hq : q ∉ K <;> simp only [C,hq,if_true,if_false]
    · exact isClosed_singleton
    · exact isClosed_univ
  have hc := (OriginalASDRegularSourcePRO002HigherClosedFibers.isClosed_L2_sections_of_closed_fibers
    μ C hC).preimage hJ
  have hg : Set.range e ⊆ J ⁻¹' {f : Lp F 2 μ | ∀ᵐ q ∂μ, f q ∈ C q} := by
    rintro _ ⟨a,rfl⟩
    filter_upwards [hs a] with q hq
    by_cases h : q ∉ K
    · simpa [C,h] using hq h
    · simp [C,h]
  have hx : ∀ᵐ q ∂μ, J x q ∈ C q := (hc.closure_subset_iff.mpr hg) (he x)
  filter_upwards [hx] with q hq
  intro hn
  simpa [C,hn] using hq

/-- The exact ambient-to-window L2 restriction, without changing its pointwise
representative except on a null set. -/
def restrictBodyL2 (O : Set (Model 4)) :
    Lp BodyValue 2 (volume : Measure (Model 4)) →L[ℝ]
      Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using
      (Measure.restrict_le_self : (volume : Measure (Model 4)).restrict O ≤ volume))

theorem restrictBodyL2_value (O : Set (Model 4))
    (u : Lp BodyValue 2 (volume : Measure (Model 4))) :
    (fun z => restrictBodyL2 O u z) =ᵐ[(volume : Measure (Model 4)).restrict O] fun z => u z :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

/-- Restriction gives precisely the compact-test equation expected by the
original body-to-periodic Fourier graph, with the same four physical axes. -/
theorem same_full_body_weak_read_has_the_literal_window_pairing
    (O : Set (Model 4))
    (J : Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4)))
    (hw : FullBodyWeak J D) (i : Fin 4)
    (φ : Model 4 → BodyValue) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) :
    (∫ z : Model 4, inner ℝ (restrictBodyL2 O (D i) z) (φ z)
      ∂(volume : Measure (Model 4)).restrict O) =
      -(∫ z : Model 4, inner ℝ (restrictBodyL2 O J z)
        (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))
        ∂(volume : Measure (Model 4)).restrict O) := by
  have hleft :
      (∫ z : Model 4, inner ℝ (restrictBodyL2 O (D i) z) (φ z)
        ∂(volume : Measure (Model 4)).restrict O) =
        ∫ z : Model 4, inner ℝ (D i z) (φ z) := by
    calc
      _ = ∫ z : Model 4, inner ℝ (D i z) (φ z)
          ∂(volume : Measure (Model 4)).restrict O := by
        apply integral_congr_ae
        filter_upwards [restrictBodyL2_value O (D i)] with z hz
        rw [hz]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        have h := image_eq_zero_of_notMem_tsupport (f := φ) (fun hs => hz (hφO hs))
        rw [h,inner_zero_right])
  have hright :
      (∫ z : Model 4, inner ℝ (restrictBodyL2 O J z)
        (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))
        ∂(volume : Measure (Model 4)).restrict O) =
        ∫ z : Model 4, inner ℝ (J z)
          (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ))) := by
    calc
      _ = ∫ z : Model 4, inner ℝ (J z)
          (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))
          ∂(volume : Measure (Model 4)).restrict O := by
        apply integral_congr_ae
        filter_upwards [restrictBodyL2_value O J] with z hz
        rw [hz]
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hs => hz (hφO hs)),zero_apply,inner_zero_right])
  rw [hleft,hright]
  exact same_full_body_weak_has_its_literal_physical_test_identity J D hw i φ hφ hc

/-- The original body theorem indexes weak slots by ordered words; these are
exactly the value slot and the four first slots of the same read. -/
def firstBodyJets (O : Set (Model 4))
    (J : Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4))) :
    List (Fin 4) → Lp BodyValue 2 ((volume : Measure (Model 4)).restrict O)
  | [] => restrictBodyL2 O J
  | i :: _ => restrictBodyL2 O (D i)

theorem same_full_body_reads_supply_the_exact_order_one_weak_jet_input
    (O K : Set (Model 4))
    (J : Lp BodyValue 2 (volume : Measure (Model 4)))
    (D : Fin 4 → Lp BodyValue 2 (volume : Measure (Model 4)))
    (hw : FullBodyWeak J D)
    (hs : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ K → J z = 0 ∧ ∀ i, D i z = 0) :
    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < 1 →
      ∀ φ : Model 4 → BodyValue, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        (∫ z : Model 4, inner ℝ (firstBodyJets O J D (i :: word) z) (φ z)
          ∂(volume : Measure (Model 4)).restrict O) =
          -(∫ z : Model 4, inner ℝ (firstBodyJets O J D word z)
            (fderiv ℝ φ z (EuclideanSpace.single i (1 : ℝ)))
            ∂(volume : Measure (Model 4)).restrict O)) ∧
      ∀ word : List (Fin 4), ∀ᵐ z ∂(volume : Measure (Model 4)).restrict O,
        z ∉ K → firstBodyJets O J D word z = 0 := by
  constructor
  · intro word i hword φ hφ hc hφO
    have hnil : word = [] := by
      cases word with
      | nil => rfl
      | cons a word =>
          simp only [List.length_cons] at hword
          omega
    subst word
    exact same_full_body_weak_read_has_the_literal_window_pairing O J D hw i φ hφ hc hφO
  · intro word
    cases word with
    | nil =>
        filter_upwards [restrictBodyL2_value O J,ae_restrict_of_ae hs] with z hz hzs
        intro hn
        change restrictBodyL2 O J z = 0
        rw [hz]
        exact (hzs hn).1
    | cons i word =>
        filter_upwards [restrictBodyL2_value O (D i),ae_restrict_of_ae hs] with z hz hzs
        intro hn
        change restrictBodyL2 O (D i) z = 0
        rw [hz]
        exact (hzs hn).2 i

variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

/-- The original full-cover body supplier retains its actual compact support
on every completed source element, including all four weak derivatives. -/
theorem same_original_body_source_has_full_supported_weak_reads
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
      (∀ x, ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ L →
        J x z = 0 ∧ ∀ i : Fin 4, D i x z = 0) := by
  obtain ⟨J,D,hJ,hweak,hReturn,hcore⟩ :=
    same_original_full_rank_body_has_its_actual_twelve_weak_reads
      S k hk SX hSX hGeom hP s L hL hLU X IX χ hχ hχL
  let e := actualOriginalSourceCoefficientMap S k SX hSX X IX
  have he : DenseRange e := actual_original_source_coefficient_denseRange S k SX hSX X IX
  have hsupport (x : X) : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ L → J x z = 0 := by
    apply same_continuous_L2_read_retains_the_dense_core_support volume e he J J.continuous L ?_ x
    intro c
    filter_upwards [(hcore c).2.2.1] with z hz
    intro hnot
    rw [hz,image_eq_zero_of_notMem_tsupport (fun h => hnot (hχL h)),zero_smul]
  have hdsupport (x : X) (i : Fin 4) :
      ∀ᵐ z ∂(volume : Measure (Model 4)), z ∉ L → D i x z = 0 := by
    apply same_continuous_L2_read_retains_the_dense_core_support volume e he (D i)
      (D i).continuous L ?_ x
    intro c
    filter_upwards [(hcore c).2.2.2 i] with z hz
    intro hnot
    rw [hz]
    have hs : tsupport (fun z => χ z • tensorBodyRead
        (originalOrbifoldTensorLift S.bundle (S.atlas.charts s) 1
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP 0 s c).val
          (actualOriginalCoreCoefficientHigherChartTensor S 1 k hGeom hP 0 s c).property z)) ⊆ L :=
      (tsupport_smul_subset_left _ _).trans hχL
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hnot (hs h)),zero_apply]
  refine ⟨J,D,hJ,hweak,?_⟩
  intro x
  filter_upwards [hsupport x,Filter.eventually_all.mpr (hdsupport x)] with z hz hdz
  intro hn
  exact ⟨hz hn,fun i => hdz i hn⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodySupportAndWeakJets
