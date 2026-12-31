import Lean
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientGlobalH1L4
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul


noncomputable section
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.FullContracts20261013
  KnotHolonomy.Analysis.SU2AngularConnection
  KnotHolonomy.Dots.Development.SingularAnalysis
  KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.ReferenceSupport

open private modelActualEquiv from
  KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open private model_bracket_determines_coefficient model_bracket_has_continuous_left_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  (matrixRead the_original_adjoint_rows_read_the_same_unitary_matrix)

private abbrev V := ASDAdjoint.AdjointModel
private abbrev ad := originalModelCommutatorBilinear

private theorem actualAdjointFinrank : Module.finrank ℝ V = 3 := by
  let f : V ≃ₗ[ℝ] (ℝ × ℂ) := modelActualEquiv.trans SU2Coordinates.coordinates.toLinearEquiv
  rw [f.finrank_eq, Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

private theorem actualBracketIsSkew (x a b : V) :
    inner ℝ (ad x a) b + inner ℝ a (ad x b) = 0 := by
  let e := AdjointModelIdentification.modelIdentification.val
  have hM := (the_original_adjoint_rows_read_the_same_unitary_matrix).2.2.2.1
  have hEq (v w : V) : modelActualEquiv (ad v w) = ⁅modelActualEquiv v, modelActualEquiv w⁆ := by
    apply Subtype.ext
    exact hM v w
  change inner ℝ (ad x a) b + inner ℝ a (ad x b) = 0
  rw [← e.inner_map_map (ad x a) b, ← e.inner_map_map a (ad x b)]
  change inner ℝ (SU2HilbertTrace.toActual.symm (modelActualEquiv (ad x a)))
      (SU2HilbertTrace.toActual.symm (modelActualEquiv b)) +
    inner ℝ (SU2HilbertTrace.toActual.symm (modelActualEquiv a))
      (SU2HilbertTrace.toActual.symm (modelActualEquiv (ad x b))) = 0
  rw [hEq,hEq]
  exact SU2HilbertTrace.actual_bracket_skew (modelActualEquiv x) (modelActualEquiv a)
    (modelActualEquiv b)

private def entries (b : OrthonormalBasis (Fin 3) ℝ V) (B : V →L[ℝ] V)
    (i j : Fin 3) : ℝ :=
  b.repr (B (b j)) i

private def upper (b : OrthonormalBasis (Fin 3) ℝ V) :
    (V →L[ℝ] V) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun B := ![entries b B 0 1, entries b B 0 2, entries b B 1 2]
  map_add' B C := by ext i; fin_cases i <;> simp [entries]
  map_smul' t B := by ext i; fin_cases i <;> simp [entries]

private theorem upper_eq_of_skew (b : OrthonormalBasis (Fin 3) ℝ V)
    {B C : V →L[ℝ] V}
    (hB : ∀ x y : V, inner ℝ (B x) y + inner ℝ x (B y) = 0)
    (hC : ∀ x y : V, inner ℝ (C x) y + inner ℝ x (C y) = 0)
    (h : upper b B = upper b C) : B = C := by
  have hs (T : V →L[ℝ] V)
      (hT : ∀ x y : V, inner ℝ (T x) y + inner ℝ x (T y) = 0)
      (i j : Fin 3) : entries b T i j + entries b T j i = 0 := by
    rw [entries,entries,b.repr_apply_apply,b.repr_apply_apply,
      real_inner_comm (T (b j)) (b i)]
    exact hT (b j) (b i)
  have diag (i : Fin 3) : entries b B i i = entries b C i i := by
    linarith [hs B hB i i,hs C hC i i]
  have flip {i j : Fin 3} (hij : entries b B i j = entries b C i j) :
      entries b B j i = entries b C j i := by
    linarith [hs B hB i j,hs C hC i j]
  have h01 : entries b B 0 1 = entries b C 0 1 := congrFun h 0
  have h02 : entries b B 0 2 = entries b C 0 2 := congrFun h 1
  have h12 : entries b B 1 2 = entries b C 1 2 := congrFun h 2
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro j
  apply b.repr.injective
  apply PiLp.ext
  intro i
  change entries b B i j = entries b C i j
  fin_cases i <;> fin_cases j
  · exact diag 0
  · exact h01
  · exact h02
  · exact flip h01
  · exact diag 1
  · exact h12
  · exact flip h02
  · exact flip h12
  · exact diag 2

private theorem actualNativeBracketLeftInverse :
    ∃ L : (V →L[ℝ] V) →L[ℝ] V, Function.LeftInverse L ad :=
  model_bracket_has_continuous_left_inverse ad
    (model_bracket_determines_coefficient ad originalModelCommutatorBilinear_full_value)

def ExpectedOriginalCoverAdjointRecovery : Prop :=
  let V := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  let ad := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalModelCommutatorBilinear
  ∃ L : (V →L[ℝ] V) →L[ℝ] V,
    Function.LeftInverse L ad ∧
    ∀ B : V →L[ℝ] V, (∀ a b : V, inner ℝ (B a) b + inner ℝ a (B b) = 0) →
      ad (L B) = B

theorem the_actual_skew_cover_operator_recovers_its_unique_adjoint_coefficient :
    ExpectedOriginalCoverAdjointRecovery := by
  have had : Function.Injective ad :=
    model_bracket_determines_coefficient ad originalModelCommutatorBilinear_full_value
  obtain ⟨L,hL⟩ := actualNativeBracketLeftInverse
  refine ⟨L,hL,?_⟩
  intro B hB
  let b : OrthonormalBasis (Fin 3) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr actualAdjointFinrank)
  let P : V →ₗ[ℝ] (Fin 3 → ℝ) := (upper b).comp ad.toLinearMap
  have hi : Function.Injective P := by
    intro a a' h
    apply had
    exact upper_eq_of_skew b (actualBracketIsSkew a) (actualBracketIsSkew a') h
  have hdim : Module.finrank ℝ V = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [actualAdjointFinrank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  obtain ⟨t,ht⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi)
    (upper b B)
  have hEq : ad t = B := upper_eq_of_skew b (actualBracketIsSkew t) hB ht
  rw [← hEq,hL t]

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.ReferenceSupport


noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.AxisSupport

open private weak_withDensity_iff extend_flat_jets weak_congr from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactCovariantAxisSlotsHaveOneSmoothDeckCore

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i 1
private abbrev splitTarget := WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ)

private theorem flat_of_same_positive_ball_density
    (c : E4) (r : ℝ) (hr : 0 < r) (ρ : E4 → ℝ)
    (hρ : ContinuousOn ρ (Metric.closedBall c r))
    (hpos : ∀ x ∈ Metric.closedBall c r, 0 < ρ x) :
    let flat := (volume : Measure E4).restrict (Metric.ball c r)
    let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x))
    ∃ a : ℝ≥0∞, a ≠ ⊤ ∧ flat ≤ a • phys := by
  intro flat phys
  obtain ⟨x, hx, hmin⟩ :=
    (isCompact_closedBall c r).exists_isMinOn ⟨c,Metric.mem_closedBall_self hr.le⟩ hρ
  let a := ENNReal.ofReal (ρ x)
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (hpos x hx)).ne'
  have hLower : a • flat ≤ phys := by
    rw [← withDensity_const a]
    apply withDensity_mono
    exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun y hy =>
      ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hy))
  refine ⟨a⁻¹, ENNReal.inv_ne_top.mpr ha,?_⟩
  calc
    flat = a⁻¹ • (a • flat) := by
      rw [smul_smul, ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top,one_smul]
    _ ≤ _ := by gcongr

def ExpectedSameWeightedDeletedAxisFirstRows : Prop :=
  ∀ (d : ℕ) (split : E4 ≃ₗᵢ[ℝ] splitTarget) (c : E4) (r : ℝ) (hr : 0 < r)
    (ρ : E4 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ x ∈ Metric.closedBall c r, 0 < ρ x)
    (f : E4 → EuclideanSpace ℝ (Fin d)) (df : Fin 4 → E4 → EuclideanSpace ℝ (Fin d)),
    let B := Metric.ball c r;
    let O := {x : E4 | x ∈ B ∧ (WithLp.ofLp (split x)).2 ≠ 0};
    let μ₀ := (volume : Measure E4).restrict B;
    let μρ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x));
    MemLp f 2 μρ → (∀ i, MemLp (df i) 2 μρ) →
    (∀ (i : Fin 4) (v : E4 → EuclideanSpace ℝ (Fin d)), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ O →
      (∫ x, inner ℝ (df i x) (v x) ∂μρ) =
        -(∫ x, inner ℝ (f x)
          (fderiv ℝ v x (dir i) + (fderiv ℝ ρ x (dir i) / ρ x) • v x) ∂μρ)) →
    MemLp f 2 μ₀ ∧ (∀ i, MemLp (df i) 2 μ₀) ∧
    ∀ (i : Fin 4) (v : E4 → EuclideanSpace ℝ (Fin d)), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ B →
      (∫ x, inner ℝ (df i x) (v x) ∂μ₀) =
        -(∫ x, inner ℝ (f x) (fderiv ℝ v x (dir i)) ∂μ₀)

theorem the_same_weighted_deleted_axis_first_rows_are_flat_full_axis_rows : ExpectedSameWeightedDeletedAxisFirstRows := by
  intro d split c r hr ρ hρ hpos f df B O μ₀ μρ hf hd hWeak
  obtain ⟨a,ha,hle⟩ := flat_of_same_positive_ball_density c r hr ρ
    hρ.continuous.continuousOn hpos
  have hf₀ := hf.of_measure_le_smul ha hle
  have hd₀ (i : Fin 4) := (hd i).of_measure_le_smul ha hle
  refine ⟨hf₀,hd₀,?_⟩
  let jet : List (Fin 4) → E4 → EuclideanSpace ℝ (Fin d)
    | [] => f
    | i :: _ => df i
  have hp (l : List (Fin 4)) : MemLp (jet l) 2 μ₀ := by
    cases l with | nil => exact hf₀ | cons i l => exact hd₀ i
  let jet₀ (l : List (Fin 4)) := (hp l).toLp (jet l)
  have hread (l : List (Fin 4)) : (fun x => jet₀ l x) =ᵐ[μ₀] jet l :=
    (hp l).coeFn_toLp
  have hB : IsOpen B := Metric.isOpen_ball
  have hOB : O ⊆ B := fun x hx => hx.1
  have hpositive (x : E4) (hx : x ∈ B) : 0 < ρ x :=
    hpos x (Metric.ball_subset_closedBall hx)
  have hOrd := (weak_withDensity_iff hB hOB hρ.continuous.measurable
    hρ.contDiffOn hpositive 1 jet).mp (by
      intro word i hlen v hv
      cases word with
      | nil => exact hWeak i v hv.1 hv.2.1 hv.2.2
      | cons j w => simp only [List.length_cons] at hlen; omega)
  have hAll := extend_flat_jets split hB 1 jet₀ (weak_congr hread hOrd)
  have hOut := weak_congr (fun w => (hread w).symm) hAll
  intro i v hv hc hs
  exact hOut [] i (by decide) v ⟨hv,hc,hs⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.AxisSupport


noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport
universe u

open private complement_has_a_point_on_the_original_inner_end from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality

def ExpectedOriginalCenteredCoverFullPhysicalPacket : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (hG : S.GeometryConditions) (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let D := ASDAdjoint.OffAxisSource (G := G) ν C;
      let Ω := Metric.ball c R;
      let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s);
      let μρ := ((volume : Measure (Model 4)).restrict Ω).withDensity
        (fun z => ENNReal.ofReal (ρ z));
      let W : Set P := {p | p.val ∈ C.chart.target ∧ dist (C.chart.symm p.val) c < R};
      ASDGeometry.normalProjection c = 0 → 0 < R → Metric.closedBall c R ⊆ U →
      D = U \ {z | ASDGeometry.normalProjection z = 0} ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z, 0 < ρ z) ∧ MeasurableSet W ∧
      ∃ q : Model 4 → P, Measurable q ∧ Measure.map q μρ = S.measure.restrict W ∧
        (∀ᵐ z ∂μρ, ∃ hz : z ∈ D, z ∈ Metric.closedBall c R ∧
          q z = ASDAdjoint.coverPoint ν C ⟨z,hz⟩)

theorem the_same_original_centered_cover_ball_has_its_actual_full_physical_packet : ExpectedOriginalCenteredCoverFullPhysicalPacket := by
  classical
  intro K d ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hG s c R C U D Ω ρ μρ W hc hR hU
  let i : D → Model 4 := Subtype.val
  let φ : D → P := ASDAdjoint.coverPoint ν C
  have hD : IsOpen D := (S.atlas.charts s).offAxis_open
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe hD.measurableSet
  obtain ⟨hOff,_,_,hρ,hρPos,hφ,_⟩ :=
    OriginalScalarAxisTestsKeepTheirActualCoverSelfDuality.the_original_scalar_axis_tests_keep_their_actual_cover_self_duality
      S hG s
  obtain ⟨_,_,_,_,hmasks⟩ :=
    OriginalAxisCenteredWindowsKeepTheirActualPhysicalCoverMeasure.the_original_axis_centered_windows_keep_their_actual_physical_cover_measure
      S hG s c hc
  obtain ⟨_,hW,_,hiPush,hφPush,_,_⟩ := hmasks (Set.Iio R) measurableSet_Iio
  let μD := (Measure.comap i ((volume : Measure (Model 4)).withDensity
    (fun z => ENNReal.ofReal (ρ z)))).restrict (i ⁻¹' Ω)
  have hUΩ : U ∩ Ω = Ω :=
    inter_eq_right.mpr (Metric.ball_subset_closedBall.trans hU)
  change Measure.map i μD =
    ((volume : Measure (Model 4)).withDensity (fun z => ENNReal.ofReal (ρ z))).restrict
      (U ∩ Ω) at hiPush
  rw [hUΩ, restrict_withDensity Metric.isOpen_ball.measurableSet] at hiPush
  change Measure.map φ μD = S.measure.restrict W at hφPush
  obtain ⟨q,hq,hqEq⟩ := hi.exists_measurable_extend hφ.measurable
    (fun _ => complement_has_a_point_on_the_original_inner_end G)
  have hiPushExact : Measure.map i μD = μρ := hiPush
  have hqPush : Measure.map q μρ = S.measure.restrict W := by
    rw [← hiPushExact, Measure.map_map hq hi.measurable, hqEq]
    exact hφPush
  have hDom : ∀ᵐ z ∂μρ, z ∈ D := by
    rw [← hiPushExact]
    have hDM : MeasurableSet {z : Model 4 | z ∈ D} := hD.measurableSet
    exact (ae_map_iff (μ := μD) (p := fun z : Model 4 => z ∈ D)
      hi.measurable.aemeasurable hDM).2 (Eventually.of_forall fun z : D => z.property)
  have hB : ∀ᵐ z ∂μρ, z ∈ Ω :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem Metric.isOpen_ball.measurableSet)
  refine ⟨hOff,hρ,hρPos,hW,q,hq,hqPush,?_⟩
  filter_upwards [hDom,hB] with z hz hBz
  exact ⟨hz,Metric.ball_subset_closedBall hBz,congrFun hqEq ⟨z,hz⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.MeasureSupport


noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ENNReal ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.CriticalOriginalSupport
universe u

def ExpectedActualUnweightedConfigurationReadHasItsL4 : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientSecondCountable;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    letI : BorelSpace P := ⟨rfl⟩;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let D := S.nativeAdjoint;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration)
      (a : ASDAdjoint.CovariantTensor E 1),
      ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val D
        1 (S.order-1) (fun _ => 1) x a →
      MemLp (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) a) 4 μ

theorem the_same_actual_unweighted_completed_configuration_read_has_its_l4 :
    ExpectedActualUnweightedConfigurationReadHasItsL4 := by
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g μ D hG x a ha
  obtain ⟨C,hC,hBound⟩ :=
    OriginalASDDataToCoulombQuotient.same_original_raw_global_Sobolev_zeroJet_L4_bound
      S hG 1
  have hk : 1 ≤ S.order-1 := by
    have hm := hG.order_admissible
    omega
  let z := ASDDomains.zeroJet E J S.atlas g μ S.reference.val.val D 1 (S.order-1) x
  have hz : MemLp z 4 μ :=
    (hBound (S.order-1) hk x).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top))
  have hh : (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a) =ᵐ[μ] z := by
    change (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
      ASDDomains.coefficientBasis (fun _ => 1) a) =ᵐ[μ] fun q => (1 : ℝ) • z q at ha
    simpa only [one_smul] using ha
  exact hz.ae_eq hh.symm

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.CriticalOriginalSupport


namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.ReferenceCartanSupport
open KnotHolonomy.FullContracts20261013
  OriginalASDDataToCoulombQuotient
  OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped ContDiff
open private coordinateCurvature derivative_of_evaluated_linear_coefficient from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
private abbrev V := ASDAdjoint.AdjointModel
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev ad := originalModelCommutatorBilinear
private abbrev e := S4StereographicMetric.basis

private theorem actual_adjoint_of_commutator (a b : V) :
    ad (ad a b) = (ad a).comp (ad b) - (ad b).comp (ad a) := by
  apply ContinuousLinearMap.ext
  intro t
  change ad (ad a b) t = ad a (ad b t) - ad b (ad a t)
  obtain ⟨hi,hsub,_,hbr,_⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hi
  simp only [hsub,hbr]
  noncomm_ring

set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 380000 in
set_option maxRecDepth 8192 in
theorem the_recovered_actual_reference_rows_have_their_same_cartan_coefficient
    (U : Set E4) (hU : IsOpen U) (B : E4 → E4 →L[ℝ] V →L[ℝ] V)
    (hB : ContDiffOn ℝ ∞ B U) (L : (V →L[ℝ] V) →L[ℝ] V)
    (hRec : ∀ z ∈ U, ∀ w : E4, ad (L (B z w)) = B z w) :
    let r := fun j z => L (B z (e j))
    ∀ z ∈ U, ∀ i j,
      ad (curvatureRow (fun i => r i z)
        (fun i j => fderiv ℝ (r j) z (e i)) i j) =
        coordinateCurvature B z (e i) (e j) := by
  intro r z hz i j
  have hDiff := ((hB z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hEq (j : Fin 4) : (fun x => ad (L (B x (e j)))) =ᶠ[𝓝 z]
      fun x => B x (e j) :=
    by
      filter_upwards [hU.mem_nhds hz] with x hx
      exact hRec x hx (e j)
  have hDer (i j : Fin 4) :
      ad (fderiv ℝ (r j) z (e i)) = (fderiv ℝ B z (e i)) (e j) := by
    have hLeft := derivative_of_evaluated_linear_coefficient L B z (e i) (e j) hDiff
    have hOn := derivative_of_evaluated_linear_coefficient
      (ad.comp L) B z (e i) (e j) hDiff
    have hId := derivative_of_evaluated_linear_coefficient
      (ContinuousLinearMap.id ℝ (V →L[ℝ] V)) B z (e i) (e j) hDiff
    have hE := congrArg (fun W : E4 →L[ℝ] (V →L[ℝ] V) => W (e i))
      ((hEq j).fderiv_eq (𝕜 := ℝ))
    rw [show fderiv ℝ (r j) z (e i) = L ((fderiv ℝ B z (e i)) (e j)) from hLeft]
    exact hOn.symm.trans (hE.trans hId)
  rw [curvatureRow, map_add, map_sub, hDer, hDer, actual_adjoint_of_commutator]
  rw [show ad (r i z) = B z (e i) from hRec z hz (e i),
    show ad (r j z) = B z (e j) from hRec z hz (e j)]
  change ((fderiv ℝ B z (e i)) (e j) - (fderiv ℝ B z (e j)) (e i)) +
    ((B z (e i)).comp (B z (e j)) - (B z (e j)).comp (B z (e i))) =
    coordinateCurvature B z (e i) (e j)
  unfold coordinateCurvature
  abel

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.ReferenceCartanSupport


noncomputable section
open Set Function MeasureTheory Filter Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.ActualOrderedWitnessSupport
universe u

open private curvatureAt curvatureAt_action from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure

def ExpectedB2839ActualOrderedNativeCoverInput : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let J := S.adjoint;
    let V := ASDAdjoint.AdjointModel;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let R₀ := S.reference.val.val;
    let D₀ := S.nativeAdjoint;
    let e := S4StereographicMetric.basis;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference D₀ S.order x F →
      let m := S.order - 1;
      ∃ (T : ∀ k : ℕ, ASDAdjoint.CovariantTensor E (CovariantSobolev.tensorRank 1 k))
          (Fref : ASDClosedGraph.TwoForm E),
        ASDDomains.PhysicalRealization E J S.atlas g μ R₀ D₀ 1 m (fun _ => 1) x (T 0) ∧
        ASDClosedGraph.CurvatureRepresents E R₀ Fref ∧
        ASDClosedGraph.WeakCurvatureIdentity E μ (T 0) (T 1) Fref F ∧
        (∀ k, k < m → CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val
          ASDDomains.coefficientBasis (T k) (T (k+1))) ∧
        (∀ k, k ≤ m → ∀ (b : P) (w : Fin (CovariantSobolev.tensorRank 1 k) → Fin 4)
          (l : Fin (Module.finrank ℝ V)),
          CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) V
            (V := ASDAdjoint.Fiber E) b)
            (CovariantWeakSobolev.tensorCoefficient V ASDDomains.coefficientBasis (T k) b w l)) ∧
        (∀ k, k ≤ m → MemLp (CovariantWeakSobolev.weightedTensor V g ASDDomains.coefficientBasis
          (fun _ => 1) (T k)) 2 μ)

theorem the_same_original_completed_configuration_has_its_ordered_weak_cover_input :
    ExpectedB2839ActualOrderedNativeCoverInput := by
  classical
  intro Knot disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientSecondCountable
  intro E J V
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ R₀ D₀ e hG x F hRep m
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  obtain ⟨a₀,da₀,Fref,ha₀,hda₀,hRef,hF⟩ := hRep
  have hm : 0 < m := by
    dsimp [m]
    have h := hG.order_admissible
    omega
  obtain ⟨T,hRead,_,hPhys⟩ :=
    OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
      S hG 1 m x
  let rank := CovariantSobolev.tensorRank 1
  let Tn (k : ℕ) : ASDAdjoint.CovariantTensor E (rank k) :=
    if h : k ≤ m then T.val ⟨k,Nat.lt_succ_of_le h⟩ else 0
  have hTn (k : ℕ) (hk : k ≤ m) :
      Tn k = T.val ⟨k,Nat.lt_succ_of_le hk⟩ := dite_eq_left hk
  have hStep (k : ℕ) (hk : k < m) :
      CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis
        (Tn k) (Tn (k+1)) := by
    rw [hTn k hk.le,hTn (k+1) hk]
    exact T.property.2.1 ⟨k,hk⟩
  have hLocal (k : ℕ) (hk : k ≤ m) (b : P) (w : Fin (rank k) → Fin 4)
      (l : Fin (Module.finrank ℝ V)) :
      CovariantWeakSobolev.LocallyL2 (CovariantWeakSobolev.chartDomain (n := 4) V
        (V := ASDAdjoint.Fiber E) b)
        (CovariantWeakSobolev.tensorCoefficient V ASDDomains.coefficientBasis (Tn k) b w l) := by
    cases k with
    | zero =>
        rw [hTn 0 hk]
        exact T.property.1 b w l
    | succ k => exact (hStep k hk).2.1 b w l
  have hNative (k : ℕ) (hk : k ≤ m) :
      MemLp (CovariantWeakSobolev.weightedTensor V g ASDDomains.coefficientBasis
        (fun _ => 1) (Tn k)) 2 μ := by
    rw [hTn k hk]
    exact T.property.2.2 ⟨k,Nat.lt_succ_of_le hk⟩
  let a : ASDAdjoint.CovariantTensor E 1 := Tn 0
  let da : ASDAdjoint.CovariantTensor E 2 := Tn 1
  have ha : ASDDomains.PhysicalRealization E J S.atlas g μ R₀ D₀ 1 m (fun _ => 1) x a := by
    have hT0 : a = T.val (0 : Fin (m+1)) := hTn 0 (Nat.zero_le m)
    have hScale : (fun q : P => (1 : ℝ) • T.val (0 : Fin (m+1)) q) = a := by
      funext q
      exact (one_smul ℝ (T.val (0 : Fin (m+1)) q)).trans (congrFun hT0.symm q)
    rw [← hScale]
    exact hPhys (fun _ => 1)
  have hda : CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis
      a da := hStep 0 hm
  let Fc : ASDClosedGraph.TwoForm E := fun p => by
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedSpace ℝ (Model 4))
    exact curvatureAt (a p) (da p) (Fref p)
  have hFc : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref Fc := by
    apply Eventually.of_forall
    intro p v w σ
    letI : NormedAddCommGroup (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedAddCommGroup (Model 4))
    letI : NormedSpace ℝ (TangentSpace (𝓡 4) p) :=
      inferInstanceAs (NormedSpace ℝ (Model 4))
    exact curvatureAt_action (a p) (da p) (Fref p) v w σ
  have hSame :=
    OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
      S hG x a a₀ da da₀ Fc F Fref Fref ha ha₀ hda hda₀ hRef hRef hFc hF
  have hFact : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F := by
    filter_upwards [hSame,hFc] with p hp hf
    rw [hp.2.2] at hf
    exact hf
  exact ⟨Tn,Fref,ha,hRef,hFact,hStep,hLocal,hNative⟩

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows.ActualOrderedWitnessSupport

namespace KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
  KnotHolonomy.FullContracts20261013
  KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
  KnotHolonomy.Dots.Development.ImmersedCobordism
  KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  OriginalASDDataToCoulombQuotient
  OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
  OriginalAffineWeakConnectionEntersItsActualCoulombGraph
  OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
open Set Function MeasureTheory Filter Manifold Bundle ContinuousLinearMap
open scoped Topology ContDiff Manifold ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 8192
universe u

open private compact_test_integrable from
  KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
open private curvatureAt curvatureAt_action from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryWeakCartanRowsGlueOnTheirNativeMeasure
open private tensorLower_on_basis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover
open private actual_split_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
open private cover_curvature_action_is_adjoint_curvature from
  KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
open private cover_bracket from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients



private abbrev ModelCoord := EuclideanSpace ℝ (Fin 4)
private abbrev NativeFiber := ASDAdjoint.AdjointModel
private abbrev axis (i : Fin 4) : ModelCoord := S4StereographicMetric.basis i

private theorem memLp_native_cover_evaluate {r : ℕ} {p : ℝ≥0∞} {μ : Measure ModelCoord}
    {f : ModelCoord → (ModelCoord [×r]→L[ℝ] NativeFiber)}
    (h : MemLp f p μ) (v : Fin r → ModelCoord) :
    MemLp (fun x => f x v) p μ := by
  let E := ModelCoord [×r]→L[ℝ] NativeFiber
  let eval : E →L[ℝ] NativeFiber :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => ModelCoord) NativeFiber v
  exact ContinuousLinearMap.comp_memLp' (σ := RingHom.id ℝ)
    (E := E) (F := NativeFiber) (p := p) (μ := μ) eval h

private theorem memLp_apply_bounded_chart_operator {p : ℝ≥0∞} {μ : Measure ModelCoord}
    {f : ModelCoord → NativeFiber} (hf : MemLp f p μ)
    {A : ModelCoord → NativeFiber →L[ℝ] NativeFiber} {K : Set ModelCoord}
    (hK : IsCompact K) (hA : ContinuousOn A K) (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    MemLp (fun x => A x (f x)) p μ := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hA
  have hAμ : AEStronglyMeasurable A μ := by
    have h := hA.aestronglyMeasurable (μ := μ) hK.isClosed.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h
  have hApply : Continuous (fun p : (NativeFiber →L[ℝ] NativeFiber) × NativeFiber => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  refine MemLp.of_le_mul (g := f) (c := C) hf
    (hApply.comp_aestronglyMeasurable (hAμ.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [hμ] with v hv
  exact (A v).le_opNorm (f v) |>.trans (mul_le_mul_of_nonneg_right (hC v hv) (norm_nonneg _))

private theorem memLp_multiply_bounded_chart_scalar {p : ℝ≥0∞} {μ : Measure ModelCoord}
    {f : ModelCoord → NativeFiber} (hf : MemLp f p μ)
    {A : ModelCoord → ℝ} {K : Set ModelCoord}
    (hK : IsCompact K) (hA : ContinuousOn A K) (hμ : ∀ᵐ x ∂μ, x ∈ K) :
    MemLp (fun x => A x • f x) p μ := by
  let B : ModelCoord → NativeFiber →L[ℝ] NativeFiber :=
    fun z => A z • ContinuousLinearMap.id ℝ NativeFiber
  have hB : ContinuousOn B K := hA.smul continuousOn_const
  exact memLp_apply_bounded_chart_operator hf hK hB hμ

private theorem integrable_restricted_scalar_test
    {a : ModelCoord → NativeFiber} {K : Set ModelCoord}
    (hK : IsCompact K) (ha : MemLp a 2 ((volume : Measure ModelCoord).restrict K))
    {φ : ModelCoord → ℝ} (hφ : Continuous φ) :
    Integrable (fun z => φ z • a z) ((volume : Measure ModelCoord).restrict K) := by
  exact compact_test_integrable hK hK.isClosed.measurableSet Subset.rfl hφ ha

private theorem weak_pair_rows_are_same_vector_test_on_compact
    {f df : ModelCoord → NativeFiber} {G K O : Set ModelCoord}
    (hK : IsCompact K) (hOK : O ⊆ K) (hKG : K ⊆ G)
    (hf : MemLp f 2 ((volume : Measure ModelCoord).restrict K))
    (hd : MemLp df 2 ((volume : Measure ModelCoord).restrict K))
    (i : Fin 4)
    (hWeak : ∀ v : ModelCoord → NativeFiber,
      ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ G →
      (∫ x, inner ℝ (df x) (v x) ∂(volume.restrict G)) =
        -(∫ x, inner ℝ (f x) (fderiv ℝ v x (axis i)) ∂(volume.restrict G))) :
    ∀ φ : ModelCoord → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, φ x • df x ∂(volume.restrict K)) =
        -(∫ x, fderiv ℝ φ x (axis i) • f x ∂(volume.restrict K)) := by
  intro φ hφ hc hφO
  let δφ := fun z => fderiv ℝ φ z (axis i)
  have hδ : Continuous δφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hδK : tsupport δφ ⊆ K :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans (hφO.trans hOK)
  have hI := integrable_restricted_scalar_test hK hd hφ.continuous
  have hJ := integrable_restricted_scalar_test hK hf hδ
  apply ext_inner_left ℝ
  intro t
  let L : NativeFiber →L[ℝ] ℝ := innerSL ℝ t
  change L (∫ x, φ x • df x ∂(volume.restrict K)) =
    L (-(∫ x, δφ x • f x ∂(volume.restrict K)))
  rw [← L.integral_comp_comm hI, map_neg, ← L.integral_comp_comm hJ]
  let v := fun x => φ x • t
  have hv : ContDiff ℝ ∞ v := hφ.smul contDiff_const
  have hvS : tsupport v ⊆ tsupport φ := tsupport_smul_subset_left φ (fun _ => t)
  have hvC : HasCompactSupport v := hc.of_isClosed_subset (isClosed_tsupport v) hvS
  have hdv (x : ModelCoord) : fderiv ℝ v x (axis i) = δφ x • t := by
    unfold v δφ
    rw [fderiv_fun_smul (hφ.differentiable (by simp) x) (differentiableAt_const _)]
    simp
  have hPair := hWeak v hv hvC (hvS.trans (hφO.trans (hOK.trans hKG)))
  have hLeft (s : Set ModelCoord) (hS : tsupport φ ⊆ s) :
      (∫ x, inner ℝ (df x) (v x) ∂(volume.restrict s)) =
        ∫ x, inner ℝ (df x) (v x) ∂(volume : Measure ModelCoord) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [v,image_eq_zero_of_notMem_tsupport fun h => hx (hS h)]
  have hRight (s : Set ModelCoord) (hS : tsupport δφ ⊆ s) :
      (∫ x, inner ℝ (f x) (fderiv ℝ v x (axis i)) ∂(volume.restrict s)) =
        ∫ x, inner ℝ (f x) (fderiv ℝ v x (axis i)) ∂(volume : Measure ModelCoord) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdv, image_eq_zero_of_notMem_tsupport fun h => hx (hS h)]
      simp
  rw [hLeft G (hφO.trans (hOK.trans hKG)),hRight G (hδK.trans hKG),
    ← hLeft K (hφO.trans hOK),← hRight K hδK] at hPair
  simpa only [L,innerSL_apply_apply,real_inner_smul_right,hdv,v,
    ← real_inner_comm t,real_inner_smul_left] using hPair

private theorem actual_pair_integrable {μ : Measure ModelCoord}
    {f g : ModelCoord → NativeFiber} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hz₁ hz₂
  change inner ℝ ((hf.toLp f) z) ((hg.toLp g) z) = _
  rw [hz₁, hz₂]

private abbrev NatDensity (O : Set ModelCoord) (ρ : ModelCoord → ℝ) :=
  ((volume : Measure ModelCoord).restrict O).withDensity (fun z => ENNReal.ofReal (ρ z))


private theorem native_frame_pairing_to_same_flat_axis_with_basis
    (split : ModelCoord ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 2) × ℂ))
    (c : ModelCoord) (R : ℝ) (hR : 0 < R)
    (ρ : ModelCoord → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ z, 0 < ρ z)
    (f : ModelCoord → NativeFiber) (df : Fin 4 → ModelCoord → NativeFiber)
    (hf : MemLp f 2 (NatDensity (Metric.ball c R) ρ))
    (hd : ∀ i, MemLp (df i) 2 (NatDensity (Metric.ball c R) ρ))
    (hw : ∀ (i : Fin 4) (v : ModelCoord → NativeFiber), ContDiff ℝ ∞ v →
      HasCompactSupport v →
      tsupport v ⊆ {z | z ∈ Metric.ball c R ∧ (WithLp.ofLp (split z)).2 ≠ 0} →
      (∫ z, inner ℝ (df i z) (v z) ∂NatDensity (Metric.ball c R) ρ) =
        -(∫ z, inner ℝ (f z)
          (fderiv ℝ v z (axis i) + (fderiv ℝ ρ z (axis i) / ρ z) • v z)
          ∂NatDensity (Metric.ball c R) ρ)) :
    ∀ (i : Fin 4) (v : ModelCoord → NativeFiber), ContDiff ℝ ∞ v →
      HasCompactSupport v → tsupport v ⊆ Metric.ball c R →
      (∫ z, inner ℝ (df i z) (v z) ∂(volume.restrict (Metric.ball c R))) =
        -(∫ z, inner ℝ (f z) (fderiv ℝ v z (axis i)) ∂(volume.restrict (Metric.ball c R))) := by
  let d := Module.finrank ℝ NativeFiber
  let W := EuclideanSpace ℝ (Fin d)
  let E : NativeFiber ≃ₗᵢ[ℝ] W := (stdOrthonormalBasis ℝ NativeFiber).repr
  let F := fun z => E (f z)
  let D := fun i z => E (df i z)
  have hE (x y : NativeFiber) : inner ℝ (E x) (E y) = inner ℝ x y :=
    E.inner_map_map x y
  have hFR : MemLp F 2 (NatDensity (Metric.ball c R) ρ) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hf
  have hDR (i : Fin 4) : MemLp (D i) 2 (NatDensity (Metric.ball c R) ρ) :=
    E.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' (hd i)
  have hSmooth {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      [NormedAddCommGroup U] [NormedSpace ℝ U] (L : T →L[ℝ] U)
      (v : ModelCoord → T) (hv : ContDiff ℝ ∞ v) :
      ContDiff ℝ ∞ (fun z => L (v z)) := L.contDiff.comp hv
  have hDer {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      [NormedAddCommGroup U] [NormedSpace ℝ U] (L : T →L[ℝ] U)
      (v : ModelCoord → T) (hv : ContDiff ℝ ∞ v) (z : ModelCoord) (i : Fin 4) :
      fderiv ℝ (fun w => L (v w)) z (axis i) = L (fderiv ℝ v z (axis i)) := by
    exact congrArg (fun M : ModelCoord →L[ℝ] U => M (axis i))
      (L.hasFDerivAt.comp z (hv.differentiable (by simp) z).hasFDerivAt).fderiv
  have hSupp {T U : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      [NormedAddCommGroup U] [NormedSpace ℝ U] (L : T →L[ℝ] U) (v : ModelCoord → T) :
      tsupport (fun z => L (v z)) ⊆ tsupport v := by
    apply closure_mono
    intro z hz
    by_contra hn
    have h0 : v z = 0 := notMem_support.mp hn
    exact (show L (v z) ≠ 0 from hz) (by rw [h0,map_zero])
  have hwR (i : Fin 4) (v : ModelCoord → W) (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
      (hs : tsupport v ⊆ {z | z ∈ Metric.ball c R ∧ (WithLp.ofLp (split z)).2 ≠ 0}) :
      (∫ z, inner ℝ (D i z) (v z) ∂NatDensity (Metric.ball c R) ρ) =
        -(∫ z, inner ℝ (F z)
          (fderiv ℝ v z (axis i) + (fderiv ℝ ρ z (axis i) / ρ z) • v z)
          ∂NatDensity (Metric.ball c R) ρ) := by
    let Li := E.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hSub := hSupp Li v
    have hh := hw i (fun z => E.symm (v z)) (hSmooth Li v hv)
      (hc.of_isClosed_subset (isClosed_tsupport _) hSub) (hSub.trans hs)
    have hDiff (z : ModelCoord) : fderiv ℝ (fun x => E.symm (v x)) z (axis i) =
        E.symm (fderiv ℝ v z (axis i)) := hDer Li v hv z i
    have ep (z : ModelCoord) :
        inner ℝ (D i z) (v z) = inner ℝ (df i z) (E.symm (v z)) := by
      simpa only [D,E.apply_symm_apply] using hE (df i z) (E.symm (v z))
    have eq (z : ModelCoord) :
        inner ℝ (F z) (fderiv ℝ v z (axis i) + (fderiv ℝ ρ z (axis i) / ρ z) • v z) =
          inner ℝ (f z) (fderiv ℝ (fun x => E.symm (v x)) z (axis i) +
            (fderiv ℝ ρ z (axis i) / ρ z) • E.symm (v z)) := by
      rw [hDiff, ← map_smul, ← map_add]
      simpa only [F,E.apply_symm_apply] using
        hE (f z) (E.symm (fderiv ℝ v z (axis i) + (fderiv ℝ ρ z (axis i) / ρ z) • v z))
    simpa only [ep,eq] using hh
  have he := (AxisSupport.the_same_weighted_deleted_axis_first_rows_are_flat_full_axis_rows
    d split c R hR ρ hρ (fun z _ => hpos z) F D hFR hDR hwR).2.2
  intro i v hv hc hs
  let L := E.toContinuousLinearEquiv.toContinuousLinearMap
  have hSub := hSupp L v
  have hh := he i (fun z => E (v z)) (hSmooth L v hv)
    (hc.of_isClosed_subset (isClosed_tsupport _) hSub) (hSub.trans hs)
  have hDiff (z : ModelCoord) : fderiv ℝ (fun x => E (v x)) z (axis i) =
      E (fderiv ℝ v z (axis i)) := hDer L v hv z i
  change
    (∫ z, inner ℝ (D i z) (E (v z)) ∂((volume : Measure ModelCoord).restrict (Metric.ball c R))) =
      -(∫ z, inner ℝ (F z) (fderiv ℝ (fun x => E (v x)) z (axis i))
        ∂((volume : Measure ModelCoord).restrict (Metric.ball c R))) at hh
  simpa only [D,F,hDiff,hE] using hh


private theorem smooth_compact_native_slot_memLp (p : ℝ≥0∞) {K : Set ModelCoord}
    (hK : IsCompact K) {f : ModelCoord → NativeFiber} (hf : ContinuousOn f K) :
    MemLp f p ((volume : Measure ModelCoord).restrict K) := by
  letI : IsFiniteMeasure ((volume : Measure ModelCoord).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable hK.isClosed.measurableSet) C ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
  exact hC z hz


private theorem actual_recovered_smooth_row_scalar_weak
    {O : Set ModelCoord} (hO : IsOpen O) {f : ModelCoord → NativeFiber}
    (hf : ContDiffOn ℝ ∞ f O) (dir : ModelCoord) (φ : ModelCoord → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ O) :
    (∫ z, φ z • fderiv ℝ f z dir) = -(∫ z, fderiv ℝ φ z dir • f z) := by
  let K := tsupport φ
  let δφ := fun z => fderiv ℝ φ z dir
  let δf := fun z => fderiv ℝ f z dir
  have hδφ : Continuous δφ := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsδ : tsupport δφ ⊆ K := tsupport_fderiv_apply_subset ℝ dir
  have hδf : ContinuousOn δf O := by
    exact (hf.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hI (v : ModelCoord → ℝ) (w : ModelCoord → NativeFiber)
      (hv : ContinuousOn v K) (hw : ContinuousOn w K) (hvs : tsupport v ⊆ K) :
      Integrable (fun z => v z • w z) (volume : Measure ModelCoord) := by
    apply ((hv.smul hw).integrableOn_compact hc).integrable_of_forall_notMem_eq_zero
    intro z hz
    change v z • w z = 0
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (hvs h), zero_smul]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (hI δφ f hδφ.continuousOn (hf.continuousOn.mono hs) hsδ)
    (hI φ δf hφ.continuous.continuousOn (hδf.mono hs) Subset.rfl)
    (hI φ f hφ.continuous.continuousOn (hf.continuousOn.mono hs) Subset.rfl)
    (fun z _ => hφ.differentiable (by simp) z)
    (fun z hz => ((hf z (hs hz)).contDiffAt (hO.mem_nhds (hs hz))).differentiableAt (by simp))

private theorem actual_original_bracket_swap (x y : NativeFiber) :
    originalModelCommutatorBilinear x y = -originalModelCommutatorBilinear y x := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear x y) =
    -ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear y x)
  rw [originalModelCommutatorBilinear_full_value,originalModelCommutatorBilinear_full_value]
  abel

private theorem actual_metric_christoffel_lower_indices
    (g : SmoothMetric (n := 4) (Model 4)) (z v w : Model 4) :
    originalCoverChristoffelLinear g z v w = originalCoverChristoffelLinear g z w v := by
  let X : (x : Model 4) → TangentSpace (𝓡 4) x := fun _ => v
  let Y : (x : Model 4) → TangentSpace (𝓡 4) x := fun _ => w
  have hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,X x⟩ : TangentBundle (𝓡 4) (Model 4))) z :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x,Y x⟩ : TangentBundle (𝓡 4) (Model 4))) z :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  have hT := LeviCivitaKoszul.torsion_free g z X Y
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
  have hB : _root_.VectorField.mlieBracket (𝓡 4) X Y z = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ,
      _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
    simp [X, Y, _root_.VectorField.lieBracket]
  rw [hB, sub_eq_zero] at hT
  have hV := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) z) hT
  rw [original_model_levi_civita_derivative_add_christoffel,
    original_model_levi_civita_derivative_add_christoffel,
    ← original_cover_christoffel_linear_value, ← original_cover_christoffel_linear_value] at hV
  change fderiv ℝ (fun _ : Model 4 => w) z v + originalCoverChristoffelLinear g z v w =
    fderiv ℝ (fun _ : Model 4 => v) z w + originalCoverChristoffelLinear g z w v at hV
  simpa only [fderiv_const_apply, ContinuousLinearMap.zero_apply, zero_add] using hV


def ExpectedB2839ActualCenteredCoverWeakRows : Prop :=
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientT2;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let E := S.bundle;
    let J := S.adjoint;
    let V := ASDAdjoint.AdjointModel;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let g := S.metricData.metric;
    let μ := S.measure;
    let R₀ := S.reference.val.val;
    let D₀ := S.nativeAdjoint;
    let e := S4StereographicMetric.basis;
    ∀ (hG : S.GeometryConditions) (x : S.Configuration) (F : ASDClosedGraph.TwoForm E),
      ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference D₀ S.order x F →
      ∀ (s : Completion.Surface disk) (c : Model 4) (R : ℝ),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let Ω := Metric.ball c R;
        let α := S.metricData.normalConnections s;
        let B := S.metricData.surfaceMetrics s;
        let gC := actualCoverSmoothMetric ν B α (hG.metric.2.1.2.1 s);
        let gram := CovariantSobolev.metricGram gC;
        let Γ := originalCoverChristoffelLinear gC;
        ASDGeometry.normalProjection c = 0 → 0 < R →
        Metric.closedBall c R ⊆ U →
        ∀ (K₀ Oweak Uplateau : Set (Model 4)) (θ : Model 4 → ℝ),
          IsCompact K₀ → K₀ ⊆ Ω → IsOpen Oweak → Oweak ⊆ K₀ → Uplateau ⊆ Oweak →
          Continuous θ → (∀ z ∈ K₀, 0 ≤ θ z ∧ θ z ≤ 1) →
          (∀ z ∈ Uplateau, θ z = 1) →
          let μ₀ := (volume : Measure (Model 4)).restrict K₀;
          ∃ (a : ASDAdjoint.CovariantTensor E 1) (da : ASDAdjoint.CovariantTensor E 2)
            (Fref : ASDClosedGraph.TwoForm E)
            (BC : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
            (L : (V →L[ℝ] V) →L[ℝ] V),
            let ad := originalModelCommutatorBilinear;
            let r := fun i z => L (BC z (e i));
            let h := originalActualOffAxisCoverTensor E J C 1 a;
            let k := originalActualOffAxisCoverTensor E J C 2 da;
            let A : Fin 4 → Model 4 → V := fun i z => r i z + h z ![e i];
            let D : Fin 4 → Fin 4 → Model 4 → V := fun i j z =>
              fderiv ℝ (r j) z (e i) + k z ![e i,e j] - BC z (e i) (h z ![e j]) +
                ∑ l : Fin 4, (Γ z (e i) (e j)).ofLp l • h z ![e l];
            let raw := nativeObservedEnergyDensity gram A D;
            let cutoff := nativeCutoffEnergyDensity K₀ θ gram A D;
            ASDDomains.PhysicalRealization E J S.atlas g μ R₀ D₀ 1 (S.order-1) (fun _ => 1) x a ∧
            CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val ASDDomains.coefficientBasis a da ∧
            ASDClosedGraph.CurvatureRepresents E R₀ Fref ∧
            ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F ∧
            ASDAdjoint.CoverConnectionCondition E C J R₀ D₀ BC ∧ Function.LeftInverse L ad ∧
            (∀ i z, z ∈ Ω → ad (r i z) = BC z (e i)) ∧
            OriginalNativeAffineWeakRows K₀ Oweak A D ∧
            (∀ i, MemLp (A i) 4 μ₀) ∧ (∀ i j, MemLp (D i j) 2 μ₀) ∧
            (∀ᵐ z ∂μ₀, ∃ hz : z ∈ U₀, ∀ i j,
              let y : U₀ := ⟨z,hz⟩;
              let q := ASDAdjoint.coverPoint ν C.chart y;
              curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
                C.fiberIsometry y (F q ![ASDAdjoint.coverTangent ν C.chart y (e i),
                  ASDAdjoint.coverTangent ν C.chart y (e j)])) ∧
            IntegrableOn raw K₀ (volume : Measure (Model 4)) ∧
            Integrable cutoff (volume : Measure (Model 4)) ∧
            (∀ z, 0 ≤ cutoff z) ∧ (∀ z ∉ K₀, cutoff z = 0) ∧
            EqOn cutoff raw Uplateau ∧ (∫ z, cutoff z) ≤ (∫ z in K₀, raw z)

end KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
