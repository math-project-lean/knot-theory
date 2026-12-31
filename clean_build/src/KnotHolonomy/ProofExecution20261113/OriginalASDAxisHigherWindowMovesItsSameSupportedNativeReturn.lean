import KnotHolonomy.ProofExecution20261113.OriginalASDAxisNativePatchKeepsTheSameLowReadAndAllItsOrderedSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientEndSlabTransportsItsActualFullAxisScalarCore
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch
import KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisHigherWindowMovesItsSameSupportedNativeReturn

universe u


open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm

open private conjDeck embedAdF encodeLp encodeLp_coeFn isometry_measurePreserving_ball
  translate_deck_core_and_cutoff contDiff_coord_symm_embed wordDeriv_clm_comp wordDeriv
  from KnotHolonomy.ProofExecution20261113.OriginalASDLocalizedEquivariantHighSolutionReturnsItsActualNativePatch

open private weighted_jets_zero_on_open from
  KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore

open private jet_sum_mono from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet

private abbrev V4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev nAd := Module.finrank ℝ Ad
private abbrev AdF := EuclideanSpace ℝ (Fin nAd)
private abbrev Cf0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => V4) Ad
private abbrev ScalarCoord := EuclideanSpace ℝ (TensorHSReadout.Index 4 nAd 0)
private abbrev Word := List (Fin 4)
private abbrev d₀ (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private theorem scalar_coordinate_inverse_value (e : Ad ≃ₗᵢ[ℝ] AdF)
    (coord : Cf0 ≃L[ℝ] ScalarCoord)
    (hCoord : ∀ (v : Cf0) (i : TensorHSReadout.Index 4 nAd 0),
      (coord v).ofLp i = e (v (fun j => d₀ (i.1 j))) i.2)
    (a : AdF) (v : Fin 0 → V4) :
    (coord.symm (embedAdF a)) v = e.symm a := by
  apply e.injective
  rw [e.apply_symm_apply]
  ext j
  have hEq := hCoord (coord.symm (embedAdF a)) (Fin.elim0, j)
  rw [coord.apply_symm_apply] at hEq
  have hv : v = fun l : Fin 0 => d₀ (Fin.elim0 l) := Subsingleton.elim _ _
  rw [hv]
  exact hEq.symm

/-- The same punctured read transports to the smaller flat chart because the
original cone density is positive and the smaller chart is contained in the ball. -/
private theorem smaller_puncture_is_absolutely_continuous
    (Off : Set V4) (hOff : MeasurableSet Off)
    (Q W : Set V4) (hQW : Q ⊆ W) (hW : MeasurableSet W)
    (ρ : V4 → ℝ) (hρ : Measurable ρ) (hPos : ∀ x, 0 < ρ x) :
    let vol := (volume : Measure V4);
    let inc := (Subtype.val : Off → V4);
    (vol.restrict Q).comap inc ≪
      ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W) := by
  intro vol inc
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff
  have hLe : (vol.restrict Q).comap inc ≤ (vol.comap inc).restrict (inc ⁻¹' W) := by
    rw [hInc.comap_restrict]
    exact Measure.restrict_mono (preimage_mono hQW) le_rfl
  refine (Measure.absolutelyContinuous_of_le hLe).trans ?_
  rw [restrict_withDensity (hInc.measurable hW)]
  apply withDensity_absolutelyContinuous'
    ((hρ.comp hInc.measurable).ennreal_ofReal.aemeasurable)
  exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne'

private theorem cutoff_native_scalar_memLp
    {P Z : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (β : P → ℝ) (hβMeas : Measurable β) (hβ : ∀ q, 0 ≤ β q ∧ β q ≤ 1)
    (x : P → Z) (hx : MemLp x 2 μ) :
    MemLp (fun q => β q • x q) 2 μ := by
  apply hx.of_le_mul (c := 1)
    (hβMeas.aestronglyMeasurable.smul hx.aestronglyMeasurable)
  refine Eventually.of_forall fun q => ?_
  change ‖β q • x q‖ ≤ 1 * ‖x q‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ q).1, one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hβ q).2

-- Keep the original descent as the section at every order, including orders
-- above the one used to form the completed local patch.
set_option linter.style.haveILetI false in
private theorem actual_compact_descent_is_supported_and_has_every_native_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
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
    ∀ hGeom : S.GeometryConditions,
    let Adj := ASDAdjoint.Fiber S.bundle;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let AdjMap := Ad →L[ℝ] Ad;
    let TanMap := V4 →L[ℝ] V4;
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt Ad Adj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt Ad Adj a).symmL ℝ q))) →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt V4 Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt V4 Tan q).symmL ℝ q))) →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let φ := ASDGeometry.uniformizingMap G ν C.chart;
      let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
      ∀ Q : Set V4, IsCompact Q → Q ⊆ U →
      let Phys := {q : P | q.val ∈ φ '' Q};
      IsClosed Phys → (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
      ∀ θ : V4 → Cf0, ContDiff ℝ ∞ θ → tsupport θ ⊆ Q →
        (∀ (j : ℤ) (z : V4) (v : Fin 0 → V4),
          θ (ASDAdjoint.deckCoordinates ν j z)
            (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v i)) =
          C.isotropy j (θ z v)) →
        let T := actualOriginalCoverTensorDescend S hGeom s 0 θ;
        CovariantSobolev.SmoothTensor Ad T →
        (∀ q ∉ Phys, T q = 0) ∧
        ∀ j : ℕ, MemLp (CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) T j) 2 S.measure := by
  classical
  intro G P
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
  letI : BorelSpace P := ⟨rfl⟩
  intro hGeom Adj Tan AdjMap TanMap hAdj hTan s C U φ Off pc Q hQ hQU Phys hClosed hPhys
    θ hθ hSupp hDeck T hSmooth
  have hRead (z : Off) (v : Fin 0 → V4) :
      θ z.val v = C.fiberIsometry z
        (T (pc z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) :=
    (actual_original_descended_tensor_cover_read S hGeom s 0 θ hDeck z v).symm
  have hZero (q : P) (hq : q ∉ Phys) : T q = 0 := by
    by_cases hCover : ∃ z : Off, pc z = q
    · obtain ⟨z, rfl⟩ := hCover
      have hz : z.val ∉ Q := fun h => hq ((hPhys z).mpr h)
      have hθz : θ z.val = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hSupp h))
      apply ContinuousMultilinearMap.ext
      intro v
      have hv : v = fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → V4) i) :=
        Subsingleton.elim _ _
      apply (C.fiberIsometry z).injective
      rw [hv, ← hRead z 0, hθz]
      simp
    · exact actual_original_cover_tensor_descend_zero_off_image S hGeom s 0 θ q hCover
  refine ⟨hZero, ?_⟩
  let WJ (j : ℕ) := CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val
    ASDDomains.coefficientBasis (fun _ => 1) T j
  have hExterior (j : ℕ) (z : Off) (hz : z.val ∉ Q) : WJ j (pc z) = 0 :=
    weighted_jets_zero_on_open S.metricData.metric S.nativeAdjoint.val ASDDomains.coefficientBasis
      T hClosed.isOpen_compl hZero j (pc z) (fun h => hz ((hPhys z).mp h))
  obtain ⟨_, _, coords, _, _, _, hOperators⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  let coord : Cf0 ≃L[ℝ] ScalarCoord := coords 0
  let H (j : ℕ) (z : V4) :=
    ∑ l : Fin (j + 1), ∑ i : Fin l.val → Fin 4, ‖wordDeriv (List.ofFn i) (coord ∘ θ) z‖
  have hEst (j : ℕ) : ∃ D > (0 : ℝ), ∀ z : Off, z.val ∈ Q → ‖WJ j (pc z)‖ ≤ D * H j z.val := by
    obtain ⟨_, _, _, hEstimate⟩ := hOperators 0 j
    obtain ⟨D, hD, _, hBound⟩ := hEstimate Q hQ hQU
    exact ⟨D, hD, hBound T hSmooth θ hθ.contDiffOn hRead⟩
  obtain ⟨_, _, _, hMake⟩ :=
    OriginalASDScalarFullAxisDescentsEnterEveryMeasuredNativeCore.the_actual_compact_full_axis_scalar_descents_enter_the_same_native_core_at_every_order
      S hGeom hAdj hTan s Q hQ hQU
  intro j
  choose D hD hPoint using fun l : Fin (j + 1) => hEst l.val
  let B : ℝ := 1 + ∑ l, D l
  have hB : 0 ≤ B := add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => (hD l).le)
  have hInside (l : Fin (j + 1)) (z : Off) (hz : z.val ∈ Q) :
      ‖WJ l.val (pc z)‖ ≤ B * H j z.val := by
    have hle : D l ≤ B :=
      (Finset.single_le_sum (fun i _ => (hD i).le) (Finset.mem_univ l)).trans
        (le_add_of_nonneg_left zero_le_one)
    have hMono : H l.val z.val ≤ H j z.val :=
      jet_sum_mono (Nat.le_of_lt_succ l.isLt)
        (fun m i => ‖wordDeriv (List.ofFn i) (coord ∘ θ) z.val‖) (fun _ _ => norm_nonneg _)
    have hNonneg : 0 ≤ H l.val z.val :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact (hPoint l z hz).trans (mul_le_mul hle hMono hNonneg hB)
  obtain ⟨a, ha, _, _, _⟩ := hMake j coord.toContinuousLinearMap θ hθ hSupp hDeck
    (fun l => hExterior l.val) B hB hInside
  have hMem := a.val.property.2 (Fin.last j)
  have hEq : a.val.val = T := ha
  have hMem' : MemLp (CovariantSobolev.weightedJet Ad S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) a.val.val j) 2 S.measure := hMem
  rw [hEq] at hMem'
  exact hMem'


set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_original_axis_higher_window_moves_its_actual_all_order_supported_native_return :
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
  0 < ν →
  S.GeometryConditions →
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
  let endMap := fun i : Bool => ASDGeometry.openEndMap (d := disk) i;
  let Z0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let WJ := fun (T : ASDAdjoint.CovariantTensor E 0) (j : ℕ) =>
    CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j;
  ∀ (reducible : Bool → Prop), S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ i, IsOpen (region i)) →
    (∀ i q, q ∈ region i ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap i z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G i z hz = q) →
    (∀ i z (hz : endMap i z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime i (ASDGeometry.endPoint G i z hz) = z.2.val) →
    ∀ (endSide : Bool) (a : ℝ) (ha : 0 ≤ a),
      ∀ (p₀ : UnitS3 × Completion.PositiveTime),
        endMap endSide p₀ ∉ Set.range (Completion.surfaceMap disk) →
        let tail := {q : P | q ∈ region endSide ∧ 1 + a < readTime endSide q};
        ∃ (shift : OpenPartialHomeomorph P P)
          (Read : P → Z0 →L[ℝ] SU2HilbertTrace.HilbertSU2),
          shift.source = region endSide ∧ shift.target = tail ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ shift shift.source ∧
          ContMDiffOn (𝓡 4) (𝓡 4) ∞ shift.symm shift.target ∧
          (∀ q ∈ region endSide, readTime endSide (shift q) = readTime endSide q + a) ∧
          (∀ (z : UnitS3 × Completion.PositiveTime)
            (hz : endMap endSide z ∉ Set.range (Completion.surfaceMap disk))
            (_ht : 1 < z.2.val),
            shift (ASDGeometry.endPoint G endSide z hz) =
              ASDGeometry.endPoint G endSide (originalCylinderTimeShift a ha z)
                (original_actual_end_time_shift_preserves_complement G endSide z hz a ha)) ∧
          (∀ q ∈ region endSide, Function.Injective (Read q)) ∧
          (∀ q ∈ region endSide, ∀ T : ASDAdjoint.CovariantTensor E 0,
            Read q (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q)) =
              AdjointModelIdentification.modelIdentification.val (originalActualAdjointEndCoefficient E endSide q (T q 0))) ∧
          ∀ (A : Set ℝ), IsCompact A → A ⊆ Set.Ioi 1 →
            let src := {q : P | q ∈ region endSide ∧ readTime endSide q ∈ A};
            let dst := {q : P | q ∈ tail ∧ readTime endSide q - a ∈ A};
            ∀ s : Completion.Surface disk,
              let C := S.atlas.charts s;
              let U := ASDGeometry.uniformizingSource G ν C.chart;
              let phi := ASDGeometry.uniformizingMap G ν C.chart;
              let V := Model 4;
              let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
              let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
              let nF := Module.finrank ℝ ad;
              let F := EuclideanSpace ℝ (Fin nF);
              let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
              let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
              let vol := (volume : Measure V);
              let box : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
              let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
              let Tensor := ASDAdjoint.CovariantTensor E 0;
              let native0 := fun (T : Tensor) (q : P) =>
                CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (T q);
              ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
                let act := fun (h : Gamma) (f : V → ad) (x : V) => h.val.2 (f (h.val.1.symm x));
                let isDeck := fun (h : Gamma) (j : ℤ) =>
                  (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
                  (∀ v : ad, h.val.2 v = C.isotropy j v);
                (∀ h : Gamma, ∃ j : ℤ, isDeck h j) → (∀ j : ℤ, ∃ h : Gamma, isDeck h j) →
                ∀ (q₀ : P) (k : ℕ) (x₀ : V) (R r : ℝ), 0 < r → r < R →
                  (∀ h : Gamma, h.val.1 x₀ = x₀) →
                  let ec := originalComplementAdaptedChart G C.chart q₀;
                  Metric.closedBall x₀ R ⊆ U → Metric.closedBall (0 : V) R ⊆ box →
                  (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
                  let W := Metric.ball x₀ R;
                  let Q := Metric.closedBall x₀ r;
                  let Phys := {q : P | q.val ∈ phi '' Q};
                  Phys ⊆ ec.target → (∀ z : Off, pc z ∈ Phys ↔ z.val ∈ Q) →
                  let flat := vol.restrict W;
                  let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
                  let Jet := ASDDomains.JetSpace μ 0 k;
                  let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
                  let coreJet := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k;
                  ∀ (β : P → ℝ) (χ : V → ℝ),
                    Measurable β → (∀ q, 0 ≤ β q ∧ β q ≤ 1) → (∀ q ∉ Phys, β q = 0) →
                    ContDiff ℝ ∞ χ → tsupport χ ⊆ Q →
                    (∀ h : Gamma, ∀ x : V, χ (h.val.1 x) = χ x) →
                    (∀ z : Off, χ z.val = β (pc z)) →
                    ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                      Phys ⊆ src →
                      let Z := CovariantSobolev.JetValue (n := 4)
                        (r := ASDDomains.coefficientDimension) 0 0;
                      ∃ (Dsum Dslot : ℝ), 0 < Dsum ∧ 0 < Dslot ∧
                        ∀ (x0 : Lp Z 2 μ) (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                          let u := G₀ x0;
                          (∀ T : Tensor, (native0 T) =ᵐ[μ] (fun q : P => x0 q) →
                            (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z (T (pc z) 0))) →
                          ∀ jets : List (Fin 4) → Lp F 2 flat,
                            ((fun x : V => jets [] x) =ᵐ[flat] (fun x => e (u x))) →
                            (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                              ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                                  -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) →
                            ∃ (T : Tensor) (x moved : X) (core : ℕ → Core),
                              (∀ q : P, native0 T q = x0 q) ∧ MemLp (native0 T) 2 μ ∧
                              (∀ h : Gamma, act h (fun x : V => u x) =ᵐ[phys] (fun x : V => u x)) ∧
                              ((fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z (T (pc z) 0))) ∧
                              Tendsto (fun j => coreJet (core j)) atTop (𝓝 x.val) ∧
                              (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ Phys → x.val.ofLp j q = 0) ∧
                              (∀ n j, MemLp (WJ (core n).val.val j) 2 μ) ∧
                              (∀ n q, q ∉ Phys → (core n).val.val q = 0) ∧
                              (∀ j : Fin (k+1), ∀ᵐ q ∂μ, q ∉ dst → moved.val.ofLp j q = 0) ∧
                              ((fun q : P => Read q (β q • x0 q)) =ᵐ[μ.restrict (region endSide)]
                                fun q => Read (shift q) (moved.val.ofLp 0 (shift q))) ∧
                              ‖moved‖ = ‖x‖ ∧
                              ((fun q : P => x.val.ofLp 0 q) =ᵐ[μ] (fun q => β q • x0 q)) ∧
                              (‖moved‖ ^ 2 ≤ Dsum * ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4,
                                ‖jets (List.ofFn a)‖ ^ 2) ∧
                              (∀ E : ℝ, 0 ≤ E → (∀ word, word.length ≤ k → ‖jets word‖ ^ 2 ≤ E) →
                                ‖moved‖ ^ 2 ≤ Dslot * E)
 := by
  classical
  intro K disk ν omega S G P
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
  letI : BorelSpace P := ⟨rfl⟩
  intro E J g Aref Dref b ad μ hν hGeom Adj Tan AdjMap TanMap hAdj hTan endMap Z0 WJ
    reducible hWeight region readTime hOpen hRegion hTime endSide a ha p₀ hp₀ tail
  obtain ⟨cyl, hPoint, _, _, hMove⟩ :=
    OriginalASDAmbientEndSlabTransportsItsActualFullAxisScalarCore.the_same_ambient_supported_scalar_core_and_completed_piece_move_to_the_actual_end_slab
      S hGeom hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
  obtain ⟨shift, hSource, hTarget, hf, hfi, _, hShift, hWeightShift, _, _, _,
    Read, hReadInj, hCoeffRead, hSlabMove⟩ := hMove endSide a ha p₀ hp₀
  have hEndInj : Function.Injective (endMap endSide) := by
    cases endSide
    · exact G.innerOpenEnd_openEmbedding.injective
    · exact G.outerOpenEnd_openEmbedding.injective
  have hForward (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap endSide z ∉ Set.range (Completion.surfaceMap disk)) (ht : 1 < z.2.val) :
      shift (ASDGeometry.endPoint G endSide z hz) =
        ASDGeometry.endPoint G endSide (originalCylinderTimeShift a ha z)
          (original_actual_end_time_shift_preserves_complement G endSide z hz a ha) := by
    have hq : ASDGeometry.endPoint G endSide z hz ∈ region endSide :=
      (hRegion endSide _).mpr ⟨z,hz,ht,rfl⟩
    let cz := (cyl endSide).symm ⟨ASDGeometry.endPoint G endSide z hz,hq⟩
    have hc : (cyl endSide cz).val = ASDGeometry.endPoint G endSide z hz :=
      congrArg Subtype.val ((cyl endSide).apply_symm_apply ⟨_,hq⟩)
    let pos := (cz.1.val, (⟨cz.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) cz.2.property⟩ :
      Completion.PositiveTime))
    have hn : pos = z := hEndInj ((hPoint endSide cz).symm.trans (congrArg Subtype.val hc))
    calc
      shift (ASDGeometry.endPoint G endSide z hz) = shift (cyl endSide cz).val :=
        congrArg (fun q => shift q) hc.symm
      _ = (cyl endSide (cz.1, ⟨cz.2.val + a,
        lt_of_lt_of_le cz.2.property (le_add_of_nonneg_right ha)⟩)).val := hShift cz
      _ = _ := by
        apply Subtype.ext
        refine (hPoint endSide _).trans ?_
        exact congrArg (fun w => endMap endSide (originalCylinderTimeShift a ha w)) hn
  refine ⟨shift, Read, hSource, hTarget, hf, hfi, fun q hq => (hWeightShift q hq).1,
    hForward, hReadInj, hCoeffRead, ?_⟩
  intro A hA hApos src dst
  have hSlab := hSlabMove A hA hApos
  intro s C U phi V Off pc nF F e dir δ vol box ρ Tensor native0
    Gamma iGamma act isDeck hFromDeck hToDeck q₀ k x₀ R r hr hrR hx₀Fix
    ec hClosedU hClosedBox hEc W Q Phys hPhysEc hPhysOff flat phys mZ
    Core Jet Native coreJet β χ hβMeas hβ01 hβZero hχSmooth hχSupp hχDeck hχOff X hX hPhysSrc Z

  letI : Fintype Gamma := iGamma
  have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hWOpen : IsOpen W := Metric.isOpen_ball
  have hWClosureSub : closure W ⊆ Metric.closedBall x₀ R := Metric.closure_ball_subset_closedBall
  have hWCompact : IsCompact (closure W) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset isClosed_closure hWClosureSub
  have hWClosureU : closure W ⊆ U := hWClosureSub.trans hClosedU
  have hWEc : ∀ z : Off, z.val ∈ closure W → pc z ∈ ec.target :=
    fun z hz => hEc z (hWClosureSub hz)
  have hQCompact : IsCompact Q := isCompact_closedBall x₀ r
  have hQW : Q ⊆ W := Metric.closedBall_subset_ball hrR
  have hQU : Q ⊆ U := hQW.trans (subset_closure.trans hWClosureU)
  let mQ : Measure V := vol.restrict Q
  have hMQLe : mQ ≤ flat := Measure.restrict_mono hQW le_rfl
  let mOff : Measure Off := Measure.comap (Subtype.val : Off → V) mQ
  have hB1281 :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  have hρSmooth : ContDiff ℝ ∞ ρ := hB1281.1
  have hρPos : ∀ x, 0 < ρ x := hB1281.2.1
  have hρDeckZ : ∀ (j : ℤ) (x : V), ρ (ASDAdjoint.deckCoordinates ν j x) = ρ x := hB1281.2.2.1
  let GammaF : Subgroup ((V ≃ₗᵢ[ℝ] V) × (F ≃ₗᵢ[ℝ] F)) := Gamma.map (conjDeck e).toMonoidHom
  let eGamma : Gamma ≃ GammaF :=
    Subgroup.equivMapOfInjective Gamma (conjDeck e).toMonoidHom (conjDeck e).injective
  letI : Fintype GammaF := Fintype.ofEquiv Gamma eGamma
  have hx₀FixF (h : GammaF) : h.val.1 x₀ = x₀ := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    exact hx₀Fix g₀
  have hρDeckF (h : GammaF) (x : V) : ρ (h.val.1 x) = ρ x := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    obtain ⟨j, hj, _⟩ := hFromDeck g₀
    change ρ (g₀.val.1 x) = ρ x
    rw [hj x]
    exact hρDeckZ j x
  have hχDeckF (h : GammaF) (x : V) : χ (h.val.1 x) = χ x := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    exact hχDeck g₀ x
  have hEucAll :=
    translate_deck_core_and_cutoff nF GammaF U hUOpen x₀ R r hr hrR hx₀FixF hClosedU hClosedBox
      ρ hρSmooth hρPos hρDeckF χ hχSmooth hχSupp hχDeckF k
  let hCoreEuc := hEucAll.choose_spec.2
  have hB1437 :=
    OriginalASDAllOrderCompactCoverApproximationsReturnTheSameClosedScalarJet.the_same_compact_equivariant_all_order_approximations_return_the_actual_closed_native_scalar_jet
      S hν hGeom hAdj hTan s q₀ k W hWOpen hWCompact hWClosureU hWEc
      Q hQCompact hQW hPhysEc hPhysOff
  let coord : Cf0 ≃L[ℝ] ScalarCoord := hB1437.choose
  have hCoordSpec : ∀ (v : Cf0) (i : TensorHSReadout.Index 4 nF 0),
      (coord v).ofLp i = e (v (fun j => d₀ (i.1 j))) i.2 := hB1437.choose_spec.1

  have hCoordSymmEmbed (a : AdF) (v : Fin 0 → V) :
      (coord.symm (embedAdF a)) v = e.symm a :=
    scalar_coordinate_inverse_value e coord hCoordSpec a v
  have hB1437Return := (hB1437.choose_spec.2.choose_spec.2 X hX).choose_spec.2
  let K_lp : Lp AdF 2 mQ →L[ℝ] Lp ScalarCoord 2 mQ := encodeLp mQ

  have hFlatACPhys : flat ≪ phys := by
    apply withDensity_absolutelyContinuous'
      (hρSmooth.continuous.measurable.ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hρPos x)).ne'
  have hOffOpen : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding (Subtype.val : Off → V) :=
    MeasurableEmbedding.subtype_coe hOffOpen.measurableSet

  have hMOffACMZ : mOff ≪ mZ :=
    smaller_puncture_is_absolutely_continuous Off hOffOpen.measurableSet Q W hQW
      hWOpen.measurableSet ρ hρSmooth.continuous.measurable hρPos

  have hPhiCont : ContinuousOn phi U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      fun _ hx' => hx'
  have hPhysClosed : IsClosed Phys :=
    (hQCompact.image_of_continuousOn (hPhiCont.mono hQU)).isClosed.preimage continuous_subtype_val
  have hPhysMeas : MeasurableSet Phys := hPhysClosed.measurableSet

  obtain ⟨Dsum, Dslot, hDsum, hDslot, hLocal⟩ :=
    OriginalASDAxisNativePatchKeepsTheSameLowReadAndAllItsOrderedSupport.the_actual_axis_read_returns_its_cutoff_native_window_and_all_slot_energy
      S hν hGeom hAdj hTan s Gamma hFromDeck hToDeck q₀ k x₀ R r hr hrR hx₀Fix
      hClosedU hClosedBox hEc hPhysEc hPhysOff β χ hβMeas hβ01 hβZero hχSmooth hχSupp
      hχDeck hχOff X hX Phys hPhysMeas Subset.rfl
  refine ⟨Dsum, Dslot, hDsum, hDslot, ?_⟩
  intro x0 G₀ u hGRead jets hJets0 hJetsW
  obtain ⟨T, xLow, _, hTExact, hTMem, huDeck, huRead, _, hLowSupp, _, hLowZero,
    hLowEnergy, hLowSlot⟩ := hLocal x0 G₀ hGRead jets hJets0 hJetsW

  have hJetsInvF (h : GammaF) :
      (fun x : V => h.val.2 (jets [] (h.val.1.symm x))) =ᵐ[flat] fun x => jets [] x := by
    obtain ⟨g₀, rfl⟩ := eGamma.surjective h
    have hMP : MeasurePreserving (g₀.val.1.symm : V → V) flat flat := by
      have hFixSymm : g₀.val.1.symm x₀ = x₀ := by
        have hh := congrArg g₀.val.1.symm (hx₀Fix g₀)
        simpa only [LinearIsometryEquiv.symm_apply_apply] using hh.symm
      exact isometry_measurePreserving_ball x₀ R g₀.val.1.symm hFixSymm
    have h1 := hMP.quasiMeasurePreserving.ae_eq_comp hJets0
    have h2 := hFlatACPhys.ae_eq (huDeck g₀)
    filter_upwards [h1, h2, hJets0] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx1
    change e (g₀.val.2 (e.symm (jets [] (g₀.val.1.symm x)))) = jets [] x
    rw [hx1, e.symm_apply_apply]
    exact (congrArg e hx2).trans hx3.symm
  have hJetsW' : ∀ (word : Word) (i : Fin 4), word.length < k →
      ∀ v : V → F, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W →
        (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
          -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat) :=
    fun word i hw v hv => hJetsW word i hw v hv.1 hv.2.1 hv.2.2
  have hEucInst := hCoreEuc jets hJetsInvF hJetsW'
  let vχ := hEucInst.choose
  have hEuc1 := hEucInst.choose_spec
  let jetsQ₀ := hEuc1.choose
  have hEuc2 := hEuc1.choose_spec
  let approxQ₀ := hEuc2.choose
  have hEuc3 := hEuc2.choose_spec
  have hvχProps := hEuc3.1
  have hApproxQ₀ := hEuc3.2.1
  have hJetsQ₀Zero := hEuc3.2.2.1
  let θ (n : ℕ) : V → Cf0 := fun x => coord.symm (embedAdF (vχ n x))
  let jetsQ (w : Word) : Lp ScalarCoord 2 mQ := K_lp (jetsQ₀ w)
  let approxQ (w : Word) (n : ℕ) : Lp ScalarCoord 2 mQ := K_lp (approxQ₀ w n)
  have hθProps (n : ℕ) :
      ContDiff ℝ ∞ (θ n) ∧ tsupport (θ n) ⊆ Q ∧
      ∀ (j : ℤ) (z : V) (v : Fin 0 → V),
        θ n (ASDAdjoint.deckCoordinates ν j z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν j) z (v i)) =
        C.isotropy j (θ n z v) := by
    refine ⟨contDiff_coord_symm_embed coord (hvχProps n).1, ?_, ?_⟩
    · have hMapZero : coord.symm (embedAdF 0) = 0 := by rw [map_zero, map_zero]
      exact (tsupport_comp_subset (g := fun a : AdF => coord.symm (embedAdF a)) hMapZero (vχ n)).trans
        (hvχProps n).2.1
    · intro j z v
      obtain ⟨g₀, hg₁, hg₂⟩ := hToDeck j
      have hAct := congrFun ((hvχProps n).2.2 (eGamma g₀)) (g₀.val.1 z)
      change e (g₀.val.2 (e.symm (vχ n (g₀.val.1.symm (g₀.val.1 z))))) = vχ n (g₀.val.1 z) at hAct
      rw [LinearIsometryEquiv.symm_apply_apply] at hAct
      have hApply := congrArg e.symm hAct
      rw [e.symm_apply_apply] at hApply
      change (coord.symm (embedAdF (vχ n (ASDAdjoint.deckCoordinates ν j z)))) _ =
        C.isotropy j ((coord.symm (embedAdF (vχ n z))) v)
      rw [hCoordSymmEmbed, hCoordSymmEmbed, ← hg₁ z, ← hApply, hg₂]
  have hApproxQ (word : Word) (hw : word.length ≤ k) :
      (∀ n, (fun z : V => approxQ word n z) =ᵐ[mQ] wordDeriv word (coord ∘ θ n)) ∧
      Tendsto (approxQ word) atTop (𝓝 (jetsQ word)) := by
    refine ⟨fun n => ?_, (K_lp.continuous.tendsto _).comp (hApproxQ₀ word hw).2⟩
    have hComp : coord ∘ θ n = embedAdF.toLinearIsometry.toContinuousLinearMap ∘ vχ n := by
      funext z
      exact coord.apply_symm_apply (embedAdF (vχ n z))
    rw [hComp, wordDeriv_clm_comp embedAdF.toLinearIsometry.toContinuousLinearMap (hvχProps n).1 word]
    filter_upwards [encodeLp_coeFn mQ (approxQ₀ word n), (hApproxQ₀ word hw).1 n] with z hz1 hz2
    exact hz1.trans (congrArg embedAdF hz2)
  have hRet := hB1437Return θ jetsQ approxQ hθProps hApproxQ
  let x : X := hRet.choose
  have hRet1 := hRet.choose_spec
  let core : ℕ → Core := hRet1.choose
  have hRet2 := hRet1.choose_spec

  have hCoreDesc := hRet2.1
  have hCoreLim := hRet2.2.1
  have hxSupp := hRet2.2.2.2.2.1
  have hxZero := hRet2.2.2.2.2.2
  let T' : Tensor := fun q => β q • T q
  have hNativeSmul (q : P) : native0 T' q = β q • native0 T q :=
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b).map_smul (β q) (T q)
  have hT'Mem : MemLp (native0 T') 2 μ := by
    rw [funext hNativeSmul]
    exact cutoff_native_scalar_memLp β hβMeas hβ01 (native0 T) hTMem

  have hPullOff :
      (fun z : Off => (coord.symm (jetsQ [] z.val)) 0) =ᵐ[mOff]
        fun z => C.fiberIsometry z (T' (pc z) 0) := by
    have hOnQ : (fun z : V => (coord.symm (jetsQ [] z)) 0) =ᵐ[mQ] fun z => χ z • u z := by
      filter_upwards [encodeLp_coeFn mQ (jetsQ₀ []), hJetsQ₀Zero, ae_mono hMQLe hJets0] with z hz1 hz2 hz3
      rw [hz1, hz2, hz3]
      rw [hCoordSymmEmbed, map_smul, e.symm_apply_apply]
    have hMeasDom : Measure.map (Subtype.val : Off → V) mOff ≤ mQ := by
      change Measure.map (Subtype.val : Off → V) (Measure.comap (Subtype.val : Off → V) mQ) ≤ mQ
      rw [hInc.map_comap]
      exact Measure.restrict_le_self
    have hOnOff : (fun z : Off => (coord.symm (jetsQ [] z.val)) 0) =ᵐ[mOff] fun z => χ z.val • u z.val :=
      hInc.ae_map_iff.mp (ae_mono hMeasDom hOnQ)
    have huOff : (fun z : Off => u z.val) =ᵐ[mOff] fun z => C.fiberIsometry z (T (pc z) 0) :=
      hMOffACMZ.ae_eq huRead
    filter_upwards [hOnOff, huOff] with z hz1 hz2
    rw [hz1, hz2, hχOff z]
    exact (map_smul (C.fiberIsometry z) (β (pc z)) (T (pc z) 0)).symm
  have hZeroPhys : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ.restrict Phys] native0 T' :=
    hxZero T' hT'Mem hPullOff
  have hZeroAll : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] native0 T' := by
    filter_upwards [(ae_restrict_iff' hPhysMeas).mp hZeroPhys, hxSupp 0] with q hIn hOut
    by_cases hq : q ∈ Phys
    · exact hIn hq
    · rw [hOut hq, hNativeSmul q, hβZero q hq, zero_smul]

  have hNewZero : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ] (fun q => β q • x0 q) := by
    filter_upwards [hZeroAll] with q hq
    exact hq.trans ((hNativeSmul q).trans (congrArg (fun z => β q • z) (hTExact q)))
  have hSameNative : x = xLow := by
    have hSameZero : (fun q : P => x.val.ofLp 0 q) =ᵐ[μ.restrict Set.univ]
        (fun q : P => xLow.val.ofLp 0 q) := by
      rw [Measure.restrict_univ]
      exact hNewZero.trans hLowZero.symm
    have hSameSlots :=
      (OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
        S hGeom k X hX).1 Set.univ isOpen_univ x xLow hSameZero
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext j
    apply Lp.ext
    simpa only [Measure.restrict_univ] using hSameSlots j
  have hExactLim : Tendsto (fun n => coreJet (core n)) atTop (𝓝 xLow.val) := hSameNative ▸ hCoreLim
  have hAllCore (n : ℕ) :
      (∀ q ∉ Phys, (core n).val.val q = 0) ∧ ∀ j, MemLp (WJ (core n).val.val j) 2 μ := by
    have hn : CovariantSobolev.SmoothTensor ad (actualOriginalCoverTensorDescend S hGeom s 0 (θ n)) :=
      (hCoreDesc n) ▸ (core n).val.property.1
    have hh := actual_compact_descent_is_supported_and_has_every_native_slot
      S hGeom hAdj hTan s Q hQCompact hQU hPhysClosed hPhysOff
      (θ n) (hθProps n).1 (hθProps n).2.1 (hθProps n).2.2 hn
    rw [hCoreDesc n]
    exact hh
  have hAllCoreMem (n j : ℕ) : MemLp (WJ (core n).val.val j) 2 μ := (hAllCore n).2 j
  have hAllCoreSupp (n : ℕ) (q : P) (hq : q ∉ Phys) : (core n).val.val q = 0 :=
    (hAllCore n).1 q hq
  obtain ⟨moved, hMovedRead, hMovedSupp, _, hMovedNorm⟩ :=
    hSlab.2 k X hX xLow core hExactLim hAllCoreMem
      (fun n q hq => hAllCoreSupp n q (fun h => hq (hPhysSrc h)))
  have hMovedZero :
      (fun q : P => Read q (β q • x0 q)) =ᵐ[μ.restrict (region endSide)]
        fun q => Read (shift q) (moved.val.ofLp 0 (shift q)) := by
    filter_upwards [ae_restrict_of_ae hLowZero, hMovedRead] with q hx hm
    exact (congrArg (Read q) hx.symm).trans hm
  refine ⟨T, xLow, moved, core, hTExact, hTMem, huDeck, huRead, hExactLim, hLowSupp,
    hAllCoreMem, hAllCoreSupp, hMovedSupp, hMovedZero, hMovedNorm, hLowZero, ?_, ?_⟩
  · rw [hMovedNorm]
    exact hLowEnergy
  · intro B hB hSlot
    rw [hMovedNorm]
    exact hLowSlot B hB hSlot

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisHigherWindowMovesItsSameSupportedNativeReturn

