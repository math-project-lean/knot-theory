import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm ContinuousLinearMap
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise MeasureTheory InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 260000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection

universe u

open private KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.compact_end_band
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.smooth_supported_profile
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.completed_height_smooth_on_original_end
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles

private def plateauProfile (m : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * (t - ((21 / 16 : ℝ) + m))) *
    Real.smoothTransition (8 * (((51 / 16 : ℝ) + m) - t))

private theorem plateauProfile_smooth (m : ℕ) : ContDiff ℝ ∞ (plateauProfile m) := by
  change ContDiff ℝ ∞ (fun t : ℝ =>
    Real.smoothTransition (8 * (t - ((21 / 16 : ℝ) + m))) *
      Real.smoothTransition (8 * (((51 / 16 : ℝ) + m) - t)))
  fun_prop

private theorem plateauProfile_range (m : ℕ) (t : ℝ) :
    0 ≤ plateauProfile m t ∧ plateauProfile m t ≤ 1 := by
  unfold plateauProfile
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

private theorem plateauProfile_one (m : ℕ) {t : ℝ}
    (ht : t ∈ Ioo ((23 / 16 : ℝ) + m) (49 / 16 + m)) :
    plateauProfile m t = 1 := by
  obtain ⟨hl, hr⟩ := ht
  unfold plateauProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith :
      (1 : ℝ) ≤ 8 * (t - ((21 / 16 : ℝ) + m))),
    Real.smoothTransition.one_of_one_le (by linarith :
      (1 : ℝ) ≤ 8 * (((51 / 16 : ℝ) + m) - t)), one_mul]

private theorem plateauProfile_zero (m : ℕ) {t : ℝ}
    (ht : t ∉ Icc ((21 / 16 : ℝ) + m) (51 / 16 + m)) :
    plateauProfile m t = 0 := by
  change ¬ ((21 / 16 : ℝ) + m ≤ t ∧ t ≤ 51 / 16 + m) at ht
  unfold plateauProfile
  by_cases hl : t < (21 / 16 : ℝ) + m
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith :
      8 * (t - ((21 / 16 : ℝ) + m)) ≤ 0), zero_mul]
  · have hr : (51 / 16 : ℝ) + m < t := lt_of_not_ge fun h => ht ⟨le_of_not_gt hl, h⟩
    rw [Real.smoothTransition.zero_of_nonpos (by linarith :
      8 * (((51 / 16 : ℝ) + m) - t) ≤ 0), mul_zero]

set_option linter.style.haveILetI false in
private theorem actual_plateau_and_full_axis_lift
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let M := Completion.Ambient disk
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
    let Time := Completion.PositiveTime
    let Am := fun e (m : ℕ) => E e '' {z : UnitS3 × Time | z.2.val ∈ Icc ((3 / 2 : ℝ) + m) (3 + m)}
    let Bm := fun e (m : ℕ) => E e '' {z : UnitS3 × Time | z.2.val ∈ Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m)}
    let Kphys := fun e (m : ℕ) => E e '' {z : UnitS3 × Time | z.2.val ∈ Icc ((21 / 16 : ℝ) + m) (51 / 16 + m)}
    let Tphys := fun e (m : ℕ) => E e '' {z : UnitS3 × Time | z.2.val ∈ Ioo ((23 / 16 : ℝ) + m) (49 / 16 + m)}
    (∀ e m, IsCompact (Kphys e m) ∧ IsOpen (Tphys e m) ∧
      Am e m ⊆ Tphys e m ∧ Tphys e m ⊆ Kphys e m ∧ Kphys e m ⊆ Bm e m) ∧
    ∃ w : Bool → ℕ → M → ℝ,
      (∀ e m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (w e m) ∧ HasCompactSupport (w e m) ∧
        tsupport (w e m) ⊆ Kphys e m ∧
        (∀ x : M, 0 ≤ w e m x ∧ w e m x ≤ 1) ∧
        (∀ z : UnitS3 × Time, w e m (E e z) = plateauProfile m z.2.val) ∧
        (∀ x ∈ Tphys e m, w e m x = 1) ∧ (∀ x ∉ Kphys e m, w e m x = 0)) ∧
      ∀ e m (s : Completion.Surface disk),
        let C := (S.atlas.charts s).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w e m ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ j : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν j) lift U := by
  classical
  intro G M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E Time Am Bm Kphys Tphys
  let R (e : Bool) := Set.range (E e)
  have hEmbed (e : Bool) : Topology.IsOpenEmbedding (E e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  have hR (e : Bool) : IsOpen (R e) := (hEmbed e).isOpen_range
  have hCompact (e : Bool) (m : ℕ) : IsCompact (Kphys e m) :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.compact_end_band (a := (21 / 16 : ℝ) + m) (b := 51 / 16 + m) (by positivity)).image
      (hEmbed e).continuous
  have hT (e : Bool) (m : ℕ) : IsOpen (Tphys e m) :=
    (hEmbed e).isOpenMap _ (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  have hBands (e : Bool) (m : ℕ) :
      Am e m ⊆ Tphys e m ∧ Tphys e m ⊆ Kphys e m ∧ Kphys e m ⊆ Bm e m := by
    refine ⟨image_mono ?_, image_mono ?_, image_mono ?_⟩
    all_goals
      intro z hz
      obtain ⟨hl, hr⟩ := hz
      constructor <;> linarith
  refine ⟨fun e m => ⟨hCompact e m, hT e m, hBands e m⟩, ?_⟩
  let height := actualCompletedHeight disk
  let w (e : Bool) (m : ℕ) (x : M) : ℝ :=
    if x ∈ R e then plateauProfile m (height x) else 0
  have hValue (e : Bool) (m : ℕ) (x : M) (hx : x ∈ R e) :
      w e m x = plateauProfile m (height x) := ite_eq_left hx
  have hEnd (e : Bool) (m : ℕ) (z : UnitS3 × Time) :
      w e m (E e z) = plateauProfile m z.2.val := by
    rw [hValue e m _ (mem_range_self z)]
    exact congrArg (plateauProfile m) (actualCompletedHeight_openEnd disk e z)
  have hZero (e : Bool) (m : ℕ) (x : M) (hx : x ∉ Kphys e m) : w e m x = 0 := by
    by_cases hr : x ∈ R e
    · obtain ⟨z, rfl⟩ := hr
      rw [hEnd]
      exact plateauProfile_zero m (fun hz => hx ⟨z, hz, rfl⟩)
    · exact ite_eq_right hr
  have hSupport (e : Bool) (m : ℕ) : tsupport (w e m) ⊆ Kphys e m :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hZero e m x h))
      (hCompact e m).isClosed
  have hSmooth (e : Bool) (m : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w e m) :=
    KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEndSlabsHaveLiteralCompactFullAxisPlateaus.smooth_supported_profile (hR e) (hCompact e m).isClosed (image_subset_range _ _)
      (plateauProfile_smooth m) (KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndSquareWeightsHaveTheSameExactTimeProfiles.completed_height_smooth_on_original_end G e)
      (fun x hx => hValue e m x hx) (hZero e m)
  refine ⟨w, ?_, ?_⟩
  · intro e m
    refine ⟨hSmooth e m, (hCompact e m).of_isClosed_subset (isClosed_tsupport _) (hSupport e m),
      hSupport e m, ?_, hEnd e m, ?_, hZero e m⟩
    · intro x
      by_cases hx : x ∈ R e
      · rw [hValue e m x hx]
        exact plateauProfile_range m _
      · have he : w e m x = 0 := ite_eq_right hx
        simp [he]
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact (hEnd e m z).trans (plateauProfile_one m hz)
  · intro e m s C U lift
    let F := ASDGeometry.uniformizingMap G ν C

    let O := U ∩ F ⁻¹' (E e '' {z : UnitS3 × Time | 1 < z.2.val})
    have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C
    have hF : ContinuousOn F U :=
      C.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hx => hx)
    have hTimeData :=
      OriginalASDFullAxisEndTimeHasTheSameParallelPhysicalDifferential.the_same_original_outward_end_time_is_parallel_and_smooth_across_its_axis
        S hGeom s e
    obtain ⟨_gc, _hMetric, hO, hTime, _hDeck, _hTimeJets⟩ := hTimeData
    have hTimeO : ContDiffOn ℝ ∞ (height ∘ F) O := hTime
    have hEq : EqOn lift (plateauProfile m ∘ height ∘ F) O := by
      intro x hx
      obtain ⟨z, _, hz⟩ := hx.2
      exact hValue e m (F x) ⟨z, hz⟩
    have hIn (x : Model 4) (hx : x ∈ U) (hk : F x ∈ Kphys e m) : x ∈ O := by
      obtain ⟨z, hz, hzEq⟩ := hk
      have hl : (21 / 16 : ℝ) + m ≤ z.2.val := hz.1
      have hearly : (1 : ℝ) < z.2.val := by linarith [Nat.cast_nonneg (α := ℝ) m]
      exact ⟨hx, z, hearly, hzEq⟩
    refine ⟨?_, fun j x hx => congrArg (w e m) ((S.atlas.charts s).deck_base j x hx)⟩
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    by_cases hk : F x ∈ Kphys e m
    · have hxo := hIn x hx hk
      have hgerm : ∀ᶠ y in 𝓝 x, y ∈ O := (show IsOpen O from hO).mem_nhds hxo
      exact (((plateauProfile_smooth m).comp_contDiffOn hTimeO x hxo).contDiffAt
        (show O ∈ 𝓝 x from hgerm)).congr_of_eventuallyEq (hgerm.mono hEq)
    · have hW : IsOpen (U ∩ F ⁻¹' (Kphys e m)ᶜ) :=
        hF.isOpen_inter_preimage hU (hCompact e m).isClosed.isOpen_compl
      have hgerm : ∀ᶠ y in 𝓝 x, y ∈ U ∩ F ⁻¹' (Kphys e m)ᶜ :=
        hW.mem_nhds ⟨hx, hk⟩
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hgerm.mono (fun y hy => hZero e m (F y) hy.2))

open private KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.coordD
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.next_ordered_coefficients
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.rectangularMatrixOperator
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.rectangularMatrixOperator_smooth
  KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.coefficient_compact_bound
  from KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

local notation "coordD" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.coordD
local notation "next_ordered_coefficients" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.next_ordered_coefficients
local notation "rectangularMatrixOperator" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.rectangularMatrixOperator
local notation "rectangularMatrixOperator_smooth" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.rectangularMatrixOperator_smooth
local notation "coefficient_compact_bound" => KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators.coefficient_compact_bound

set_option linter.style.haveILetI false in
private theorem regular_one_form_coordinate_expansion :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let R := fun k => CovariantSobolev.tensorRank 1 k;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let d := fun i : Fin 4 => EuclideanSpace.basisFun (Fin 4) ℝ i;
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 1) g a bF;
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g A.val.val DA a bF k;
    let δ := fun (i : Fin 4) (f : V → W 1) (x : V) => fderiv ℝ f x (d i);
    let ordinary := fun (word : List (Fin 4)) (f : V → W 1) => word.foldr δ f;
    let cov := fun (f : V → W 1) (k : ℕ) =>
      Nat.rec (motive := fun k => V → W (R k)) f (fun k prev => op (R k) prev) k;
    ∀ k : ℕ,
      ∃ coeff : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → V → (W 1 →L[ℝ] W (R k)),
        (∀ j i, ContDiffOn ℝ ∞ (coeff j i) U) ∧
        (∀ f : V → W 1, ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
          cov f k z =
            ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, coeff j i z (ordinary (List.ofFn i) f z)) ∧
        (∀ (T : ASDAdjoint.CovariantTensor E 1) (hT : CovariantSobolev.SmoothTensor ad T),
          ∀ z ∈ U,
            cov (read0 T) k z =
              AdjointTensorChartReadout.localReadout E J
                (p := CovariantSobolev.tensorRank 1 k) g a bF
                  (AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT k) z) ∧
        ∀ (Q : Set V), IsCompact Q → Q ⊆ U → ∃ C > (0 : ℝ),
          ∀ (J₀ : (j : Fin (k + 1)) → (Fin j.val → Fin 4) → W 1) (z : V), z ∈ Q →
            ‖∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, coeff j i z (J₀ j i)‖ ≤
              C * ∑ j : Fin (k + 1), ∑ i : Fin j.val → Fin 4, ‖J₀ j i‖ := by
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
  intro E J g ad _hGeom A DA a V I W R U d bF read0 op δ ordinary cov k
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  let principal (p : ℕ) (i : Fin 4) (z : V) : W p →L[ℝ] W (p+1) :=
    rectangularMatrixOperator
      (AdjointTensorLocalOperator.principalMatrix G g a ASDDomains.coefficientDimension p i z)
  let lower (p : ℕ) (z : V) : W p →L[ℝ] W (p+1) :=

    rectangularMatrixOperator (AdjointTensorLocalOperator.zeroOrderMatrix E J g A.val.val DA a bF p z)
  have hPrincipal (p : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (principal p i) U :=
    rectangularMatrixOperator_smooth _ (AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g a _ p i)
  have hLower (p : ℕ) : ContDiffOn ℝ ∞ (lower p) U :=
    rectangularMatrixOperator_smooth _ (AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g A.val.val DA a bF p)
  have hOp (p : ℕ) (f : V → W p) (z : V) :
      op p f z = (∑ i, principal p i z (coordD d i f z)) + lower p z (f z) := rfl
  have hNative (n : ℕ) (T : ASDAdjoint.CovariantTensor E 1)
      (hT : CovariantSobolev.SmoothTensor ad T) (z : V) (hz : z ∈ U) :
      cov (read0 T) n z =
        AdjointTensorChartReadout.localReadout E J g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT n) z := by
    induction n generalizing z with
    | zero =>
      rw [AdjointHigherCovariantJets.smoothJetTensor_zero]
      rfl
    | succ n ih =>
      let TN := AdjointHigherCovariantJets.smoothJetTensor E J g A.val.val DA T hT n
      have hTN := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A.val.val DA T hT n
      let Rn := AdjointTensorChartReadout.localReadout E J g a bF TN
      have hEq : cov (read0 T) n =ᶠ[𝓝 z] Rn := by
        filter_upwards [hU.mem_nhds hz] with x hx
        exact ih x hx
      have hStep : op (R n) (cov (read0 T) n) z = op (R n) Rn z := by
        have hDir (i : Fin 4) :
            coordD d i (cov (read0 T) n) z = coordD d i Rn z := by
          change fderiv ℝ (cov (read0 T) n) z (d i) = fderiv ℝ Rn z (d i)
          rw [hEq.fderiv_eq]
        simp only [hOp, hDir, hEq.eq_of_nhds]
        rfl
      change op (R n) (cov (read0 T) n) z = _
      rw [hStep, AdjointHigherCovariantJets.smoothJetTensor_succ]
      exact AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
        E J g A.val.val DA a bF (R n) TN hTN z hz
  have hExpansion (n : ℕ) :
      ∃ C : (j : Fin (n+1)) → (Fin j.val → Fin 4) → V → (W 1 →L[ℝ] W (R n)),
        (∀ j w, ContDiffOn ℝ ∞ (C j w) U) ∧
        ∀ f : V → W 1, ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
          cov f n z = ∑ j, ∑ w, C j w z (ordinary (List.ofFn w) f z) := by
    induction n with
    | zero =>
      refine ⟨fun _ _ _ => ContinuousLinearMap.id ℝ (W 1), fun _ _ => contDiffOn_const, ?_⟩
      intro f _hf z _hz
      rw [Fin.sum_univ_one]
      have hEmpty : (Finset.univ : Finset (Fin 0 → Fin 4)) = {Fin.elim0} := by
        ext w
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim _ _
      rw [hEmpty, Finset.sum_singleton]
      rfl
    | succ n ih =>
      obtain ⟨C,hSmooth,hRep⟩ := ih
      obtain ⟨C',hSmooth',hRep'⟩ :=
        next_ordered_coefficients d hU n C hSmooth (principal (R n)) (lower (R n))
          (hPrincipal (R n)) (hLower (R n))
      refine ⟨C', hSmooth', ?_⟩
      intro f hf z hz
      change op (R n) (cov f n) z = _
      rw [hOp]
      exact hRep' f (cov f n) hf (hRep f hf) z hz
  obtain ⟨C,hSmooth,hRep⟩ := hExpansion k
  exact ⟨C,hSmooth,hRep,fun T hT z hz => hNative k T hT z hz,
    coefficient_compact_bound C hSmooth⟩


open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain
local notation "wordDerivative" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative_foldr
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative_clm
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.exists_fixedDirections
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.nonnegPrefixSum_le
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative_congr_on
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.positive_linear_bound
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.actual_uniformizing_open_image
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain

local notation "ambient_cutoff_tensor_smooth" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth
local notation "wordDerivative_foldr" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative_foldr
local notation "wordDerivative_clm" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative_clm
local notation "exists_fixedDirections" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.exists_fixedDirections
local notation "nonnegPrefixSum_le" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.nonnegPrefixSum_le
local notation "wordDerivative_congr_on" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.wordDerivative_congr_on
local notation "positive_linear_bound" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.positive_linear_bound
local notation "actual_uniformizing_open_image" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.actual_uniformizing_open_image

section FullCoverBound

attribute [local instance] originalCoverAdjointNormedGroup originalCoverAdjointNormedSpace
  originalCoverTensorNormedGroup originalCoverTensorNormedSpace

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem full_cover_one_form_cutoff_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ) (_hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w),
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (s : Completion.Surface disk),
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Z := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := ASDAdjoint.coverPoint ν C.chart;
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U → ∀ k : ℕ,
    ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
      let Tφ : ASDAdjoint.CovariantTensor E 1 := fun q => w q.val • T q;
      let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 1) n q =>
        ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T n q‖;
      ∀ (z : Z), z.val ∈ Q → ∀ j : Fin (k+1),
        JetNorm Tφ j.val (pc z) ≤ B * ∑ l : Fin (k+1), JetNorm T l.val (pc z) := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P

  intro E J g Aref Dref ad hGeom w hw hLift s C U Z pc Q hQ hQU k
  classical
  let ψ := w ∘ ASDGeometry.uniformizingMap G ν C.chart
  have hψ : ContDiffOn ℝ ∞ ψ U := (hLift s).1
  let dir (i : Fin 4) := EuclideanSpace.single i (1 : ℝ)
  let word (n : ℕ) (i : Fin n → Fin 4) := (List.ofFn i).map dir
  have hWord (j : Fin (k+1)) (i : Fin j.val → Fin 4) :
      ∃ dirs : ℕ → Model 4, ∀ f : Model 4 → OriginalCoverJetSpace 1 0,
        originalFixedDirectionalIterate (OriginalCoverJetSpace 1) (Model 4) dirs f j.val =
          wordDerivative f (word j.val i) := by
    simpa only [word, List.length_map, List.length_ofFn] using
      exists_fixedDirections (OriginalCoverJetSpace 1) (word j.val i)
  choose dirs hDirs using hWord
  have hLower (j : Fin (k+1)) (i : Fin j.val → Fin 4) :=
    same_original_raw_cover_mixed_derivative_bound_by_native_CFC_jets
      S hGeom s 1 (dirs j i) ψ hψ j.val Q hQ hQU
  choose B hB hLowerValue using hLower
  obtain ⟨Bc,gc,coord,hBc,hMetric,hCoord,hAll⟩ :=
    OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators.the_original_full_cover_covariant_jets_are_the_literal_finite_ordered_coordinate_combinations
      S hGeom s
  have hUpper (j : Fin (k+1)) := hAll 1 j.val
  choose coefficient hCoeffSmooth hCoeffValue hCoeffBound using hUpper
  have hCompact (j : Fin (k+1)) := hCoeffBound j Q hQ hQU
  choose D hD hCompactCoeff hUpperValue using hCompact
  let L : OriginalCoverTensorSpace 1 →L[ℝ]
      EuclideanSpace ℝ (TensorHSReadout.Index 4 (Module.finrank ℝ ASDAdjoint.AdjointModel) 1) :=
    (coord 1).toContinuousLinearMap
  obtain ⟨Lbound, hLbound, hL⟩ := L.bound
  let A : ℝ := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, B j i
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg fun i _ => (hB j i).le)
  have hBA (j : Fin (k+1)) (i : Fin j.val → Fin 4) : B j i ≤ A :=
    (Finset.single_le_sum (fun i _ => (hB j i).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l : Fin (k+1) => ∑ i : Fin l.val → Fin 4, B l i)
        (fun l _ => Finset.sum_nonneg fun i _ => (hB l i).le) (Finset.mem_univ j))
  let count (m : ℕ) : ℝ := ∑ l : Fin (m+1), (Fintype.card (Fin l.val → Fin 4) : ℝ)
  have hCount (m : ℕ) : 0 ≤ count m :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let E₀ : ℝ := ∑ j : Fin (k+1), D j * count j.val
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun j _ => mul_nonneg (hD j).le (hCount j.val))
  let C₀ : ℝ := Lbound * (A * (k+1))
  have hC₀ : 0 ≤ C₀ := mul_nonneg hLbound.le (mul_nonneg hA (by positivity))
  refine ⟨E₀ * C₀, mul_nonneg hE₀ hC₀, ?_⟩
  intro T hT hOrb Tφ JetNorm z hz j
  obtain ⟨θ,hθ,hθread,_⟩ := hOrb s
  let θφ : Model 4 → OriginalCoverTensorSpace 1 := fun x => ψ x • θ x
  have hθφ : ContDiffOn ℝ ∞ θφ U := hψ.smul hθ
  obtain ⟨hSmooth,_,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 1 T hT hOrb
  have hθφread (y : Z) (v : Fin 1 → Model 4) :
      θφ y.val v = C.fiberIsometry y
        (Tφ (pc y) (fun i => ASDAdjoint.coverTangent ν C.chart y (v i))) := by
    change ψ y.val • θ y.val v = _
    rw [hθread]
    change w (pc y).val • C.fiberIsometry y
      (T (pc y) (fun i => ASDAdjoint.coverTangent ν C.chart y (v i))) = _
    simp only [Tφ, smul_apply, map_smul]
  let q := pc z
  let R : ℝ := ∑ l : Fin (k+1), JetNorm T l.val q
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hRead (n : ℕ) :
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
          ASDDomains.coefficientBasis
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT n q) =
        CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T n q := by
    symm
    simpa only [one_smul] using
      (LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
        ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T n q
        (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT n q)
        (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT n q).symm)
  have hOrd (l : Fin (k+1)) (i : Fin l.val → Fin 4) :
      ‖wordDerivative (coord 1 ∘ θφ) (word l.val i) z.val‖ ≤ C₀ * R := by
    have hReadBound := hLowerValue l i T hT θ hθ hθread z hz
    have hDeriv :
        wordDerivative (coord 1 ∘ θφ) (word l.val i) z.val =
          L (wordDerivative θφ (word l.val i) z.val) :=
      wordDerivative_clm C.uniformizing_open L θφ hθφ _ z.val (hQU hz)
    have hPhysicalBound :
        ‖originalFixedDirectionalIterate (OriginalCoverJetSpace 1) (Model 4) (dirs l i) θφ l.val z.val‖ ≤
          B l i * ∑ n : Fin (l.val+1), JetNorm T n.val q := by
      refine hReadBound.trans_eq (congrArg (fun x : ℝ => B l i * x) ?_)
      refine Finset.sum_congr rfl (fun n _ => ?_)
      exact congrArg norm (hRead n.val)
    have hpref := nonnegPrefixSum_le (Nat.le_of_lt_succ l.isLt)
      (fun n => JetNorm T n q) (fun _ => norm_nonneg _)
    have hm : (l.val+1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt)
    have hUnmapped : ‖wordDerivative θφ (word l.val i) z.val‖ ≤ (A * (k+1)) * R := by
      have hFixed :
          originalFixedDirectionalIterate (OriginalCoverJetSpace 1) (Model 4) (dirs l i) θφ l.val z.val =
            wordDerivative θφ (word l.val i) z.val := congrFun (hDirs l i θφ) z.val
      calc
        _ = _ := congrArg norm hFixed.symm
        _ ≤ B l i * ∑ a : Fin (l.val+1), JetNorm T a.val q := hPhysicalBound
        _ ≤ A * ((k+1) * R) := mul_le_mul (hBA l i)
          (hpref.trans (mul_le_mul_of_nonneg_right hm hR)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
        _ = _ := by ring
    rw [hDeriv]
    exact (hL _).trans ((mul_le_mul_of_nonneg_left hUnmapped hLbound.le).trans_eq (by
      dsimp [C₀]
      ring))
  let cap (l : Fin (j.val+1)) : Fin (k+1) :=
    ⟨l.val,l.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))⟩
  have hOut := hUpperValue j Tφ hSmooth θφ hθφ hθφread z hz
  have hSum :
      (∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4,
        ‖wordDerivative (coord 1 ∘ θφ) (word l.val i) z.val‖) ≤ count j.val * (C₀ * R) := by
    dsimp only [count]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    calc
      _ ≤ ∑ _i : Fin l.val → Fin 4, C₀ * R := Finset.sum_le_sum fun i _ => hOrd (cap l) i
      _ = _ := by simp
  simp only [word, wordDerivative_foldr] at hSum
  have hTotal : D j * count j.val ≤ E₀ :=
    Finset.single_le_sum (fun l _ => mul_nonneg (hD l).le (hCount l.val)) (Finset.mem_univ j)
  calc
    _ ≤ _ := hOut
    _ ≤ D j * (count j.val * (C₀ * R)) := mul_le_mul_of_nonneg_left hSum (hD j).le
    _ = (D j * count j.val) * C₀ * R := by ring
    _ ≤ E₀ * C₀ * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTotal hC₀) hR

end FullCoverBound

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem regular_one_form_cutoff_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (a : P),
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let c := extChartAt (𝓡 4) a;
    ∀ (Q : Set (Model 4)), IsCompact Q → Q ⊆ U → ∀ k : ℕ,
    ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
      let Tφ : ASDAdjoint.CovariantTensor E 1 := fun q => w q.val • T q;
      let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 1) n q =>
        ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T n q‖;
      ∀ (z : Model 4), z ∈ Q → ∀ j : Fin (k+1),
        JetNorm Tφ j.val (c.symm z) ≤ B * ∑ l : Fin (k+1), JetNorm T l.val (c.symm z) := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift a U c Q hQ hQU k
  classical
  let φ := fun q : P => w q.val
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ :=
    hw.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  let ψ := φ ∘ c.symm
  have hψ : ContDiffOn ℝ ∞ ψ U :=
    ((hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn).mono (fun _ hz => hz.1)
  have hOpen := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  let d := EuclideanSpace.basisFun (Fin 4) ℝ
  let word (n : ℕ) (i : Fin n → Fin 4) := (List.ofFn i).map d
  let bF := stdOrthonormalBasis ℝ ad
  let W := OriginalTensorJetReadoutSpace ASDDomains.coefficientDimension 1
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 1) g a bF
  have hWord (j : Fin (k+1)) (i : Fin j.val → Fin 4) :
      ∃ dirs : ℕ → Model 4, ∀ f : Model 4 → W 0,
        originalFixedDirectionalIterate W (Model 4) dirs f j.val =
          wordDerivative f (word j.val i) := by
    simpa only [word, List.length_map, List.length_ofFn] using exists_fixedDirections W (word j.val i)
  choose dirs hDirs using hWord
  have hLower (j : Fin (k+1)) (i : Fin j.val → Fin 4) :=
    original_actual_compact_chart_uniform_mixed_derivative_estimate E J g Aref Dref a bF
      1 (dirs j i) ψ hψ j.val Q hQ hQU
  choose B hB hLowerValue using hLower
  have hUpper (j : Fin (k+1)) :=
    regular_one_form_coordinate_expansion
      S hGeom S.reference Dref a j.val
  choose coeff hCoeffSmooth hCoeffValue hNative hCoeffBound using hUpper
  have hCompact (j : Fin (k+1)) := hCoeffBound j Q hQ hQU
  choose D hD hUpperValue using hCompact
  let A : ℝ := ∑ j : Fin (k+1), ∑ i : Fin j.val → Fin 4, B j i
  have hA : 0 ≤ A :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg fun i _ => (hB j i).le)
  have hBA (j : Fin (k+1)) (i : Fin j.val → Fin 4) : B j i ≤ A :=
    (Finset.single_le_sum (fun i _ => (hB j i).le) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun l : Fin (k+1) => ∑ i : Fin l.val → Fin 4, B l i)
        (fun l _ => Finset.sum_nonneg fun i _ => (hB l i).le) (Finset.mem_univ j))
  let count (m : ℕ) : ℝ := ∑ l : Fin (m+1), (Fintype.card (Fin l.val → Fin 4) : ℝ)
  have hCount (m : ℕ) : 0 ≤ count m :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  let E₀ : ℝ := ∑ j : Fin (k+1), D j * count j.val
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg (fun j _ => mul_nonneg (hD j).le (hCount j.val))
  let C₀ : ℝ := A * (k+1)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hA (by positivity)
  refine ⟨E₀ * C₀, mul_nonneg hE₀ hC₀, ?_⟩
  intro T hT hOrb Tφ JetNorm z hz j
  obtain ⟨hSmooth,_,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 1 T hT hOrb
  let q := c.symm z

  let R : ℝ := ∑ l : Fin (k+1), JetNorm T l.val q
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hzU := hQU hz
  have hPhysical (T' : ASDAdjoint.CovariantTensor E 1) (hT' : CovariantSobolev.SmoothTensor ad T') (n : ℕ) :
      ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 1 T' hT' n z‖ = JetNorm T' n q := by
    let Tj := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T' hT' n
    have hNorm := AdjointTensorChartReadout.localReadout_norm_oldCFC
      E J g a bF ASDDomains.coefficientBasis Tj z hzU
    have hid := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
      ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T' n q (Tj q)
      (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T' hT' n q).symm
    simp only [one_smul] at hid
    rw [← hid] at hNorm
    exact hNorm
  have hOrdinary :
      EqOn (read0 Tφ) (fun y => ψ y • read0 T y) U := by
    intro y hy
    apply WithLp.ofLp_injective 2
    funext i
    simp only [read0, AdjointTensorChartReadout.localReadout, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, ψ, φ, c, Function.comp_apply, Tφ,
      smul_apply, map_smul, real_inner_smul_left, smul_eq_mul]
  have hOrd (l : Fin (k+1)) (i : Fin l.val → Fin 4) :
      ‖wordDerivative (read0 Tφ) (word l.val i) z‖ ≤ C₀ * R := by
    have hReadBound := hLowerValue l i T hT z hz
    rw [wordDerivative_congr_on hOpen hOrdinary (word l.val i) hzU]
    have hFixed :
        originalFixedDirectionalIterate W (Model 4) (dirs l i) (fun y => ψ y • read0 T y) l.val z =
          wordDerivative (fun y => ψ y • read0 T y) (word l.val i) z :=
      congrFun (hDirs l i (fun y => ψ y • read0 T y)) z
    have hPhysicalBound :
        ‖originalFixedDirectionalIterate W (Model 4) (dirs l i)
            (fun y => ψ y • read0 T y) l.val z‖ ≤
          B l i * ∑ n : Fin (l.val+1), JetNorm T n.val q := by
      refine hReadBound.trans_eq (congrArg (fun x : ℝ => B l i * x) ?_)
      exact Finset.sum_congr rfl (fun n _ => hPhysical T hT n.val)
    have hpref := nonnegPrefixSum_le (Nat.le_of_lt_succ l.isLt)
      (fun n => JetNorm T n q) (fun _ => norm_nonneg _)
    have hm : (l.val+1 : ℝ) ≤ (k+1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ l.isLt)
    calc
      _ = _ := congrArg norm hFixed.symm
      _ ≤ B l i * ∑ a : Fin (l.val+1), JetNorm T a.val q := hPhysicalBound
      _ ≤ A * ((k+1) * R) := mul_le_mul (hBA l i)
        (hpref.trans (mul_le_mul_of_nonneg_right hm hR)) (Finset.sum_nonneg fun _ _ => norm_nonneg _) hA
      _ = _ := by dsimp [C₀]; ring
  let cap (l : Fin (j.val+1)) : Fin (k+1) :=
    ⟨l.val,l.isLt.trans_le (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))⟩
  have hSum :
      (∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4,
        ‖wordDerivative (read0 Tφ) (word l.val i) z‖) ≤ count j.val * (C₀ * R) := by
    dsimp only [count]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    calc
      _ ≤ ∑ _i : Fin l.val → Fin 4, C₀ * R := Finset.sum_le_sum fun i _ => hOrd (cap l) i
      _ = _ := by simp
  let J₀ (l : Fin (j.val+1)) (i : Fin l.val → Fin 4) :=
    wordDerivative (read0 Tφ) (word l.val i) z
  have hsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF Tφ hSmooth
  have hEval := hCoeffValue j (read0 Tφ) hsmooth z hzU
  have hNat := hNative j Tφ hSmooth z hzU
  have hRead :
      originalActualTensorJetChartFamily E J g Aref Dref a bF 1 Tφ hSmooth j.val z =
        ∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4, coeff j l i z (J₀ l i) := by
    exact hNat.symm.trans (by simpa only [J₀, word, wordDerivative_foldr] using hEval)
  have hTotal : D j * count j.val ≤ E₀ :=
    Finset.single_le_sum (fun l _ => mul_nonneg (hD l).le (hCount l.val)) (Finset.mem_univ j)
  calc
    _ = ‖originalActualTensorJetChartFamily E J g Aref Dref a bF 1 Tφ hSmooth j.val z‖ :=
      (hPhysical Tφ hSmooth j.val).symm
    _ = _ := congrArg norm hRead
    _ ≤ D j * ∑ l : Fin (j.val+1), ∑ i : Fin l.val → Fin 4, ‖J₀ l i‖ :=
      hUpperValue j J₀ z hz
    _ ≤ D j * (count j.val * (C₀ * R)) := mul_le_mul_of_nonneg_left hSum (hD j).le
    _ = (D j * count j.val) * C₀ * R := by ring
    _ ≤ E₀ * C₀ * R := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTotal hC₀) hR

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem regular_one_form_cutoff_constant :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (a : P) (z : Model 4), z ∈ AdjointTensorChartReadout.chartDomain E J a →
    let q := (extChartAt (𝓡 4) a).symm z;
    ∀ (O : Set P) (c₀ : ℝ), IsOpen O → q ∈ O →
      EqOn (fun p : P => w p.val) (fun _ => c₀) O →
    ∀ (T : ASDAdjoint.CovariantTensor E 1),
      CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
      let Tφ : ASDAdjoint.CovariantTensor E 1 := fun p => w p.val • T p;
      let _JetNorm := fun (T : ASDAdjoint.CovariantTensor E 1) k p =>
        ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
          (fun _ => 1) T k p‖;
      ∀ k, CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) Tφ k q = c₀ • CovariantSobolev.weightedJet ad g Dref.val
          ASDDomains.coefficientBasis (fun _ => 1) T k q := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift a z hz q O c₀ hO hq hc T hT hOrb Tφ _JetNorm k
  classical
  let bF := stdOrthonormalBasis ℝ ad
  let read0 := AdjointTensorChartReadout.localReadout E J (p := 1) g a bF
  let U := AdjointTensorChartReadout.chartDomain E J a
  let c := extChartAt (𝓡 4) a
  let U₀ := U ∩ c.symm ⁻¹' O
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hcContinuous : ContinuousOn c.symm U :=
    (continuousOn_extChartAt_symm a).mono (fun _ h => h.1)
  have hU₀ : IsOpen U₀ := hcContinuous.isOpen_inter_preimage hU hO
  have hz₀ : z ∈ U₀ := ⟨hz,hq⟩
  obtain ⟨hSmooth,_,_⟩ := ambient_cutoff_tensor_smooth S w hw hLift 1 T hT hOrb
  obtain ⟨coeff,_,hEval,hNative,_⟩ :=
    regular_one_form_coordinate_expansion
      S hGeom S.reference Dref a k
  let d := EuclideanSpace.basisFun (Fin 4) ℝ
  let W := OriginalTensorJetReadoutSpace ASDDomains.coefficientDimension 1
  let L : W 0 →L[ℝ] W 0 := c₀ • ContinuousLinearMap.id ℝ (W 0)
  have hOrdinary : EqOn (read0 Tφ) (L ∘ read0 T) U₀ := by
    intro y hy
    have hs : w (c.symm y).val = c₀ := hc hy.2
    change read0 Tφ y = c₀ • read0 T y
    apply WithLp.ofLp_injective 2
    funext i
    simp only [read0, AdjointTensorChartReadout.localReadout, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, Tφ,
      smul_apply, map_smul, real_inner_smul_left, smul_eq_mul]
    rw [show w ((extChartAt (𝓡 4) a).symm y).val = c₀ from hs]
  have hTsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT
  have hTφsmooth := AdjointTensorChartReadout.localReadout_smooth E J g a bF Tφ hSmooth
  have hWord (word : List (Fin 4)) :
      word.foldr (fun i g y => fderiv ℝ g y (d i)) (read0 Tφ) z =
        c₀ • word.foldr (fun i g y => fderiv ℝ g y (d i)) (read0 T) z := by
    simp only [← wordDerivative_foldr]
    have hEq := wordDerivative_congr_on hU₀ hOrdinary (word.map d) hz₀
    have hLinear := wordDerivative_clm hU₀ L (read0 T) (hTsmooth.mono inter_subset_left)
      (word.map d) z hz₀
    exact hEq.trans (hLinear.trans (by rfl))
  have hRead :
      originalActualTensorJetChartFamily E J g Aref Dref a bF 1 Tφ hSmooth k z =
        c₀ • originalActualTensorJetChartFamily E J g Aref Dref a bF 1 T hT k z := by
    have hp := (hNative Tφ hSmooth z hz).symm.trans (hEval (read0 Tφ) hTφsmooth z hz)
    have ht := (hNative T hT z hz).symm.trans (hEval (read0 T) hTsmooth z hz)
    refine hp.trans (Eq.trans ?_ (congrArg (fun v => c₀ • v) ht.symm))
    simp only [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg (coeff j i z) (hWord (List.ofFn i))).trans (map_smul (coeff j i z) c₀ _)

  let F := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref Tφ hSmooth k
  let G₁ := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT k
  let read := AdjointTensorChartReadout.localReadout E J g a bF
    (p := CovariantSobolev.tensorRank 1 k)
  have hRead' : read F z = c₀ • read G₁ z := hRead
  have hZero : read (F - c₀ • G₁) z = 0 := by
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hRead', sub_self]
  have hn := AdjointTensorChartReadout.localReadout_norm_oldCFC
    E J g a bF ASDDomains.coefficientBasis (F - c₀ • G₁) z hz
  rw [show AdjointTensorChartReadout.localReadout E J g a bF (F - c₀ • G₁) z = 0 from hZero,
    norm_zero] at hn
  have hp := norm_eq_zero.mp hn.symm
  have hF := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) Tφ k q (F q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref Tφ hSmooth k q).symm
  have hG := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T k q (G₁ q)
    (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT k q).symm
  simp only [one_smul] at hF hG
  rw [hF, hG]
  apply sub_eq_zero.mp
  simpa only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul] using hp

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem compact_one_form_cutoff_bound :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
    (∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart;
      let U := ASDGeometry.uniformizingSource G ν C;
      let lift := w ∘ ASDGeometry.uniformizingMap G ν C;
      ContDiffOn ℝ ∞ lift U ∧
        ∀ m : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift U) →
  ∀ (Q : Set M), IsCompact Q →
  ∀ k : ℕ, ∃ B ≥ (0 : ℝ), ∀ (T : ASDAdjoint.CovariantTensor E 1),
    CovariantSobolev.SmoothTensor ad T → ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
    let Tφ : ASDAdjoint.CovariantTensor E 1 := fun p => w p.val • T p;
    let JetNorm := fun (T : ASDAdjoint.CovariantTensor E 1) n p =>
      ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis
        (fun _ => 1) T n p‖;
    ∀ (j : Fin (k+1)) (p : P), p.val ∈ Q → JetNorm Tφ j.val p ≤ B * ∑ l : Fin (k+1), JetNorm T l.val p := by
  intro K disk ν omega S G P M
  let _ := G.ambientT2
  let _ := G.ambientSecondCountable
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom w hw hLift Q hQ k
  classical
  let JetNorm (T : ASDAdjoint.CovariantTensor E 1) (n : ℕ) (p : P) :=
    ‖CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T n p‖
  let Tφ (T : ASDAdjoint.CovariantTensor E 1) : ASDAdjoint.CovariantTensor E 1 := fun p => w p.val • T p
  let Good (O : Set M) (B : ℝ) :=
    ∀ (T : ASDAdjoint.CovariantTensor E 1), CovariantSobolev.SmoothTensor ad T →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 T →
      ∀ (p : P), p.val ∈ O → ∀ j : Fin (k+1),
        JetNorm (Tφ T) j.val p ≤ B * ∑ l : Fin (k+1), JetNorm T l.val p
  have hCenter (a : P) :
      (extChartAt (𝓡 4) a) a ∈ AdjointTensorChartReadout.chartDomain E J a := by
    let c := extChartAt (𝓡 4) a
    have hSrc : a ∈ c.source := mem_extChartAt_source a
    change c a ∈ c.target ∧ c.symm (c a) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
    refine ⟨c.map_source hSrc, ?_⟩
    rw [c.left_inv hSrc]
    exact FiberBundle.mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber E) a
  have hAxis (s : Completion.Surface disk) :
      ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
        ∃ B ≥ (0 : ℝ), Good O B := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let cover := ASDGeometry.uniformizingMap G ν C.chart
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
    have hAxisData :=
      @OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck.{u}
        K disk ν omega S s
    have hx₀ : x₀ ∈ U := hAxisData.1
    have hx₀read : cover x₀ = Completion.surfaceMap disk s := hAxisData.2.2.1
    have hU : IsOpen U := C.uniformizing_open
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
    let ball := Metric.ball x₀ (r/2)
    let compact := Metric.closedBall x₀ (r/2)
    have hQU : compact ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hsub : ball ⊆ compact := Metric.ball_subset_closedBall
    have hO : IsOpen (cover '' ball) :=
      actual_uniformizing_open_image G ν hGeom.metric.1 C.chart ball Metric.isOpen_ball (hsub.trans hQU)
    obtain ⟨B,hB,hBound⟩ := full_cover_one_form_cutoff_bound S hGeom w hw hLift
      s compact (isCompact_closedBall _ _) hQU k
    refine ⟨cover '' ball,hO,⟨x₀,Metric.mem_ball_self (half_pos hr),hx₀read⟩,B,hB,?_⟩
    intro T hT hOrb p hp j
    obtain ⟨z,hz,hzp⟩ := hp
    have hzOff : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart := by
      refine ⟨hQU (hsub hz),?_⟩
      change cover z ∉ Set.range (Completion.surfaceMap disk)

      rw [hzp]
      exact p.property
    let liftPoint : ASDAdjoint.OffAxisSource (G := G) ν C.chart := ⟨z,hzOff⟩
    have hpLift : ASDAdjoint.coverPoint ν C.chart liftPoint = p := Subtype.ext hzp
    have h := hBound T hT hOrb liftPoint (hsub hz) j
    change JetNorm (Tφ T) j.val (ASDAdjoint.coverPoint ν C.chart liftPoint) ≤
      B * ∑ l : Fin (k+1), JetNorm T l.val (ASDAdjoint.coverPoint ν C.chart liftPoint) at h
    rwa [hpLift] at h
  have hRegular (a : P) :
      ∃ O : Set M, IsOpen O ∧ a.val ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
    let c := extChartAt (𝓡 4) a
    let U := AdjointTensorChartReadout.chartDomain E J a
    have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hCenter a))
    let ball := Metric.ball (c a) (r/2)
    let compact := Metric.closedBall (c a) (r/2)
    have hQU : compact ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hBall
    have hsub : ball ⊆ compact := Metric.ball_subset_closedBall
    let W := c.source ∩ c ⁻¹' ball
    have hW : IsOpen W :=
      (continuousOn_extChartAt (I := 𝓡 4) a).isOpen_inter_preimage
        (isOpen_extChartAt_source a) Metric.isOpen_ball
    have hWa : a ∈ W := ⟨mem_extChartAt_source a,Metric.mem_ball_self (half_pos hr)⟩
    have hO : IsOpen ((Subtype.val : P → M) '' W) :=
      G.complementOpen.isOpen.isOpenMap_subtype_val W hW
    obtain ⟨B,hB,hBound⟩ := regular_one_form_cutoff_bound S hGeom w hw hLift
      a compact (isCompact_closedBall _ _) hQU k
    refine ⟨(Subtype.val : P → M) '' W,hO,⟨a,hWa,rfl⟩,B,hB,?_⟩
    intro T hT hOrb p hp j
    obtain ⟨q,hq,hqp⟩ := hp
    have hpW : p ∈ W := (Subtype.ext hqp : q = p) ▸ hq
    have h := hBound T hT hOrb (c p) (hsub hpW.2) j
    change JetNorm (Tφ T) j.val (c.symm (c p)) ≤
      B * ∑ l : Fin (k+1), JetNorm T l.val (c.symm (c p)) at h
    rwa [c.left_inv hpW.1] at h
  have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ B ≥ (0 : ℝ), Good O B := by
    by_cases hx : x ∈ Set.range (Completion.surfaceMap disk)
    · obtain ⟨s,rfl⟩ := hx
      exact hAxis s
    · exact hRegular ⟨x,hx⟩
  let O (x : M) : Set M := Classical.choose (hLocal x)
  have hOspec (x : M) := Classical.choose_spec (hLocal x)
  have hO (x : M) : IsOpen (O x) := (hOspec x).1
  have hIn (x : M) : x ∈ O x := (hOspec x).2.1
  let B (x : M) : ℝ := Classical.choose (hOspec x).2.2
  have hBspec (x : M) := Classical.choose_spec (hOspec x).2.2
  have hB (x : M) : 0 ≤ B x := (hBspec x).1
  have hBound (x : M) : Good (O x) (B x) := (hBspec x).2
  have hCover : Q ⊆ ⋃ x : M, O x := fun x _ => mem_iUnion.mpr ⟨x,hIn x⟩
  obtain ⟨t,ht⟩ := hQ.elim_finite_subcover O hO hCover
  let C : ℝ := 1 + ∑ x ∈ t, B x
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hB x)
  refine ⟨C,zero_le_one.trans hC,?_⟩
  intro T hT hOrb _Tcut _JN j p hp
  let R : ℝ := ∑ l : Fin (k+1), JetNorm T l.val p
  have hR : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  change JetNorm (Tφ T) j.val p ≤ C * R
  obtain ⟨x, hx⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨hxt, hxp⟩ := mem_iUnion.mp hx
  have hBC : B x ≤ C := (Finset.single_le_sum (f := B) (fun y _ => hB y) hxt).trans
    (le_add_of_nonneg_left zero_le_one)
  exact (hBound x T hT hOrb p hxp j).trans (mul_le_mul_of_nonneg_right hBC hR)

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem one_form_cutoff_jet_of_open_constant
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let W (U : ASDAdjoint.CovariantTensor S.bundle 1) (i : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U i
    ∀ O : Set P, IsOpen O →
      ∀ w : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
      (∀ a : Completion.Surface disk,
        let C := (S.atlas.charts a).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
      ∀ c₀ : ℝ, EqOn (fun x : P => w x.val) (fun _ => c₀) O →
      ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
        ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
        ∀ (q : P), q ∈ O → ∀ k,
          W (fun x => w x.val • T x) k q = c₀ • W T k q := by
  dsimp only
  intro O hO w hw hCover c₀ hConst T hT hOrb q hq k
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let c := extChartAt (𝓡 4) q
  have hSrc : q ∈ c.source := mem_extChartAt_source q
  have hBack : c.symm (c q) = q := c.left_inv hSrc
  have hDom : c q ∈ AdjointTensorChartReadout.chartDomain S.bundle S.adjoint q := by
    change c q ∈ c.target ∧ c.symm (c q) ∈
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q).baseSet
    refine ⟨c.map_source hSrc, ?_⟩
    rw [hBack]
    exact FiberBundle.mem_baseSet_trivializationAt ASDAdjoint.AdjointModel
      (ASDAdjoint.Fiber S.bundle) q
  have hh := regular_one_form_cutoff_constant S hS w hw hCover q (c q) hDom O c₀ hO
    (show c.symm (c q) ∈ O from hBack.symm ▸ hq) hConst T hT hOrb k
  simpa only [show (extChartAt (𝓡 4) q).symm (c q) = q from hBack] using hh

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.physical_tensor_readout_norm_eq_of_isometry
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.regular_end_bump
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.actual_end_point_off_surface_iff
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

local notation "physical_tensor_readout_norm_eq_of_isometry" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.physical_tensor_readout_norm_eq_of_isometry
local notation "regular_end_bump" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.regular_end_bump
local notation "actual_end_point_off_surface_iff" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.actual_end_point_off_surface_iff

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem native_end_weighted_jet_norm_eq_of_isometric_tests
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (k : ℕ) :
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let D := S.nativeAdjoint
    let C := fun (q : P) => originalActualAdjointEndCoefficient S.bundle e q
    let W (T : ASDAdjoint.CovariantTensor S.bundle 1) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T k
    ∀ (z₀ z₁ : UnitS3 × Completion.PositiveTime)
      (h₀ : ASDGeometry.openEndMap e z₀ ∉ Set.range (Completion.surfaceMap disk))
      (h₁ : ASDGeometry.openEndMap e z₁ ∉ Set.range (Completion.surfaceMap disk)),
      let q₀ := ASDGeometry.endPoint G e z₀ h₀
      let q₁ := ASDGeometry.endPoint G e z₁ h₁
      ∀ (L : TangentSpace (𝓡 4) q₀ →L[ℝ] TangentSpace (𝓡 4) q₁),
        (∀ u v, g.tensor q₀ u v = g.tensor q₁ (L u) (L v)) →
        ∀ (T₀ T₁ : ASDAdjoint.CovariantTensor S.bundle 1),
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T₀ →
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T₁ →
          (∀ v : Fin (CovariantSobolev.tensorRank 1 k) → TangentSpace (𝓡 4) q₀,
            C q₀ (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₀ k q₀ v) =
            C q₁ (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₁ k q₁
              (fun i => L (v i)))) →
          ‖W T₀ q₀‖ = ‖W T₁ q₁‖ := by
  dsimp only
  intro z₀ z₁ h₀ h₁ L hMetric T₀ T₁ hT₀ hT₁ hTest
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q₀ := ASDGeometry.endPoint G e z₀ h₀
  let q₁ := ASDGeometry.endPoint G e z₁ h₁
  let g := S.metricData.metric
  let D := S.nativeAdjoint
  let J₀ := AdjointHigherCovariantJets.smoothJetTensor
    S.bundle S.adjoint g S.reference.val.val D T₀ hT₀ k q₀
  let J₁ := AdjointHigherCovariantJets.smoothJetTensor
    S.bundle S.adjoint g S.reference.val.val D T₁ hT₁ k q₁
  have hJ₀ := AdjointHigherCovariantJets.smoothJetTensor_full_value
    S.bundle S.adjoint g S.reference.val.val D T₀ hT₀ k q₀
  have hJ₁ := AdjointHigherCovariantJets.smoothJetTensor_full_value
    S.bundle S.adjoint g S.reference.val.val D T₁ hT₁ k q₁
  have hEval (v : Fin (CovariantSobolev.tensorRank 1 k) → TangentSpace (𝓡 4) q₀) :
      ‖J₀ v‖ = ‖J₁ (fun i => L (v i))‖ := by
    have h₀v : J₀ v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₀ k q₀ v :=
      congrFun hJ₀ v
    have h₁v : J₁ (fun i => L (v i)) =
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T₁ k q₁ (fun i => L (v i)) :=
      congrFun hJ₁ _
    calc
      ‖J₀ v‖ = ‖originalActualAdjointEndCoefficient S.bundle e q₀ (J₀ v)‖ :=
        (original_actual_adjoint_end_coefficient_norm S.bundle e z₀ h₀ (J₀ v)).symm
      _ = ‖originalActualAdjointEndCoefficient S.bundle e q₁ (J₁ (fun i => L (v i)))‖ := by
        rw [h₀v, h₁v]
        exact congrArg norm (hTest v)
      _ = ‖J₁ (fun i => L (v i))‖ :=
        original_actual_adjoint_end_coefficient_norm S.bundle e z₁ h₁ _
  have hRead₀ := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T₀ k q₀ J₀ hJ₀.symm
  have hRead₁ := LiteralJetReadout.weightedJet_eq_smul_originalTensorReadout
    ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T₁ k q₁ J₁ hJ₁.symm
  exact (congrArg norm hRead₀).trans (by
    simpa only [one_smul] using
      (physical_tensor_readout_norm_eq_of_isometry S (CovariantSobolev.tensorRank 1 k)
        q₀ q₁ L hMetric J₀ J₁ hEval).trans (by simpa only [one_smul] using (congrArg norm hRead₁).symm))

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem translated_cutoff_and_input_have_same_native_jet_norms
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))

    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let W (T : ASDAdjoint.CovariantTensor S.bundle 1) (j : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
    ∀ (e : Bool) (U : Set P), IsOpen U →
      (∀ q, q ∈ U ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : E e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P), f.source = U →
        MapsTo f U U →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
        (∀ q ∈ U, ∀ (u v : TangentSpace (𝓡 4) q),
          g.tensor q u v =
            g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q u)
              (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q v)) →
        (∀ (z : UnitS3 × Completion.PositiveTime), 1 < z.2.val →
          ∀ hz : E e z ∉ Set.range (Completion.surfaceMap disk),
            (f (ASDGeometry.endPoint G e z hz)).val = E e (originalCylinderTimeShift a ha z)) →
        ∀ (z₀ z₁ : UnitS3 × Completion.PositiveTime)
          (hz₀ : E e z₀ ∉ Set.range (Completion.surfaceMap disk))
          (hz₁ : E e z₁ ∉ Set.range (Completion.surfaceMap disk)),
          let q₀ := ASDGeometry.endPoint G e z₀ hz₀
          let q₁ := ASDGeometry.endPoint G e z₁ hz₁
          q₀ ∈ U → f q₀ = q₁ →
          ∀ w : Bool → M → ℝ,
            (∀ b, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w b)) →
            (∀ b (s : Completion.Surface disk),
              let C := (S.atlas.charts s).chart
              let O := ASDGeometry.uniformizingSource G ν C
              let lift := w b ∘ ASDGeometry.uniformizingMap G ν C
              ContDiffOn ℝ ∞ lift O ∧ ∀ m : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν m) lift O) →
            (∀ y ∈ U, w false y.val = w true (f y).val) →
            ∀ T : ASDAdjoint.CovariantTensor S.bundle 1,
              CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
              ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
              ∃ R : ASDAdjoint.CovariantTensor S.bundle 1,
                CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R ∧
                ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 R ∧
                ∀ j, ‖W R j q₀‖ = ‖W T j q₁‖ ∧
                  ‖W (fun x => w false x.val • R x) j q₀‖ =
                    ‖W (fun x => w true x.val • T x) j q₁‖ := by
  dsimp only
  intro e U hU hRegion a ha f hSource hMap hf hInv hMetric hLaw z₀ z₁ hz₀ hz₁ hq₀ hImage
    w hw hCover hValue T hT hOrb
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let q₀ := ASDGeometry.endPoint G e z₀ hz₀
  let q₁ := ASDGeometry.endPoint G e z₁ hz₁
  obtain ⟨χ, L, hχ, hL, hχL, hLU, hχOne⟩ := regular_end_bump G q₀ U hU hq₀
  let R : ASDAdjoint.CovariantTensor S.bundle 1 :=
    fun y => χ y • originalActualAdjointTensorPullback S.bundle S.adjoint e f T y
  have hR : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel R :=
    original_actual_cutoff_tensor_pullback_is_globally_smooth S.bundle S.adjoint
      e U hU hRegion f hSource hMap hf hInv χ hχ (hχL.trans hLU) T hT
  have hRzero (y : P) (hy : y ∉ L) : R y = 0 := by
    have he : χ y = 0 := by
      by_contra hn
      exact hy (hχL (subset_closure hn))
    let Z : TangentSpace (𝓡 4) y [×1]→L[ℝ] ASDAdjoint.Fiber S.bundle y :=
      originalActualAdjointTensorPullback S.bundle S.adjoint e f T y
    change χ y • Z = 0
    exact (congrArg (fun c : ℝ => c • Z) he).trans (zero_smul ℝ Z)
  have hROrb : ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 R := by
    intro s
    apply actual_original_native_tensor_orbifold_smooth_from_compact_raw_read
      S.bundle (S.atlas.charts s) 1 R L hL hRzero
    let C := S.atlas.charts s
    have hOff := original_actual_off_axis_cover_tensor_is_smooth S.bundle S.adjoint
      (Nat.ne_of_gt C.positive_order) C 1 R hR
    change ContDiffOn ℝ ∞ (originalActualOffAxisCoverTensor S.bundle S.adjoint C 1 R) _
    exact hOff
  have hRNear : ∀ᶠ y in 𝓝 q₀, R y = originalActualAdjointTensorPullback S.bundle S.adjoint e f T y :=
    hχOne.mono (fun y hy => by
      let Z : TangentSpace (𝓡 4) y [×1]→L[ℝ] ASDAdjoint.Fiber S.bundle y :=
        originalActualAdjointTensorPullback S.bundle S.adjoint e f T y
      change χ y • Z = Z
      exact (congrArg (fun c : ℝ => c • Z) hy).trans (one_smul ℝ Z))
  let RT : ASDAdjoint.CovariantTensor S.bundle 1 := fun y => w false y.val • R y
  let TT : ASDAdjoint.CovariantTensor S.bundle 1 := fun y => w true y.val • T y
  have hRT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel RT :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth
      S (w false) (hw false) (hCover false) 1 R hR hROrb).1
  have hTT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel TT :=
    (KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndAndBodyCutoffsPreserveEveryNativeScalarDomain.ambient_cutoff_tensor_smooth
      S (w true) (hw true) (hCover true) 1 T hT hOrb).1
  have hRTNear : ∀ᶠ y in 𝓝 q₀, RT y = originalActualAdjointTensorPullback S.bundle S.adjoint e f TT y := by
    filter_upwards [hRNear, hU.mem_nhds hq₀] with y hy hyU
    change w false y.val • R y = originalActualAdjointTensorPullback S.bundle S.adjoint e f TT y
    rw [hy, hValue y hyU]
    ext v
    simp [TT, originalActualAdjointTensorPullback, map_smul]
  have hNorm (L₀ L₁ : ASDAdjoint.CovariantTensor S.bundle 1)
      (hL₀ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel L₀)
      (hL₁ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel L₁)
      (hNear : ∀ᶠ y in 𝓝 q₀, L₀ y = originalActualAdjointTensorPullback S.bundle S.adjoint e f L₁ y) (j : ℕ) :=
    fun (h : f q₀ = q₁) =>
      native_end_weighted_jet_norm_eq_of_isometric_tests S e j z₀ z₁ hz₀ hz₁
        (mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀)
        (by
          intro v u
          let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀
          exact (hMetric q₀ hq₀ v u).trans
            (congrArg (fun y : P => S.metricData.metric.tensor y (L v) (L u)) h))
        L₀ L₁ hL₀ hL₁ (by
          have hMetric' : ∀ q ∈ f.source, ∀ v u : TangentSpace (𝓡 4) q, _ :=
            fun q hq v u => hMetric q (hSource ▸ hq) v u
          have hGerm := original_actual_end_time_map_preserves_all_native_tensor_jet_germs
            S.bundle S.adjoint S.boundary S.reference hS.ends S.nativeAdjoint S.metricData.metric
            e U hU hRegion a ha f hSource hf hInv hMetric'
            (fun z ht hz => Subtype.ext (hLaw z ht hz))
            L₀ L₁ hL₀ hL₁ q₀ hq₀ hNear j
          have hInvC := original_actual_adjoint_end_coefficient_linear_isInvertible S.bundle e z₀ hz₀
          intro v
          let L := mfderiv (𝓡 4) (𝓡 4) (f : P → P) q₀
          have hAt := congrArg (fun y : P => originalActualAdjointEndCoefficient S.bundle e y
            (CovariantSobolev.jetAt ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val

              L₁ j y (fun i => L (v i)))) h
          have hGermAt : AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint L₀ hL₀ j q₀ =
            originalActualAdjointTensorPullback S.bundle S.adjoint e f
              (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint L₁ hL₁ j) q₀ :=
            Filter.Eventually.self_of_nhds (p := fun y =>
              AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                S.reference.val.val S.nativeAdjoint L₀ hL₀ j y =
              originalActualAdjointTensorPullback S.bundle S.adjoint e f
                (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
                  S.reference.val.val S.nativeAdjoint L₁ hL₁ j) y) hGerm
          have hTransport := (original_actual_tensor_pullback_coefficient_at_vectors
            S.bundle S.adjoint e f
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint L₀ hL₀ j)
            (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
              S.reference.val.val S.nativeAdjoint L₁ hL₁ j)
            q₀ hInvC hGermAt v (fun i => L (v i)) (fun _ => rfl)).symm
          simp only [AdjointHigherCovariantJets.smoothJetTensor_full_value] at hTransport
          exact hTransport.trans hAt)
  exact ⟨R, hR, hROrb, fun j =>
    ⟨hNorm R T hR hT hRNear j hImage, hNorm RT TT hRT hTT hRTNear j hImage⟩⟩

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem uniform_one_form_plateau_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    let g := S.metricData.metric
    let W (T : ASDAdjoint.CovariantTensor S.bundle 1) (j : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) T j
    let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
    let Kphys := fun e (m : ℕ) =>
      E e '' {z : UnitS3 × Completion.PositiveTime | z.2.val ∈
        Icc ((21 / 16 : ℝ) + m) (51 / 16 + m)}
    ∀ (region : Bool → Set P),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : E e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      ∀ w : Bool → ℕ → M → ℝ,
        (∀ e m, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (w e m)) →
        (∀ e m (s : Completion.Surface disk),
          let C := (S.atlas.charts s).chart
          let U := ASDGeometry.uniformizingSource G ν C
          let lift := w e m ∘ ASDGeometry.uniformizingMap G ν C
          ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
        (∀ e m, IsCompact (Kphys e m)) →
        (∀ e m x, x ∉ Kphys e m → w e m x = 0) →
        (∀ e m (z : UnitS3 × Completion.PositiveTime), w e m (E e z) = plateauProfile m z.2.val) →
        ∃ B > 0, ∀ e m (T : ASDAdjoint.CovariantTensor S.bundle 1),
          CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
          ASDAdjoint.OrbifoldSmoothTensor S.bundle S.atlas 1 T →
          ∀ (i : Fin (k + 1)) (q : P),
            ‖W (fun y => w e m y.val • T y) i.val q‖ ≤
              B * ∑ j : Fin (k + 1), ‖W T j.val q‖ := by
  classical
  dsimp only
  intro region hOpen hRegion w hw hCover hCompact hOutside hProfile
  let G := S.completion
  let P := ASDGeometry.Complement G
  let M := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : T2Space M := G.ambientT2
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  let Kphys (e : Bool) (m : ℕ) :=
    E e '' {z : UnitS3 × Completion.PositiveTime | z.2.val ∈
      Icc ((21 / 16 : ℝ) + m) (51 / 16 + m)}
  let W (T : ASDAdjoint.CovariantTensor S.bundle 1) (j : ℕ) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) T j
  have href (e : Bool) := compact_one_form_cutoff_bound S hS (w e 0) (hw e 0) (hCover e 0)
    (Kphys e 0) (hCompact e 0) k
  choose C hC hRef using href
  let B := 1 + C false + C true
  have hB : 0 < B := by dsimp [B]; linarith [hC false, hC true]
  have hCB (e : Bool) : C e ≤ B := by
    cases e <;> dsimp [B] <;> linarith [hC false, hC true]
  refine ⟨B, hB, ?_⟩
  intro e m T hT hOrb i q
  by_cases hq : q.val ∈ Kphys e m
  swap
  · let O : Set P := {y | y.val ∉ Kphys e m}
    have hO : IsOpen O := (hCompact e m).isClosed.isOpen_compl.preimage continuous_subtype_val
    have hZero := one_form_cutoff_jet_of_open_constant S hS O hO (w e m) (hw e m)
      (hCover e m) 0 (fun x hx => hOutside e m x.val hx) T hT hOrb q hq i.val
    rw [zero_smul] at hZero
    have hNormZero : ‖W (fun y => w e m y.val • T y) i.val q‖ = 0 :=
      (congrArg norm hZero).trans norm_zero
    exact hNormZero.trans_le (mul_nonneg hB.le (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  obtain ⟨z₁, hz₁t, hz₁q⟩ := hq
  have hz₁ : E e z₁ ∉ Set.range (Completion.surfaceMap disk) := hz₁q.symm ▸ q.property
  let a : ℝ := (m : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  let t := z₁.2.val - a
  have htb : t ∈ Icc (21 / 16 : ℝ) (51 / 16) := by
    have hl : (21 / 16 : ℝ) + m ≤ z₁.2.val := hz₁t.1
    have hr : z₁.2.val ≤ (51 / 16 : ℝ) + m := hz₁t.2
    change 21 / 16 ≤ t ∧ t ≤ 51 / 16
    dsimp [t, a]
    exact ⟨by linarith, by linarith⟩
  have ht : 1 < t := by linarith [htb.1]
  let z₀ : UnitS3 × Completion.PositiveTime := ⟨z₁.1, ⟨t, lt_trans zero_lt_one ht⟩⟩
  have hz₀ : E e z₀ ∉ Set.range (Completion.surfaceMap disk) :=
    (actual_end_point_off_surface_iff G e z₀).mpr ((actual_end_point_off_surface_iff G e z₁).mp hz₁)
  have hzshift : originalCylinderTimeShift a ha z₀ = z₁ := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change t + a = z₁.2.val
    dsimp [t]
    ring
  let q₀ := ASDGeometry.endPoint G e z₀ hz₀
  have hq₀ : q₀ ∈ region e := (hRegion e q₀).mpr ⟨z₀, hz₀, ht, rfl⟩
  have hq₀K : q₀.val ∈ Kphys e 0 := by
    refine ⟨z₀, ?_, rfl⟩
    simpa [z₀] using htb
  let hExists := same_original_raw_end_smooth_tensor_time_pullback_supplies_all_native_jets
    S hS e (region e) (hOpen e) (hRegion e) z₀ hz₀ a ha
  let f := Classical.choose hExists
  have hF := Classical.choose_spec hExists
  have hLaw (z : UnitS3 × Completion.PositiveTime) (htz : 1 < z.2.val)
      (hz : E e z ∉ Set.range (Completion.surfaceMap disk)) :
      (f (ASDGeometry.endPoint G e z hz)).val = E e (originalCylinderTimeShift a ha z) :=
    congrArg Subtype.val (hF.2.2.2.2.2.1 z htz hz)
  have hqF : f q₀ = ASDGeometry.endPoint G e z₁ hz₁ := by
    apply Subtype.ext
    change (f q₀).val = E e z₁
    rw [hLaw z₀ ht hz₀, hzshift]
  have hq₁ : ASDGeometry.endPoint G e z₁ hz₁ = q := Subtype.ext hz₁q
  let wpair (b : Bool) := if b then w e m else w e 0
  have hSame (y : P) (hy : y ∈ region e) : wpair false y.val = wpair true (f y).val := by
    obtain ⟨z, hz, hzTime, rfl⟩ := (hRegion e y).mp hy
    change w e 0 (E e z) = w e m (f (ASDGeometry.endPoint G e z hz)).val
    rw [hLaw z hzTime hz, hProfile, hProfile]
    unfold plateauProfile
    change _ = Real.smoothTransition (8 * (z.2.val + a - ((21 / 16 : ℝ) + m))) *
      Real.smoothTransition (8 * (((51 / 16 : ℝ) + m) - (z.2.val + a)))
    simp only [Nat.cast_zero, add_zero]
    dsimp [a]
    congr 2 <;> ring
  obtain ⟨R, hR, hROrb, hJets⟩ :=
    translated_cutoff_and_input_have_same_native_jet_norms S hS e (region e)
      (hOpen e) (hRegion e) a ha f hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.1 hF.2.2.2.2.1 hLaw

      z₀ z₁ hz₀ hz₁ hq₀ hqF wpair
      (fun b => by cases b <;> first | exact hw e 0 | exact hw e m)
      (fun b => by cases b <;> first | exact hCover e 0 | exact hCover e m)
      hSame T hT hOrb
  have hHere := hRef e R hR hROrb i q₀ hq₀K
  change ‖W (fun y => w e 0 y.val • R y) i.val q₀‖ ≤
    C e * ∑ j : Fin (k + 1), ‖W R j.val q₀‖ at hHere
  have hSum : (∑ j : Fin (k + 1), ‖W R j.val q₀‖) =
      ∑ j : Fin (k + 1), ‖W T j.val q‖ := by
    apply Finset.sum_congr rfl
    intro j _
    exact (hJets j.val).1.trans (congrArg (fun x : P => ‖W T j.val x‖) hq₁)
  have hp : ‖W (fun y => w e 0 y.val • R y) i.val q₀‖ =
      ‖W (fun y => w e m y.val • T y) i.val q‖ := by
    exact (hJets i.val).2.trans (congrArg (fun x : P => ‖W (fun y => w e m y.val • T y) i.val x‖) hq₁)
  rw [hp, hSum] at hHere
  exact hHere.trans (mul_le_mul_of_nonneg_right (hCB e)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

open private KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.extend_supported_strip_of_jet_range
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.sum_sq_le_of_leibniz_slot_bound
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.jet_local_energy_of_pointwise
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.lp_integrable_sq
  from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

local notation "extend_supported_strip_of_jet_range" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.extend_supported_strip_of_jet_range
local notation "sum_sq_le_of_leibniz_slot_bound" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.sum_sq_le_of_leibniz_slot_bound
local notation "jet_local_energy_of_pointwise" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.jet_local_energy_of_pointwise
local notation "lp_integrable_sq" => KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy.lp_integrable_sq
open private KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp
  KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp_read
  from KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm

local notation "restrictLp" => KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp
local notation "restrictLp_read" => KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm.restrictLp_read
section DenseExtension

variable {P : Type*} [MeasurableSpace P] {ι : Type*} [Fintype ι]
variable {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]

private theorem extend_plateau_from_core {μ : Measure P} {s t : Set P}
    (hs : MeasurableSet s) {Core : Type*} (j : Core → PiLp 2 (fun i => Lp (F i) 2 μ))
    (D₀ : Submodule ℝ (PiLp 2 (fun i => Lp (F i) 2 μ)))
    (hD₀ : (D₀ : Set _) = Set.range j)
    (X : Submodule ℝ (PiLp 2 (fun i => Lp (F i) 2 μ)))
    (hX : (X : Set _) = closure (Set.range j))
    (z : ι) (hInject : Injective (fun x : X => x.val.ofLp z))
    (φ : P → ℝ) (hφ : AEStronglyMeasurable φ μ) (hφBound : ∀ q, ‖φ q‖ ≤ 1)
    (D : ℝ) (hD : 0 ≤ D)
    (hLift : ∀ a : Core, ∃ b : Core,
      (fun q => (j b).ofLp z q) =ᵐ[μ] (fun q => φ q • (j a).ofLp z q) ∧
      (∀ i, ∀ᵐ q ∂μ, q ∉ s → (j b).ofLp i q = 0) ∧
      (∀ i, (fun q => (j b).ofLp i q) =ᵐ[μ.restrict t] fun q => (j a).ofLp i q) ∧
      ‖j b‖ ^ 2 ≤ D ^ 2 * ∑ i, ∫ q in s, ‖(j a).ofLp i q‖ ^ 2 ∂μ) :
    ∃ T : X →L[ℝ] X, ‖T‖ ≤ D ∧
      (∀ x : X,
        (fun q => (T x).val.ofLp z q) =ᵐ[μ] (fun q => φ q • x.val.ofLp z q) ∧
        (∀ i, ∀ᵐ q ∂μ, q ∉ s → (T x).val.ofLp i q = 0) ∧
        (∀ i, (fun q => (T x).val.ofLp i q) =ᵐ[μ.restrict t] fun q => x.val.ofLp i q) ∧
        ‖T x‖ ^ 2 ≤ D ^ 2 * ∑ i, ∫ q in s, ‖x.val.ofLp i q‖ ^ 2 ∂μ) ∧
      ∀ (a b : Core),
        ((fun q => (j b).ofLp z q) =ᵐ[μ] fun q => φ q • (j a).ofLp z q) →
        ∀ x : X, x.val = j a → (T x).val = j b := by
  classical
  have jIn (a : Core) : j a ∈ X := by
    change j a ∈ (X : Set _)
    rw [hX]
    exact subset_closure ⟨a, rfl⟩
  let ofCore (a : Core) : X := ⟨j a, jIn a⟩
  have hDense : DenseRange ofCore := by
    intro x
    apply closure_subtype.mpr
    have hImage : Subtype.val '' range ofCore = range j := by
      ext y
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨ofCore a, ⟨a, rfl⟩, rfl⟩
    rw [hImage, ← hX]
    exact x.property
  obtain ⟨T, hT, hAll⟩ := extend_supported_strip_of_jet_range hs j D₀ hD₀ X hX z hInject φ hφ hφBound
    D hD (fun a => by
      obtain ⟨b, hz, hsupp, _, hbound⟩ := hLift a
      exact ⟨b, hz, hsupp, hbound⟩)
  have hCore (a b : Core) (hz : (fun q => (j b).ofLp z q) =ᵐ[μ] fun q => φ q • (j a).ofLp z q)
      (x : X) (hx : x.val = j a) : (T x).val = j b := by
    have hEq : T x = ofCore b := by
      apply hInject
      apply Lp.ext
      have ha := (hAll x).1
      rw [hx] at ha
      exact ha.trans hz.symm
    exact congrArg Subtype.val hEq
  let proj (i : ι) : X →L[ℝ] Lp (F i) 2 μ :=
    (PiLp.proj 2 (𝕜 := ℝ) (fun i => Lp (F i) 2 μ) i).comp X.subtypeL
  let res (i : ι) := (restrictLp μ t).comp (proj i)
  have hPlateau (i : ι) (x : X) : res i (T x) = res i x := by
    refine isClosed_property (p := fun y : X => res i (T y) = res i y) hDense
      (isClosed_eq ((res i).comp T).continuous (res i).continuous) ?_ x
    intro a
    obtain ⟨b, hz, _, hgood, _⟩ := hLift a
    change restrictLp μ t ((T (ofCore a)).val.ofLp i) = restrictLp μ t ((j a).ofLp i)
    rw [hCore a b hz (ofCore a) rfl]
    apply Lp.ext
    exact (restrictLp_read t ((j b).ofLp i)).trans
      ((hgood i).trans (restrictLp_read t ((j a).ofLp i)).symm)
  refine ⟨T, hT, fun x => ⟨(hAll x).1, (hAll x).2.1, ?_, (hAll x).2.2⟩, ?_⟩
  · intro i
    have hr : restrictLp μ t ((T x).val.ofLp i) = restrictLp μ t (x.val.ofLp i) := hPlateau i x
    have hread := restrictLp_read t ((T x).val.ofLp i)
    rw [hr] at hread
    exact hread.symm.trans (restrictLp_read t (x.val.ofLp i))
  · exact hCore

end DenseExtension

open private KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.pack
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.pack_zero
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

local notation "pack" => KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.pack
local notation "pack_zero" => KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz.pack_zero

set_option linter.style.haveILetI false in
set_option maxHeartbeats 600000 in
private theorem one_form_core_plateau
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) (k : ℕ) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    let M := Completion.Ambient disk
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
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k
    let μ := S.measure
    let g := S.metricData.metric
    let W (U : ASDAdjoint.CovariantTensor S.bundle 1) (i : ℕ) :=
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
        ASDDomains.coefficientBasis (fun _ => 1) U i
    let Core := ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas g
      μ S.reference.val.val S.nativeAdjoint 1 k
    ∀ (s t : Set P), MeasurableSet s → MeasurableSet t →
    ∀ (w : M → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w →
      (∀ a : Completion.Surface disk,
        let C := (S.atlas.charts a).chart
        let U := ASDGeometry.uniformizingSource G ν C
        let lift := w ∘ ASDGeometry.uniformizingMap G ν C
        ContDiffOn ℝ ∞ lift U ∧ ∀ h : ℤ, EqOn (lift ∘ ASDAdjoint.deckCoordinates ν h) lift U) →
      (∀ a : P, Measurable fun q : P =>
        Trivialization.continuousLinearMapAt ℝ
            (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q) q ∘SL
          Trivialization.symmL ℝ
            (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a) q) →
      (∀ a : P, Measurable fun q : P =>
        Trivialization.continuousLinearMapAt ℝ
            (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
          Trivialization.symmL ℝ
            (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ (a : Core) (i : Fin (k + 1)) (q : P),
        ‖W (fun x => w x.val • a.val.val x) i.val q‖ ≤
          B * ∑ j : Fin (k + 1), ‖W a.val.val j.val q‖) →
      (∀ (a : Core) (i : Fin (k + 1)) (q : P), q ∉ s →
        W (fun x => w x.val • a.val.val x) i.val q = 0) →
      (∀ (a : Core) (i : Fin (k + 1)) (q : P), q ∈ t →
        W (fun x => w x.val • a.val.val x) i.val q = W a.val.val i.val q) →
      ∀ a : Core, ∃ b : Core,
        b.val.val = (fun q : P => w q.val • a.val.val q) ∧
        ((fun q => (j b).ofLp 0 q) =ᵐ[μ] (fun q => w q.val • (j a).ofLp 0 q)) ∧
        (∀ i, ∀ᵐ q ∂μ, q ∉ s → (j b).ofLp i q = 0) ∧
        (∀ i, (fun q => (j b).ofLp i q) =ᵐ[μ.restrict t] fun q => (j a).ofLp i q) ∧
        ‖j b‖ ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * B) ^ 2 *
          ∑ i : Fin (k + 1), ∫ q in s, ‖(j a).ofLp i q‖ ^ 2 ∂μ := by
  classical
  intro G P M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro j μ g W Core s t hs ht w hw hCover hAdj hTan B hB hLe hOutside hInside a
  let D : ℝ := ((k + 1 : ℕ) : ℝ) * B
  let V : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => w q.val • a.val.val q
  have hMul := ambient_cutoff_tensor_smooth S w hw hCover 1 a.val.val a.val.property.1 a.property
  have hVO := hMul.2.1
  have hV0 := hMul.2.2
  let aR : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) 0 :=
    fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (w q.val)
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun q : P => w q.val) :=
    hw.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have haR : CovariantSobolev.SmoothTensor ℝ aR := by
    apply (TrivialTensorChartSmoothness.original_smooth_iff_chart ℝ aR).mpr
    intro q β
    exact (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
  -- The order-zero case of the published all-order law identifies its
  -- smooth product with the literal pointwise scalar multiplier.
  let Jet {r : ℕ} := CovariantSobolev.jetAt (p := r) ASDAdjoint.AdjointModel g S.nativeAdjoint.val
  let Dr := KnotHolonomy.Dots.Development.GaugeGeometry.trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let realEval (q : P) (n : ℕ) := CovariantSobolev.jetAt ℝ g Dr aR n q
  let noDirections {F : Type} : Fin 0 → F := Fin.elim0
  have jetZero {r : ℕ} (T : ASDAdjoint.CovariantTensor S.bundle r) (q : P)
      (v : Fin r → TangentSpace (𝓡 4) q) :
      Jet T 0 q v = T q v := by
    change T q (fun i => FiberBundle.extend (Model 4) (v i) q) = T q v
    exact congrArg (T q) (funext fun i => FiberBundle.extend_apply_self _ _)
  let hProduct :=
    OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
      S hS 0 1 aR a.val.val haR a.val.property.1
  let C := Classical.choose hProduct
  have hC := Classical.choose_spec hProduct
  have append_empty (q : P) (v : Fin 1 → TangentSpace (𝓡 4) q) :
      Fin.append (noDirections : Fin 0 → TangentSpace (𝓡 4) q) v = v := by
    funext i
    fin_cases i
    rfl
  have hValue : C = V := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    have hh := hC.2.2 q 0 noDirections noDirections v
    change Jet C 0 q (pack 1 0 noDirections (Fin.append noDirections v)) =
      (realEval q 0 (pack 0 0 noDirections noDirections)) • Jet a.val.val 0 q (pack 1 0 noDirections v) + 0 at hh
    simp only [add_zero, append_empty, pack_zero, jetZero] at hh
    change C q v = (aR q noDirections) • a.val.val q v at hh
    exact hh
  have hVS : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel V := hValue ▸ hC.1


  have hMeas (i : Fin (k+1)) : AEStronglyMeasurable (W V i.val) μ := by
    let F := CovariantSobolev.JetValue (n := 4)
      (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 1 i.val
    letI : MeasurableSpace F := borel F
    letI : BorelSpace F := ⟨rfl⟩
    have hread : @Measurable P F (borel P) (borel F) (W V i.val) :=
      OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 1 V hVS (fun _ => 1) measurable_const i.val
    exact hread.aestronglyMeasurable
  have hsum : MemLp (fun q : P => ∑ i : Fin (k + 1), ‖W a.val.val i.val q‖) 2 μ := by
    simpa only [Finset.sum_apply] using
      (memLp_finsetSum Finset.univ (fun i (_ : i ∈ Finset.univ) => (a.val.property.2 i).norm))
  have hmajor : MemLp (fun q : P => B * ∑ i : Fin (k + 1), ‖W a.val.val i.val q‖) 2 μ := by
    change MemLp (B • (fun q : P => ∑ i : Fin (k + 1), ‖W a.val.val i.val q‖)) 2 μ
    exact hsum.const_smul B
  have hMem (i : Fin (k + 1)) : MemLp (W V i.val) 2 μ := by
    refine hmajor.of_le (hMeas i) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hB (Finset.sum_nonneg fun _ _ => norm_nonneg _))]
    exact hLe a i q
  let b : Core := ⟨⟨V, hVS, hMem⟩, hVO⟩
  have hInAE : ∀ᵐ q ∂μ, ∀ i : Fin (k + 1), (j a).ofLp i q = W a.val.val i.val q :=
    ae_all_iff.mpr (fun i => (a.val.property.2 i).coeFn_toLp)
  have hOutAE : ∀ᵐ q ∂μ, ∀ i : Fin (k + 1), (j b).ofLp i q = W V i.val q :=
    ae_all_iff.mpr (fun i => (hMem i).coeFn_toLp)
  have hRead : (fun q => (j b).ofLp 0 q) =ᵐ[μ] (fun q => w q.val • (j a).ofLp 0 q) := by
    filter_upwards [hInAE, hOutAE] with q hi ho
    rw [ho 0, hi 0]
    exact hV0 q
  have hSupp (i : Fin (k + 1)) : ∀ᵐ q ∂μ, q ∉ s → (j b).ofLp i q = 0 := by
    filter_upwards [hOutAE] with q ho hqs
    rw [ho i]
    exact hOutside a i q hqs
  have hSame (i : Fin (k + 1)) :
      (fun q => (j b).ofLp i q) =ᵐ[(μ : Measure P).restrict t] fun q => (j a).ofLp i q := by
    filter_upwards [ae_mono Measure.restrict_le_self hInAE,
      ae_mono Measure.restrict_le_self hOutAE, ae_restrict_mem ht] with q hi ho hq
    rw [ho i, hi i]
    exact hInside a i q hq
  have hPoint : ∀ᵐ q ∂(μ : Measure P).restrict s,
      (∑ i, ‖(j b).ofLp i q‖ ^ 2) ≤ D ^ 2 * ∑ i, ‖(j a).ofLp i q‖ ^ 2 := by
    filter_upwards [ae_mono Measure.restrict_le_self hInAE, ae_mono Measure.restrict_le_self hOutAE]
      with q hi ho
    simp only [hi, ho]
    simpa [D, Fintype.card_fin] using sum_sq_le_of_leibniz_slot_bound
      (fun i : Fin (k + 1) => ‖W a.val.val i.val q‖)
      (fun i : Fin (k + 1) => ‖W V i.val q‖) B
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hB (fun i => hLe a i q)
  exact ⟨b, rfl, hRead, hSupp, hSame, jet_local_energy_of_pointwise hs (j a) (j b) D hPoint
    (fun i => (ae_restrict_iff' hs.compl).mpr (hSupp i))⟩

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 600000 in
theorem the_actual_end_plateau_multiplies_the_same_rank_one_native_connection_with_local_energy :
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
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Time := Completion.PositiveTime;
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
  let Am := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ A m};
  let Bm := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ B m};
  let T := fun m : ℕ => Ioo ((23 / 16 : ℝ) + m) (49 / 16 + m);
  let Kstrip := fun m : ℕ => Icc ((21 / 16 : ℝ) + m) (51 / 16 + m);
  let Kphys := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ Kstrip m};
  let Tphys := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ T m};
  let eta := fun (m : ℕ) (t : ℝ) =>
    Real.smoothTransition (8 * (t - ((21 / 16 : ℝ) + m))) *
      Real.smoothTransition (8 * (((51 / 16 : ℝ) + m) - t));
  S.GeometryConditions →
  ∀ region : Bool → Set P,
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Time)
        (hz : E e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e, ∃ z : UnitS3 × Time, E e z ∉ Set.range (Completion.surfaceMap disk)) →
    (∀ a : P, Measurable fun q : P =>
      Trivialization.continuousLinearMapAt ℝ
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) q) q ∘SL
        Trivialization.symmL ℝ
          (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber S.bundle) a) q) →
    (∀ a : P, Measurable fun q : P =>
      Trivialization.continuousLinearMapAt ℝ
          (trivializationAt (Model 4) (TangentSpace (𝓡 4)) a) q ∘SL
        Trivialization.symmL ℝ
          (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q) q) →
  (∀ e m, IsCompact (Kphys e m) ∧ IsOpen (Tphys e m) ∧
    Am e m ⊆ Tphys e m ∧ Tphys e m ⊆ Kphys e m ∧ Kphys e m ⊆ Bm e m) ∧
  ∃ η : Bool → ℕ → M → ℝ,
    (∀ e m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η e m) ∧ HasCompactSupport (η e m) ∧
      tsupport (η e m) ⊆ Kphys e m ∧
      (∀ x : M, 0 ≤ η e m x ∧ η e m x ≤ 1) ∧
      (∀ z : UnitS3 × Time, η e m (E e z) = eta m z.2.val) ∧
      (∀ x ∈ Tphys e m, η e m x = 1) ∧
      (∀ x ∉ Kphys e m, η e m x = 0)) ∧
    let μ := S.measure;
    let Ead := S.bundle;
    let J := S.adjoint;
    let Aref := S.reference.val.val;
    let g := S.metricData.metric;
    let Dref := S.nativeAdjoint;
    let Tensor := ASDAdjoint.CovariantTensor Ead 1;
    ∀ k : ℕ,
      let Jet := ASDDomains.JetSpace μ 1 k;
      let Native := ASDDomains.SobolevJetSet Ead J S.atlas g μ Aref Dref 1 k;
      let Sob := ASDDomains.Sobolev Ead J S.atlas g μ Aref Dref 1 k;
      let Core := ASDDomains.OrbifoldCore Ead J S.atlas g μ Aref Dref 1 k;
      let jet := ASDDomains.jetMap Ead J S.atlas g μ Aref Dref 1 k;
      ∀ (X : Submodule ℝ Jet) (hX : (X : Set Jet) = Native),
        let asSob := fun (x : X) => (⟨x.val, by
          change x.val ∈ Native
          rw [← hX]
          exact x.property⟩ : Sob);
        ∃ (D : ℝ) (Cut : Bool → ℕ → X →L[ℝ] X),
          0 < D ∧
          ∀ e m,
            ‖Cut e m‖ ≤ D ∧
            ∀ x : X,
              ((fun q : P => (Cut e m x).val.ofLp 0 q) =ᵐ[μ]
                fun q : P => η e m q.val • x.val.ofLp 0 q) ∧
              (∀ j : Fin (k+1), ∀ᵐ q ∂μ,
                q.val ∉ Kphys e m → (Cut e m x).val.ofLp j q = 0) ∧
              (∀ j : Fin (k+1),
                (fun q : P => (Cut e m x).val.ofLp j q) =ᵐ[μ.restrict {q : P | q.val ∈ Tphys e m}]
                  fun q => x.val.ofLp j q) ∧
              ‖Cut e m x‖ ^ 2 ≤ D ^ 2 *
                (∑ j : Fin (k+1), ∫ q in {q : P | q.val ∈ Bm e m},
                  ‖x.val.ofLp j q‖ ^ 2 ∂μ) ∧
              (∀ (u : Core), x.val = jet u → ∃ v : Core,
                v.val.val = (fun q : P => η e m q.val • u.val.val q) ∧
                (Cut e m x).val = jet v) ∧
              (∀ (φ : P → ℝ) (A : Tensor),
                ASDDomains.PhysicalRealization Ead J S.atlas g μ Aref Dref 1 k φ (asSob x) A →
                ASDDomains.PhysicalRealization Ead J S.atlas g μ Aref Dref 1 k φ
                  (asSob (Cut e m x)) (fun q : P => η e m q.val • A q)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro M
  letI : T2Space M := G.ambientT2
  letI : SecondCountableTopology M := G.ambientSecondCountable
  intro E Time _A _B Am Bm _T _Kstrip Kphys Tphys _eta hGeom region hOpen hRegion _hNonempty hAdj hTan
  have hPlateau := actual_plateau_and_full_axis_lift S hGeom
  let w := Classical.choose hPlateau.2
  have hw := (Classical.choose_spec hPlateau.2).1
  have hCover := (Classical.choose_spec hPlateau.2).2
  have hBands := hPlateau.1
  refine ⟨hBands, w, hw, ?_⟩
  intro μ Ead J Aref g Dref _Tensor k _Jet _Native _Sob _Core j X hX asSob
  let s (e : Bool) (m : ℕ) : Set P := {q | q.val ∈ Kphys e m}
  let t (e : Bool) (m : ℕ) : Set P := {q | q.val ∈ Tphys e m}
  let b (e : Bool) (m : ℕ) : Set P := {q | q.val ∈ Bm e m}
  have hClosed (e : Bool) (m : ℕ) : IsClosed (s e m) :=
    (hBands e m).1.isClosed.preimage continuous_subtype_val
  have hOpened (e : Bool) (m : ℕ) : IsOpen (t e m) :=
    (hBands e m).2.1.preimage continuous_subtype_val
  have hSub (e : Bool) (m : ℕ) : s e m ⊆ b e m :=
    fun _ h => (hBands e m).2.2.2.2 h
  have hSmooth (e : Bool) (m : ℕ) := (hw e m).1
  have hOutside (e : Bool) (m : ℕ) := (hw e m).2.2.2.2.2.2
  have hInside (e : Bool) (m : ℕ) := (hw e m).2.2.2.2.2.1
  have hProfile (e : Bool) (m : ℕ) := (hw e m).2.2.2.2.1
  have hBound (e : Bool) (m : ℕ) (q : P) : ‖w e m q.val‖ ≤ 1 := by
    have h := (hw e m).2.2.2.1 q.val
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hUnif := uniform_one_form_plateau_bound S hGeom k region hOpen hRegion
    w hSmooth hCover (fun e m => (hBands e m).1) hOutside hProfile
  let C := Classical.choose hUnif
  have hC := (Classical.choose_spec hUnif).1
  have hJet := (Classical.choose_spec hUnif).2
  have hInject : Injective (fun x : X => x.val.ofLp (0 : Fin (k+1))) := by
    intro x y h
    have e : ASDDomains.zeroJet Ead J S.atlas g μ Aref Dref 1 k (asSob x) =
        ASDDomains.zeroJet Ead J S.atlas g μ Aref Dref 1 k (asSob y) := h
    have he := AdjointZeroJetFaithfulness.zeroJet_injective Ead J S.atlas g μ Aref Dref
      1 k hGeom.volume e
    have hval : (asSob x).val = (asSob y).val := congrArg Subtype.val he
    exact Subtype.ext hval
  let D := ((k + 1 : ℕ) : ℝ) * C
  have hD : 0 < D := mul_pos (by exact_mod_cast Nat.succ_pos k) hC
  let F (i : Fin (k + 1)) := CovariantSobolev.JetValue
    (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 1 i.val
  have hLift (e : Bool) (m : ℕ) := one_form_core_plateau S hGeom k (s e m) (t e m)
    (hClosed e m).measurableSet (hOpened e m).measurableSet (w e m) (hSmooth e m)
    (hCover e m) hAdj hTan C hC.le
    (fun a i q => hJet e m a.val.val a.val.property.1 a.property i q)
    (fun a i q hq => by
      have h0 := one_form_cutoff_jet_of_open_constant S hGeom (s e m)ᶜ (hClosed e m).isOpen_compl
        (w e m) (hSmooth e m) (hCover e m) 0 (fun y hy => hOutside e m y.val hy)
        a.val.val a.val.property.1 a.property q hq i.val
      simpa only [zero_smul] using h0)
    (fun a i q hq => by
      have h1 := one_form_cutoff_jet_of_open_constant S hGeom (t e m) (hOpened e m)
        (w e m) (hSmooth e m) (hCover e m) 1 (fun y hy => hInside e m y.val hy)
        a.val.val a.val.property.1 a.property q hq i.val
      simpa only [one_smul] using h1)
  let D₀ := AdjointCoreSubspace.coreJetSubmodule Ead J S.atlas g μ Aref Dref 1 k
  have hD₀ := AdjointCoreSubspace.coreJetSubmodule_carrier Ead J S.atlas g μ Aref Dref 1 k
  have hφ (e : Bool) (m : ℕ) : AEStronglyMeasurable (fun q : P => w e m q.val) μ := by
    have hc : Continuous (fun q : P => w e m q.val) :=
      (hSmooth e m).continuous.comp continuous_subtype_val
    exact hc.aestronglyMeasurable
  have hUse (e : Bool) (m : ℕ) :=
    extend_plateau_from_core (F := F) (μ := (μ : Measure P)) (s := s e m) (t := t e m)
      (hClosed e m).measurableSet j D₀ hD₀ X hX 0 hInject
      (fun q : P => w e m q.val) (hφ e m) (hBound e m) D hD.le
      (fun a => by
        obtain ⟨v, _, hv⟩ := hLift e m a
        exact ⟨v, hv⟩)
  choose Cut hCutNorm hCut hCore using hUse
  refine ⟨D, Cut, hD, fun e m => ⟨hCutNorm e m, ?_⟩⟩
  intro x
  have h := hCut e m x
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, ?_⟩
  · apply h.2.2.2.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    apply Finset.sum_le_sum
    intro i _
    exact integral_mono_measure (Measure.restrict_mono (hSub e m) le_rfl)
      (ae_of_all _ (fun q => sq_nonneg ‖x.val.ofLp i q‖)) (lp_integrable_sq _).restrict
  · intro a ha
    obtain ⟨v, hv, hv₀, _, _, _⟩ := hLift e m a
    exact ⟨v, hv, hCore e m a v hv₀ x ha⟩
  · intro φ A hA
    change (fun q : P => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) A q) =ᵐ[(μ : Measure P)]
      (fun q : P => φ q • x.val.ofLp 0 q) at hA
    change (fun q : P => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
      g ASDDomains.coefficientBasis (fun _ => 1) (fun y : P => w e m y.val • A y) q) =ᵐ[(μ : Measure P)]
      (fun q : P => φ q • (Cut e m x).val.ofLp 0 q)
    filter_upwards [hA, h.1] with q hRead hZero
    have hs :
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
          (fun _ => 1) (fun y : P => w e m y.val • A y) q =
        w e m q.val • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
          ASDDomains.coefficientBasis (fun _ => 1) A q := by
      apply WithLp.ofLp_injective 2
      funext index
      simp only [CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp, WithLp.ofLp_smul,
        Pi.smul_apply, smul_apply, one_mul, CovariantSobolev.metricFiberCoefficient,
        map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1
      funext i
      ring
    calc
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis
          (fun _ => 1) (fun y : P => w e m y.val • A y) q
        = w e m q.val • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
            ASDDomains.coefficientBasis (fun _ => 1) A q := hs
      _ = w e m q.val • (φ q • x.val.ofLp 0 q) := congrArg (w e m q.val • ·) hRead
      _ = φ q • (w e m q.val • x.val.ofLp 0 q) := smul_comm _ _ _
      _ = φ q • (Cut e m x).val.ofLp 0 q := congrArg (φ q • ·) hZero.symm

end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndPlateausLocalizeTheNativeConnection

