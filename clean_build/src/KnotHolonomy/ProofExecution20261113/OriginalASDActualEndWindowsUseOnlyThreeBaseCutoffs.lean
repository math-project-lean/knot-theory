import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDAmbientEndSlabTransportsItsActualFullAxisScalarCore
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs

universe u

set_option linter.unusedVariables false in
def expectedType : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let adjPreferred := fun a q : P =>
    ((trivializationAt ASDAdjoint.AdjointModel AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ASDAdjoint.AdjointModel AdjV a).symmL ℝ q);
  let tanFixed := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap) (adjPreferred a)) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (tanFixed a)) →

  ∀ reducible : Bool → Prop, S.EndWeightConditions reducible →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, ∃ z : UnitS3 × Completion.PositiveTime, endMap e z ∉ Set.range (Completion.surfaceMap disk)) →
      let M := Completion.Ambient disk;
      let A := fun m : ℕ => Set.Icc ((3/2 : ℝ) + m) (3 + m);
      let B := fun m : ℕ => Set.Ioo ((5/4 : ℝ) + m) (13/4 + m);
      let Am := fun e m => endMap e '' {z : UnitS3 × Completion.PositiveTime | z.2.val ∈ A m};
      let strip := fun e m => {q : P | q ∈ region e ∧ readTime e q ∈ B m};
      let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2));
      let step := fun t : ℝ => Real.smoothTransition (2 * (t - 3 / 2));
      let b := fun (m : ℕ) (t : ℝ) => step (t-m) - step (t-(m+1 : ℕ));
      let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
      let base := fun (j : Fin 3) (t : ℝ) => cut (t+j.val)^2 * b 0 t;
      let SmoothLift := fun (χ : M → ℝ) =>
        ∀ s : Completion.Surface disk,
          let C := S.atlas.charts s;
          let U := ASDGeometry.uniformizingSource G ν C.chart;
          let Φ := ASDGeometry.uniformizingMap G ν C.chart;
          ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
            ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
      ∀ α : Bool → ℕ → M → ℝ,
        (∀ e m, tsupport (α e m) ⊆ Am e m ∧
          ∀ z : UnitS3 × Completion.PositiveTime,
            α e m (endMap e z) = cut z.2.val ^ 2 * b m z.2.val) →
        ∃ (f : Bool → ℕ → OpenPartialHomeomorph P P) (αbase : Bool → Fin 3 → M → ℝ)
          (cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P)),
          (∀ e m, (f e m).source = region e ∧
            (f e m).target = {q : P | q ∈ region e ∧ 1 + (m : ℝ) < readTime e q} ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
            ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
            ∀ q ∈ region e, readTime e (f e m q) = readTime e q + m) ∧
          ((∀ e (p : Cyl e),
              (((cyl e p).val : P).val : M) =
                endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
            (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
            ∀ (e : Bool) (m : ℕ),
              (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
                S.metricData.metric.tensor q v w =
                  S.metricData.metric.tensor (f e m q)
                    (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
              (∀ z : Cyl e, f e m (cyl e z).val =
                (cyl e (z.1,⟨z.2.val + (m : ℝ),
                  by
                    change (1 : ℝ) < z.2.val + (m : ℝ)
                    have hz : (1 : ℝ) < z.2.val := z.2.property
                    exact lt_of_lt_of_le hz (le_add_of_nonneg_right (Nat.cast_nonneg m))⟩)).val) ∧
              let μ := (S.measure : Measure P);
              let tail := {q : P | q ∈ region e ∧ 1 + (m : ℝ) < readTime e q};
              let push : P → P := by classical exact (region e).piecewise (f e m) id;
              MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail)) ∧
          (∀ e j, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (αbase e j) ∧
            HasCompactSupport (αbase e j) ∧ tsupport (αbase e j) ⊆ Am e 0 ∧
            (∀ q : M, 0 ≤ αbase e j q ∧ αbase e j q ≤ 1) ∧ SmoothLift (αbase e j) ∧
            ∀ z : UnitS3 × Completion.PositiveTime, αbase e j (endMap e z) = base j z.2.val) ∧
          (∀ e m, ∀ q ∈ region e, α e m (f e m q).val = αbase e (mode m) q.val) ∧
          ∀ (N : ℕ) (W : Bool → Fin N → Set M) (ρ : Bool → Fin N → M → ℝ),
            (∀ e i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ e i) ∧ tsupport (ρ e i) ⊆ W e i ∧
              (∀ q : M, 0 ≤ ρ e i q ∧ ρ e i q ≤ 1) ∧ SmoothLift (ρ e i)) →
            (∀ e q, q ∈ Am e 0 → ∑ i, ρ e i q = 1) →
            let γbase := fun e (j : Fin 3) i (q : M) => αbase e j q * ρ e i q;
            (∀ e j i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γbase e j i) ∧ HasCompactSupport (γbase e j i) ∧
              tsupport (γbase e j i) ⊆ Am e 0 ∩ W e i ∧
              (∀ q : M, 0 ≤ γbase e j i q ∧ γbase e j i q ≤ 1) ∧ SmoothLift (γbase e j i)) ∧
            ∃ γ : Bool → ℕ → Fin N → P → ℝ,
              (∀ e m i, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ e m i) ∧
                tsupport (γ e m i) ⊆ {q : P | q.val ∈ Am e m} ∧
                tsupport (γ e m i) ⊆ strip e m ∧
                (∀ q : P, 0 ≤ γ e m i q ∧ γ e m i q ≤ 1) ∧
                ∀ q ∈ region e, γ e m i (f e m q) = γbase e (mode m) i q.val) ∧
              ∀ e m q, ∑ i, γ e m i q = α e m q.val


open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm


set_option linter.style.haveILetI false

private def profileCut (t : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * Real.smoothTransition (t - 2))

private def profileStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (t - 3 / 2))

private def profileBump (m : ℕ) (t : ℝ) : ℝ :=
  profileStep (t-m) - profileStep (t-(m+1 : ℕ))

private def profileMode (m : ℕ) : Fin 3 :=
  if m = 0 then 0 else if m = 1 then 1 else 2

private def profileBase (j : Fin 3) (t : ℝ) : ℝ :=
  profileCut (t+j.val)^2 * profileBump 0 t

private def band (m : ℕ) : Set ℝ :=
  Icc ((3/2 : ℝ) + m) (3 + m)

private abbrev EndSource := UnitS3 × Completion.PositiveTime

/-- The time bump is the same translate at every position, and vanishes outside
its original closed time band. -/
private theorem originalBumpProperties :
    (∀ m t, profileBump m t = profileBump 0 (t - m) ∧
      0 ≤ profileBump m t ∧ profileBump m t ≤ 1) ∧
    ∀ t ∉ band 0, profileBump 0 t = 0 := by
  refine ⟨?_, ?_⟩
  · exact
      OriginalASDNativeEndCutoffHasItsExactUniformTranslatedStrips.the_same_original_end_cutoff_and_square_have_uniform_translated_strip_partition.{0}.2.2.2.1
  · intro t ht
    have hInterval : t ∉ Icc (3/2 : ℝ) 3 := by simpa [band] using ht
    by_cases hlo : (3/2 : ℝ) ≤ t
    · have hhi : (3 : ℝ) < t := lt_of_not_ge (fun ht => hInterval ⟨hlo, ht⟩)
      have h₀ : 1 ≤ 2 * ((t - ((0 : ℕ) : ℝ)) - 3 / 2) := by norm_num; linarith
      have h₁ : 1 ≤ 2 * ((t - ((0 + 1 : ℕ) : ℝ)) - 3 / 2) := by norm_num; linarith
      simp only [profileBump, profileStep, Real.smoothTransition.one_of_one_le h₀,
        Real.smoothTransition.one_of_one_le h₁, sub_self]
    · have h₀ : 2 * ((t - ((0 : ℕ) : ℝ)) - 3 / 2) ≤ 0 := by norm_num; linarith
      have h₁ : 2 * ((t - ((0 + 1 : ℕ) : ℝ)) - 3 / 2) ≤ 0 := by norm_num; linarith
      simp only [profileBump, profileStep, Real.smoothTransition.zero_of_nonpos h₀,
        Real.smoothTransition.zero_of_nonpos h₁, sub_self]

private theorem baseProfileProperties (j : Fin 3) :
    ContDiff ℝ ∞ (profileBase j) ∧
      (∀ t ∉ band 0, profileBase j t = 0) ∧
      ∀ t, 0 ≤ profileBase j t ∧ profileBase j t ≤ 1 := by
  have hCut : ContDiff ℝ ∞ profileCut :=
    Real.contDiff_sin.comp (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hStep : ContDiff ℝ ∞ profileStep :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hBump : ContDiff ℝ ∞ (profileBump 0) :=
    (hStep.comp (contDiff_id.sub contDiff_const)).sub
      (hStep.comp (contDiff_id.sub contDiff_const))
  refine ⟨((hCut.comp (contDiff_id.add contDiff_const)).pow 2).mul hBump, ?_, ?_⟩
  · intro t ht
    rw [profileBase, originalBumpProperties.2 t ht, mul_zero]
  · intro t
    have hb := (originalBumpProperties.1 0 t).2
    have hc : profileCut (t + j.val) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      have hAbs : |profileCut (t + j.val)| ≤ 1 := Real.abs_sin_le_one _
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    exact ⟨mul_nonneg (sq_nonneg _) hb.1,
      (mul_le_of_le_one_left hb.1 hc).trans hb.2⟩

/-- At depth at least two, the sine profile has already reached its plateau
where the translated time bump can be nonzero. -/
private theorem originalProfileMoves (m : ℕ) (t : ℝ) :
    profileCut (t + m) ^ 2 * profileBump m (t + m) =
      profileBase (profileMode m) t := by
  have hb : profileBump m (t + m) = profileBump 0 t := by
    rw [(originalBumpProperties.1 m (t+m)).1, add_sub_cancel_right]
  rw [hb]
  by_cases hBand : t ∈ band 0
  · by_cases h₀ : m = 0
    · subst m
      rfl
    · by_cases h₁ : m = 1
      · subst m
        rfl
      · have hDepth : 2 ≤ m := by omega
        have hMode : profileMode m = 2 := by simp [profileMode, h₀, h₁]
        have hlo : (3/2 : ℝ) ≤ t := by simpa [band] using hBand.1
        have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hDepth
        have hSat (s : ℝ) (hs : (2 : ℝ) ≤ s) : profileCut (t + s) = 1 := by
          have h : 1 ≤ t + s - 2 := by linarith
          simp [profileCut, Real.smoothTransition.one_of_one_le h, Real.sin_pi_div_two]
        change _ = profileCut (t + (profileMode m).val) ^ 2 * profileBump 0 t
        rw [hMode]
        change _ = profileCut (t + 2) ^ 2 * profileBump 0 t
        rw [hSat m hmr, hSat 2 le_rfl]
  · rw [profileBase, originalBumpProperties.2 t hBand]
    simp only [mul_zero]

/-- Extend a locally smooth scalar by its zero germ off its closed support. -/
private theorem smoothOfClosedSupport {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model 4) M] {R Q : Set M} {w φ : M → ℝ}
    (hR : IsOpen R) (hQ : IsClosed Q) (hQR : Q ⊆ R)
    (hSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ R)
    (hOn : EqOn w φ R) (hZero : ∀ q ∉ Q, w q = 0) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ w := by
  intro q
  by_cases h : q ∈ Q
  · have hq := hQR h
    have hNear : ∀ᶠ y in 𝓝 q, y ∈ R := hR.mem_nhds hq
    exact (hSmooth.contMDiffAt (hR.mem_nhds hq)).congr_of_eventuallyEq
      (hNear.mono fun y hy => hOn hy)
  · have hNear : ∀ᶠ y in 𝓝 q, y ∉ Q := hQ.isOpen_compl.mem_nhds h
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hNear.mono fun y hy => hZero y hy)

/-- The compact ambient slab, restricted to the actual complement, is exactly
the original region equipped with the corresponding time band. -/
private theorem ambientSlab_iff
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (e : Bool) (region : Set (ASDGeometry.Complement G))
    (readTime : ASDGeometry.Complement G → ℝ)
    (hRegion : ∀ q, q ∈ region ↔ ∃ (z : EndSource)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q)
    (hTime : ∀ z (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk)),
      1 < z.2.val → readTime (ASDGeometry.endPoint G e z hz) = z.2.val)
    (m : ℕ) (q : ASDGeometry.Complement G) :
    q.val ∈ ASDGeometry.openEndMap (d := disk) e '' {z : EndSource | z.2.val ∈ band m}
      ↔ q ∈ region ∧ readTime q ∈ band m := by
  constructor
  · rintro ⟨z, hzBand, heq⟩
    have hzOff : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk) := by
      rw [heq]
      exact q.property
    have hz1 : 1 < z.2.val := by
      have hlo : (3/2 : ℝ) + m ≤ z.2.val := hzBand.1
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hPoint : ASDGeometry.endPoint G e z hzOff = q := Subtype.ext heq
    exact ⟨(hRegion q).2 ⟨z, hzOff, hz1, hPoint⟩, by
      rw [← hPoint, hTime z hzOff hz1]
      exact hzBand⟩
  · rintro ⟨hq, ht⟩
    obtain ⟨z, hzOff, hz1, rfl⟩ := (hRegion q).1 hq
    rw [hTime z hzOff hz1] at ht
    exact ⟨z, ht, rfl⟩

private theorem timeBandShift (m : ℕ) (t : ℝ) : t + m ∈ band m ↔ t ∈ band 0 := by
  simp only [band, mem_Icc, Nat.cast_zero, add_zero]
  constructor <;> rintro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩


theorem the_same_actual_end_cutoffs_and_windows_come_from_three_fixed_base_profiles :
    expectedType := by
  classical
  intro K disk ν omega S G
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro P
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
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap hGeom AdjV Tan AdjMap TanMap
    adjPreferred tanFixed hAdj hTan reducible hWeight region readTime hOpen hRegion hTime hOff
    M A B Am strip cut step b mode base SmoothLift α hα
  have hBand : ∀ e m, IsCompact (Am e m) :=
    fun e m =>
      ((OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets.the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets
        S hGeom).1 e m).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAxisHeight⟩ :=
    OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hGeom

  let height := actualCompletedHeight disk
  let R (e : Bool) := Set.range (endMap e)
  have hROpen (e : Bool) : IsOpen (R e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.isOpen_range
    · exact G.outerOpenEnd_openEmbedding.isOpen_range
  have hHeight (e : Bool) : ContMDiffOn (𝓡 4) 𝓘(ℝ,ℝ) ∞ height (R e) :=
    originalSmoothEndHeight% G e
  let αbase (e : Bool) (j : Fin 3) (q : M) : ℝ :=
    if q ∈ R e then profileBase j (height q) else 0
  have hBaseOn (e : Bool) (j : Fin 3) : EqOn (αbase e j) (profileBase j ∘ height) (R e) :=
    fun _ hq => ite_eq_left hq
  have hBaseValue (e : Bool) (j : Fin 3) (z : EndSource) :
      αbase e j (endMap e z) = base j z.2.val := by
    rw [hBaseOn e j (mem_range_self z)]
    change profileBase j (actualCompletedHeight disk (endMap e z)) = profileBase j z.2.val
    rw [actualCompletedHeight_openEnd disk e z]
  have hBaseZero (e : Bool) (j : Fin 3) (q : M) (hq : q ∉ Am e 0) :
      αbase e j q = 0 := by
    by_cases hqR : q ∈ R e
    · obtain ⟨z, rfl⟩ := hqR
      rw [hBaseValue]
      exact (baseProfileProperties j).2.1 z.2.val (fun hz => hq ⟨z, hz, rfl⟩)
    · exact ite_eq_right hqR
  have hBaseSupport (e : Bool) (j : Fin 3) : tsupport (αbase e j) ⊆ Am e 0 :=
    closure_minimal (fun q hq => by by_contra h; exact hq (hBaseZero e j q h))
      (hBand e 0).isClosed
  have hBaseSmooth (e : Bool) (j : Fin 3) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (αbase e j) :=
    smoothOfClosedSupport (hROpen e) (hBand e 0).isClosed (image_subset_range _ _)
      ((baseProfileProperties j).1.contMDiff.comp_contMDiffOn (hHeight e))
      (hBaseOn e j) (hBaseZero e j)
  have hBaseRange (e : Bool) (j : Fin 3) (q : M) :
      0 ≤ αbase e j q ∧ αbase e j q ≤ 1 := by
    by_cases hq : q ∈ R e
    · rw [hBaseOn e j hq]
      exact (baseProfileProperties j).2.2 (height q)
    · change 0 ≤ (if q ∈ R e then profileBase j (height q) else 0) ∧
        (if q ∈ R e then profileBase j (height q) else 0) ≤ 1
      rw [ite_eq_right hq]
      exact ⟨le_rfl, zero_le_one⟩

  have hBaseLift (e : Bool) (j : Fin 3) : SmoothLift (αbase e j) := by
    intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let Φ := ASDGeometry.uniformizingMap G ν C.chart
    let O := U ∩ Φ ⁻¹' (endMap e '' {z : EndSource | 1 < z.2.val})
    have hUOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
    have hΦ : ContinuousOn Φ U :=
      C.chart.chart.continuousOn.comp
        (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
        (fun _ hz => hz)
    obtain ⟨hO, hTimeLift, _⟩ := hAxisHeight s e (1 : Fin 2) 0
    have hOOpen : IsOpen O := hO
    have hTimeSmooth : ContDiffOn ℝ ∞ (height ∘ Φ) O := hTimeLift
    have hOn : EqOn (αbase e j ∘ Φ) (profileBase j ∘ height ∘ Φ) O := fun z hz => by
      obtain ⟨p, _, hp⟩ := hz.2
      exact hBaseOn e j ⟨p, hp⟩
    refine ⟨?_, fun k z hz => congrArg (αbase e j) (C.deck_base k z hz)⟩
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hp : Φ z ∈ Am e 0
    · have hzO : z ∈ O := by
        obtain ⟨p, hpBand, hPoint⟩ := hp
        have hlo : (3/2 : ℝ) ≤ p.2.val := by
          simpa only [Nat.cast_zero, add_zero] using
            (show (3/2 : ℝ) + ((0 : ℕ) : ℝ) ≤ p.2.val from hpBand.1)
        exact ⟨hz, p, (by norm_num : (1 : ℝ) < 3/2).trans_le hlo, hPoint⟩
      have hNear : ∀ᶠ y in 𝓝 z, y ∈ O := hOOpen.mem_nhds hzO
      exact (((baseProfileProperties j).1.comp_contDiffOn hTimeSmooth).contDiffAt
        (hOOpen.mem_nhds hzO)).congr_of_eventuallyEq (hNear.mono fun _ hy => hOn hy)
    · have hZeroOpen : IsOpen (U ∩ Φ ⁻¹' (Am e 0)ᶜ) :=
        hΦ.isOpen_inter_preimage hUOpen (hBand e 0).isClosed.isOpen_compl
      have hNear : ∀ᶠ y in 𝓝 z, y ∈ U ∩ Φ ⁻¹' (Am e 0)ᶜ :=
        hZeroOpen.mem_nhds ⟨hz, hp⟩
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (hNear.mono fun y hy => hBaseZero e j (Φ y) hy.2)

  -- Select the same physical translations from the native scalar transport.
  obtain ⟨cyl, hCylPoint, hCylTime, _hCylMeasure, hTranslation⟩ :=
    OriginalASDAmbientEndSlabTransportsItsActualFullAxisScalarCore.the_same_ambient_supported_scalar_core_and_completed_piece_move_to_the_actual_end_slab
      S hGeom hAdj hTan reducible hWeight region readTime hOpen hRegion hTime
  have hChoose (e : Bool) (m : ℕ) : ∃ F : OpenPartialHomeomorph P P,
      (F.source = region e ∧
        F.target = {q : P | q ∈ region e ∧ 1 + (m : ℝ) < readTime e q} ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ F F.source ∧
        ContMDiffOn (𝓡 4) (𝓡 4) ∞ F.symm F.target ∧
        ∀ q ∈ region e, readTime e (F q) = readTime e q + m) ∧
      (∀ q ∈ region e, ∀ (v w : TangentSpace (𝓡 4) q),
        S.metricData.metric.tensor q v w =
          S.metricData.metric.tensor (F q)
            (mfderiv (𝓡 4) (𝓡 4) F q v) (mfderiv (𝓡 4) (𝓡 4) F q w)) ∧
      (∀ z : Cyl e, F (cyl e z).val =
        (cyl e (z.1,⟨z.2.val + (m : ℝ), by
          change (1 : ℝ) < z.2.val + (m : ℝ)
          have hz : (1 : ℝ) < z.2.val := z.2.property
          exact lt_of_lt_of_le hz (le_add_of_nonneg_right (Nat.cast_nonneg m))⟩)).val) ∧
      MeasurePreserving ((region e).piecewise F id)
        (S.measure.restrict (region e))
        (S.measure.restrict {q : P | q ∈ region e ∧ 1 + (m : ℝ) < readTime e q}) := by
    obtain ⟨p, hp⟩ := hOff e
    obtain ⟨F, hS, hT, hF, hFi, hMetric, hShift, hFT, hPush, _⟩ :=
      hTranslation e (m : ℝ) (Nat.cast_nonneg m) p hp
    exact ⟨F, ⟨hS, hT, hF, hFi, fun q hq => (hFT q hq).1⟩, hMetric, hShift, hPush⟩
  choose f hFAll using hChoose
  have hf (e : Bool) (m : ℕ) := (hFAll e m).1
  have hInverse (e : Bool) (m : ℕ) (q : P) (hq : q ∈ (f e m).target) :
      (f e m).symm q ∈ region e := by
    rw [← (hf e m).1]
    exact (f e m).symm.map_source hq
  have hTargetRegion (e : Bool) (m : ℕ) (q : P) (hq : q ∈ (f e m).target) :
      q ∈ region e := by
    rw [(hf e m).2.1] at hq
    exact hq.1
  have hForward (e : Bool) (m : ℕ) (q : P) (hq : q ∈ region e) :
      f e m q ∈ (f e m).target :=
    (f e m).map_source (by rw [(hf e m).1]; exact hq)
  have hReadOn (e : Bool) (m : ℕ) (q : P) (hq : q ∈ region e) :
      α e m q.val = cut (readTime e q) ^ 2 * b m (readTime e q) := by
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).1 hq
    rw [hTime e z hz ht]
    exact (hα e m).2 z
  have hBaseRead (e : Bool) (j : Fin 3) (q : P) (hq : q ∈ region e) :
      αbase e j q.val = base j (readTime e q) := by
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).1 hq
    rw [hTime e z hz ht]
    exact hBaseValue e j z
  have hTransport (e : Bool) (m : ℕ) (q : P) (hq : q ∈ region e) :
      α e m (f e m q).val = αbase e (mode m) q.val := by
    rw [hReadOn e m _ (hTargetRegion e m _ (hForward e m q hq)),
      (hf e m).2.2.2.2 q hq, hBaseRead e (mode m) q hq]
    exact originalProfileMoves m (readTime e q)

  refine ⟨f, αbase, cyl, hf, ⟨hCylPoint, hCylTime, fun e m => (hFAll e m).2⟩, ?_, hTransport, ?_⟩
  · intro e j
    exact ⟨hBaseSmooth e j,
      (hBand e 0).of_isClosed_subset (isClosed_tsupport _) (hBaseSupport e j),
      hBaseSupport e j, hBaseRange e j, hBaseLift e j, hBaseValue e j⟩
  · intro N W ρ hρ hρSum γbase
    have hγSupport (e : Bool) (j : Fin 3) (i : Fin N) :
        tsupport (γbase e j i) ⊆ Am e 0 ∩ W e i := fun _ hq =>
      ⟨hBaseSupport e j (tsupport_mul_subset_left hq),
        (hρ e i).2.1 (tsupport_mul_subset_right hq)⟩
    have hγSmooth (e : Bool) (j : Fin 3) (i : Fin N) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γbase e j i) := (hBaseSmooth e j).mul (hρ e i).1
    have hγRange (e : Bool) (j : Fin 3) (i : Fin N) (q : M) :
        0 ≤ γbase e j i q ∧ γbase e j i q ≤ 1 := by
      exact ⟨mul_nonneg (hBaseRange e j q).1 ((hρ e i).2.2.1 q).1,
        (mul_le_of_le_one_left ((hρ e i).2.2.1 q).1 (hBaseRange e j q).2).trans
          ((hρ e i).2.2.1 q).2⟩
    have hγLift (e : Bool) (j : Fin 3) (i : Fin N) : SmoothLift (γbase e j i) := by
      intro s
      exact ⟨((hBaseLift e j s).1).mul ((hρ e i).2.2.2 s).1,
        fun k z hz => congrArg (γbase e j i) ((S.atlas.charts s).deck_base k z hz)⟩
    have hγBaseSum (e : Bool) (j : Fin 3) (q : M) : ∑ i, γbase e j i q = αbase e j q := by
      change (∑ i, αbase e j q * ρ e i q) = αbase e j q
      rw [← Finset.mul_sum]
      by_cases hq : q ∈ Am e 0
      · rw [hρSum e q hq, mul_one]
      · rw [hBaseZero e j q hq, zero_mul]
    refine ⟨fun e j i => ⟨hγSmooth e j i,
      (hBand e 0).of_isClosed_subset (isClosed_tsupport _) ((hγSupport e j i).trans inter_subset_left),
      hγSupport e j i, hγRange e j i, hγLift e j i⟩, ?_⟩

    let Q (e : Bool) (m : ℕ) : Set P := {q : P | q.val ∈ Am e m}
    have hQ (e : Bool) (m : ℕ) (q : P) : q ∈ Q e m ↔
        q ∈ region e ∧ readTime e q ∈ band m :=
      ambientSlab_iff G e (region e) (readTime e) (hRegion e) (hTime e) m q
    have hQClosed (e : Bool) (m : ℕ) : IsClosed (Q e m) :=
      (hBand e m).isClosed.preimage continuous_subtype_val
    have hQTarget (e : Bool) (m : ℕ) : Q e m ⊆ (f e m).target := by
      intro q hq
      obtain ⟨hqReg, hBand⟩ := (hQ e m q).1 hq
      rw [(hf e m).2.1]
      have hlo : (3/2 : ℝ) + m ≤ readTime e q := hBand.1
      exact ⟨hqReg, by linarith⟩
    have hQStrip (e : Bool) (m : ℕ) : Q e m ⊆ strip e m := by
      intro q hq
      obtain ⟨hqReg, hBand⟩ := (hQ e m q).1 hq
      have hlo : (3/2 : ℝ) + m ≤ readTime e q := hBand.1
      have hhi : readTime e q ≤ 3 + m := hBand.2
      have hTimeStrip : readTime e q ∈ B m := by
        change (5/4 : ℝ) + m < readTime e q ∧ readTime e q < 13/4 + m
        exact ⟨by linarith, by linarith⟩
      exact ⟨hqReg, hTimeStrip⟩
    have hMovedSlab (e : Bool) (m : ℕ) (q : P) (hq : q ∈ (f e m).target) :
        (f e m).symm q ∈ Q e 0 ↔ q ∈ Q e m := by
      have hReg := hInverse e m q hq
      have hT := (hf e m).2.2.2.2 ((f e m).symm q) hReg
      rw [(f e m).right_inv hq] at hT
      simp only [hQ, hReg, hTargetRegion e m q hq, true_and, hT]
      exact (timeBandShift m _).symm

    let inclusion : P → M := Subtype.val
    have hInclusion : ContMDiff (𝓡 4) (𝓡 4) ∞ inclusion :=
      contMDiff_subtype_val (U := G.complementOpen)
    -- The inverse translation defines the moved scalar on the tail.
    -- Its smaller closed support gives the zero germ across the tail boundary.
    let γ (e : Bool) (m : ℕ) (i : Fin N) (q : P) : ℝ :=
      if q ∈ (f e m).target then γbase e (mode m) i ((f e m).symm q).val else 0
    have hγOn (e : Bool) (m : ℕ) (i : Fin N) (q : P) (hq : q ∈ (f e m).target) :
        γ e m i q = γbase e (mode m) i ((f e m).symm q).val := ite_eq_left hq
    have hγOff (e : Bool) (m : ℕ) (i : Fin N) (q : P) (hq : q ∉ (f e m).target) :
        γ e m i q = 0 := ite_eq_right hq
    have hMovedZero (e : Bool) (m : ℕ) (i : Fin N) (q : P) (hq : q ∉ Q e m) :
        γ e m i q = 0 := by
      by_cases ht : q ∈ (f e m).target
      · rw [hγOn e m i q ht]
        exact image_eq_zero_of_notMem_tsupport fun hSupp =>
          hq ((hMovedSlab e m q ht).1 ((hγSupport e (mode m) i hSupp).1))
      · exact hγOff e m i q ht
    have hMovedSupport (e : Bool) (m : ℕ) (i : Fin N) : tsupport (γ e m i) ⊆ Q e m :=
      closure_minimal (fun q hq => by by_contra h; exact hq (hMovedZero e m i q h))
        (hQClosed e m)
    have hMovedSmooth (e : Bool) (m : ℕ) (i : Fin N) :
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (γ e m i) :=
      smoothOfClosedSupport (f e m).open_target (hQClosed e m) (hQTarget e m)
        (((hγSmooth e (mode m) i).comp hInclusion).comp_contMDiffOn (hf e m).2.2.2.1)
        (fun q hq => hγOn e m i q hq) (hMovedZero e m i)
    refine ⟨γ, ?_, ?_⟩
    · intro e m i
      refine ⟨hMovedSmooth e m i, hMovedSupport e m i,
        (hMovedSupport e m i).trans (hQStrip e m), ?_, ?_⟩
      · intro q
        by_cases hq : q ∈ (f e m).target
        · rw [hγOn e m i q hq]
          exact hγRange e (mode m) i ((f e m).symm q).val
        · rw [hγOff e m i q hq]
          exact ⟨le_rfl, zero_le_one⟩
      · intro q hq
        rw [hγOn e m i _ (hForward e m q hq), (f e m).left_inv]
        rw [(hf e m).1]
        exact hq
    · intro e m q
      by_cases hq : q ∈ (f e m).target
      · have hp := hInverse e m q hq
        have hpull := hTransport e m ((f e m).symm q) hp
        rw [(f e m).right_inv hq] at hpull
        simp only [hγOn e m _ q hq]
        exact (hγBaseSum e (mode m) ((f e m).symm q).val).trans hpull.symm
      · have hα0 : α e m q.val = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hSupp => hq (hQTarget e m ((hα e m).1 hSupp)))
        rw [hα0]
        exact Finset.sum_eq_zero fun i _ => hγOff e m i q hq



end KnotHolonomy.ProofExecution20261113.OriginalASDActualEndWindowsUseOnlyThreeBaseCutoffs
