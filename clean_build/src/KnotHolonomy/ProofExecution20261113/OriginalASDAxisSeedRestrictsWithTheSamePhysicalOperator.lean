import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDAxisSeedRestrictsWithTheSamePhysicalOperator
universe u


private abbrev Coords := Model 4

private abbrev Flat (W : Set Coords) : Measure Coords := (volume : Measure Coords).restrict W

private abbrev Weighted (ρ : Coords → ℝ) (W : Set Coords) : Measure Coords :=
  (Flat W).withDensity fun z => ENNReal.ofReal (ρ z)

/-- The continuous linear restriction preserves the representative and contracts its L² norm. -/
private theorem restrict_lp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ η : Measure Coords} (h : η ≤ μ) :
    ∃ R : Lp A 2 μ →L[ℝ] Lp A 2 η,
      (∀ v : Lp A 2 μ, ‖R v‖ ≤ ‖v‖ ∧ (fun z : Coords => R v z) =ᵐ[η] fun z => v z) := by
  have hScaled : η ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using h
  let R : Lp A 2 μ →L[ℝ] Lp A 2 η := Lp.LpToLpOfMeasureLeSMul (by simp) hScaled
  have hNorm : ‖R‖ ≤ 1 := by
    simpa only [R, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := A) (p := 2) (by simp) hScaled)
  refine ⟨R, fun v => ⟨?_, Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hScaled v⟩⟩
  exact (R.le_opNorm v).trans (by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v)))

private theorem weighted_restriction {ρ : Coords → ℝ} {V W : Set Coords}
    (hW : MeasurableSet W) (hWV : W ⊆ V) :
    Weighted ρ W = (Weighted ρ V).restrict W := by
  simp only [Weighted, Flat, restrict_withDensity hW, Measure.restrict_restrict_of_subset hWV]

private theorem flat_ac_of_positive_density {ρ : Coords → ℝ} {W : Set Coords}
    (hW : MeasurableSet W) (hρ : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (Flat W))
    (hPos : ∀ z ∈ W, 0 < ρ z) : Flat W ≪ Weighted ρ W := by
  apply withDensity_absolutelyContinuous' hρ
  filter_upwards [ae_restrict_mem hW] with z hz
  exact (ENNReal.ofReal_pos.mpr (hPos z hz)).ne'

/-- Pairing against a test supported in the smaller window uses the identical larger integral. -/
private theorem restricted_pairing {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {μ₀ μ₁ : Measure Coords} {W : Set Coords} (hMeasure : μ₁ = μ₀.restrict W)
    {a b v : Coords → A} (hab : a =ᵐ[μ₁] b) (hv : tsupport v ⊆ W) :
    (∫ z : Coords, inner ℝ (a z) (v z) ∂μ₁) =
      ∫ z : Coords, inner ℝ (b z) (v z) ∂μ₀ := by
  calc
    _ = ∫ z : Coords, inner ℝ (b z) (v z) ∂μ₁ := by
      exact integral_congr_ae (hab.mono fun z hz => congrArg (fun a : A => inner ℝ a (v z)) hz)
    _ = _ := by
      rw [hMeasure]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hv hs)), inner_zero_right]

private theorem two_centered_closed_balls {x : Coords} {U B : Set Coords}
    (hU : U ∈ 𝓝 x) (hB : B ∈ 𝓝 (0 : Coords)) :
    ∃ R > (0 : ℝ), Metric.closedBall x R ⊆ U ∧ Metric.closedBall (0 : Coords) R ⊆ B := by
  obtain ⟨r, hr, hUr⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s, hs, hBs⟩ := Metric.mem_nhds_iff.mp hB
  let t := min r s
  have ht : 0 < t := lt_min hr hs
  have htr : t / 2 < r := (half_lt_self ht).trans_le (min_le_left _ _)
  have hts : t / 2 < s := (half_lt_self ht).trans_le (min_le_right _ _)
  exact ⟨t / 2, half_pos ht, (Metric.closedBall_subset_ball htr).trans hUr,
    (Metric.closedBall_subset_ball hts).trans hBs⟩


private theorem same_measured_seed_restriction
    {ad : Type} [NormedAddCommGroup ad] [InnerProductSpace ℝ ad]
    (rank : ℕ) (lith : ad ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin rank))
    {Off W H W' axis : Set Coords} (hSeed : IsOpen H) (hTiny : IsOpen W')
    (hSubSeed : W' ⊆ H) (hSubBig : W' ⊆ W)
    {ρ w : Coords → ℝ} (hρ : Continuous ρ) (hρpos : ∀ z, 0 < ρ z)
    (hw : ContDiffOn ℝ ∞ w W') (hwPos : ∀ z ∈ W', 0 < w z)
    (Pcover : (Coords → ad) → Coords → ad)
    (hOpSupp : ∀ v : Coords → ad, ContDiff ℝ ∞ v → tsupport (Pcover v) ⊆ tsupport v)
    (hInc : MeasurePreserving (Subtype.val : Off → Coords)
      ((((volume : Measure Coords).comap (Subtype.val : Off → Coords)).withDensity
        (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → Coords) ⁻¹' W'))
      (Weighted ρ W')) :
  let V := Coords
  let F := EuclideanSpace ℝ (Fin rank)
  let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
  let Test := fun (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (W : Set V) (v : V → A) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W
  let flat := Flat
  let phys := Weighted ρ
  let physShift := Weighted (fun z => ρ z * w z ^ 2)
  let offPhys := fun W : Set V => (((volume : Measure V).comap (Subtype.val : Off → V)).withDensity
    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W)
  let Weak := fun (W : Set V) (n : ℕ) (j : List (Fin 4) → Lp F 2 (flat W)) =>
    ∀ (word : List (Fin 4)) (i : Fin 4), word.length < n → ∀ v : V → F, Test F W v →
      (∫ x : V, inner ℝ (j (i :: word) x) (v x) ∂(flat W)) =
        -(∫ x : V, inner ℝ (j word x) (fderiv ℝ v x (dir i)) ∂(flat W))
  (flat W').AbsolutelyContinuous (phys W') ∧ (flat W').AbsolutelyContinuous (physShift W') ∧
  ∃ (rf : Lp ad 2 (flat W) →L[ℝ] Lp ad 2 (flat W'))
    (rp : Lp ad 2 (phys W) →L[ℝ] Lp ad 2 (phys W'))
    (rs : Lp ad 2 (physShift W) →L[ℝ] Lp ad 2 (physShift W'))
    (rj : Lp F 2 (flat H) →L[ℝ] Lp F 2 (flat W')),
    (∀ v, ‖rf v‖ ≤ ‖v‖ ∧ (fun z : V => rf v z) =ᵐ[flat W'] fun z => v z) ∧
    (∀ v, ‖rp v‖ ≤ ‖v‖ ∧ (fun z : V => rp v z) =ᵐ[phys W'] fun z => v z) ∧
    (∀ v, ‖rs v‖ ≤ ‖v‖ ∧ (fun z : V => rs v z) =ᵐ[physShift W'] fun z => v z) ∧
    (∀ v, ‖rj v‖ ≤ ‖v‖ ∧ (fun z : V => rj v z) =ᵐ[flat W'] fun z => v z) ∧
    (∀ (v : Lp ad 2 (phys W)) (a : Off → ad),
      (fun z : Off => v z.val) =ᵐ[offPhys W] a →
      (fun z : Off => rp v z.val) =ᵐ[offPhys W'] a) ∧
    ∀ (u g : Lp ad 2 (phys W)) (us gs : Lp ad 2 (physShift W))
      (du : Fin 4 → Lp ad 2 (flat W)) (J₂ : List (Fin 4) → Lp F 2 (flat H)),
      MemLp (fun z : V => u z) 2 (flat W) →
      ((fun z : V => us z) =ᵐ[flat W] fun z => u z) →
      ((fun z : V => gs z) =ᵐ[flat W] fun z => g z) →
      (∀ v : V → ad, Test ad W v →
        (∫ z : V, inner ℝ (us z) (Pcover v z) ∂(physShift W)) =
        ∫ z : V, inner ℝ (gs z) (v z) ∂(physShift W)) →
      (∀ (i : Fin 4) (v : V → ad), Test ad (W \ axis) v →
        (∫ z : V, inner ℝ (du i z) (v z) ∂(flat W)) =
          -(∫ z : V, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂(flat W))) →
      ((fun z : V => J₂ [] z) =ᵐ[flat H] fun z => lith (u z)) →
      (∀ i : Fin 4, (fun z : V => J₂ [i] z) =ᵐ[flat H] fun z => lith (du i z)) →
      Weak H 2 J₂ →
      MemLp (fun z : V => rp u z) 2 (flat W') ∧
      ((fun z : V => rs us z) =ᵐ[flat W'] fun z => rp u z) ∧
      ((fun z : V => rs gs z) =ᵐ[flat W'] fun z => rp g z) ∧
      (∀ v : V → ad, Test ad W' v →
        (∫ z : V, inner ℝ (rs us z) (Pcover v z) ∂(physShift W')) =
        ∫ z : V, inner ℝ (rs gs z) (v z) ∂(physShift W')) ∧
      (∀ (i : Fin 4) (v : V → ad), Test ad (W' \ axis) v →
        (∫ z : V, inner ℝ (rf (du i) z) (v z) ∂(flat W')) =
          -(∫ z : V, inner ℝ (rp u z) (fderiv ℝ v z (dir i)) ∂(flat W'))) ∧
      ((fun z : V => rj (J₂ []) z) =ᵐ[flat W'] fun z => lith (rp u z)) ∧
      (∀ i : Fin 4, (fun z : V => rj (J₂ [i]) z) =ᵐ[flat W'] fun z => lith (rf (du i) z)) ∧
      Weak W' 2 (fun word => rj (J₂ word)) ∧
      ‖rp u‖ ^ 2 + ‖rp g‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖g‖ ^ 2 := by
  intro V F dir Test flat phys physShift offPhys Weak
  have hRhoMeas : Measurable ρ := hρ.measurable
  have hPhysAC : flat W' ≪ phys W' :=
    flat_ac_of_positive_density hTiny.measurableSet hRhoMeas.ennreal_ofReal.aemeasurable (fun z _ => hρpos z)
  have hShiftMeas : AEMeasurable (fun z => ENNReal.ofReal (ρ z * (w z)^2)) (flat W') :=
    ((hρ.continuousOn.mul ((hw.pow 2).continuousOn)).aemeasurable
      hTiny.measurableSet).ennreal_ofReal
  have hShiftAC : flat W' ≪ physShift W' :=
    flat_ac_of_positive_density hTiny.measurableSet hShiftMeas
      (fun z hz => mul_pos (hρpos z) (pow_pos (hwPos z hz) _))
  refine ⟨hPhysAC, hShiftAC, ?_⟩


  have hFlatEq : flat W' = (flat W).restrict W' :=
    (Measure.restrict_restrict_of_subset hSubBig).symm
  have hPhysEq : phys W' = (phys W).restrict W' :=
    weighted_restriction hTiny.measurableSet hSubBig
  have hShiftEq : physShift W' = (physShift W).restrict W' :=
    weighted_restriction hTiny.measurableSet hSubBig
  have hFlatLe : flat W' ≤ flat W := hFlatEq.symm ▸ Measure.restrict_le_self
  have hPhysLe : phys W' ≤ phys W := hPhysEq.symm ▸ Measure.restrict_le_self
  have hShiftLe : physShift W' ≤ physShift W := hShiftEq.symm ▸ Measure.restrict_le_self
  have hSeedLe : flat W' ≤ flat H := Measure.restrict_mono hSubSeed le_rfl
  obtain ⟨rf, hRF⟩ := restrict_lp (A := ad) hFlatLe
  obtain ⟨rp, hRP⟩ := restrict_lp (A := ad) hPhysLe
  obtain ⟨rs, hRS⟩ := restrict_lp (A := ad) hShiftLe
  obtain ⟨rj, hRJNorm, hRJRead, hRJWeak, _⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      rank H W' hSeed hTiny hSubSeed
  refine ⟨rf, rp, rs, rj, hRF, hRP, hRS, fun v => ⟨hRJNorm v, hRJRead v⟩, ?_, ?_⟩
  · have hOffLe : offPhys W' ≤ offPhys W := Measure.restrict_mono (preimage_mono hSubBig) le_rfl
    intro v a hRead
    filter_upwards [hInc.quasiMeasurePreserving.ae (hRP v).2, ae_mono hOffLe hRead] with z hCut hSame
    exact hCut.trans hSame
  · intro u gSeed us gs du J₂ hu huShift hgShift hGreen hFirst hJZero hJFirst hJWeak
    have hRPU (v : Lp ad 2 (phys W)) : (fun z : V => rp v z) =ᵐ[flat W'] fun z => v z :=
      hPhysAC.ae_eq (hRP v).2
    have hRSU (v : Lp ad 2 (physShift W)) :
        (fun z : V => rs v z) =ᵐ[flat W'] fun z => v z := hShiftAC.ae_eq (hRS v).2
    have hMem : MemLp (fun z : V => rp u z) 2 (flat W') :=
      (memLp_congr_ae (hRPU u)).2 (hu.mono_measure hFlatLe)
    have hUShift : (fun z : V => rs us z) =ᵐ[flat W'] fun z => rp u z := by
      filter_upwards [hRSU us, ae_mono hFlatLe huShift, hRPU u] with z hCut hSame hPhys
      exact hCut.trans (hSame.trans hPhys.symm)
    have hGShift : (fun z : V => rs gs z) =ᵐ[flat W'] fun z => rp gSeed z := by
      filter_upwards [hRSU gs, ae_mono hFlatLe hgShift, hRPU gSeed] with z hCut hSame hPhys
      exact hCut.trans (hSame.trans hPhys.symm)
    have hGreenSmall (v : V → ad) (hv : Test ad W' v) :
        (∫ z : V, inner ℝ (rs us z) (Pcover v z) ∂(physShift W')) =
          ∫ z : V, inner ℝ (rs gs z) (v z) ∂(physShift W') := by
      have hSupport : tsupport (Pcover v) ⊆ W' := (hOpSupp v hv.1).trans hv.2.2
      calc
        _ = ∫ z : V, inner ℝ (us z) (Pcover v z) ∂(physShift W) :=
          restricted_pairing hShiftEq (hRS us).2 hSupport
        _ = ∫ z : V, inner ℝ (gs z) (v z) ∂(physShift W) :=
          hGreen v ⟨hv.1, hv.2.1, hv.2.2.trans hSubBig⟩
        _ = _ := (restricted_pairing hShiftEq (hRS gs).2 hv.2.2).symm
    have hFirstSmall (i : Fin 4) (v : V → ad) (hv : Test ad (W' \ axis) v) :
        (∫ z : V, inner ℝ (rf (du i) z) (v z) ∂(flat W')) =
          -(∫ z : V, inner ℝ (rp u z) (fderiv ℝ v z (dir i)) ∂(flat W')) := by
      have hSuppSmall : tsupport v ⊆ W' := hv.2.2.trans sdiff_subset
      have hSuppBig : tsupport v ⊆ W \ axis := by
        intro z hz
        exact ⟨hSubBig (hv.2.2 hz).1, (hv.2.2 hz).2⟩
      have hSuppDeriv : tsupport (fun z => fderiv ℝ v z (dir i)) ⊆ W' :=
        (tsupport_fderiv_apply_subset ℝ (dir i)).trans hSuppSmall
      calc
        _ = ∫ z : V, inner ℝ (du i z) (v z) ∂(flat W) :=
          restricted_pairing hFlatEq (hRF (du i)).2 hSuppSmall
        _ = -(∫ z : V, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂(flat W)) :=
          hFirst i v ⟨hv.1, hv.2.1, hSuppBig⟩
        _ = _ := congrArg Neg.neg (restricted_pairing hFlatEq (hRPU u) hSuppDeriv).symm
    have hJSmallZero : (fun z : V => rj (J₂ []) z) =ᵐ[flat W'] fun z => lith (rp u z) := by
      filter_upwards [hRJRead (J₂ []), ae_mono hSeedLe hJZero, hRPU u] with z hCut hSame hPhys
      exact hCut.trans (hSame.trans (congrArg lith hPhys.symm))
    have hJSmallFirst (i : Fin 4) :
        (fun z : V => rj (J₂ [i]) z) =ᵐ[flat W'] fun z => lith (rf (du i) z) := by
      filter_upwards [hRJRead (J₂ [i]), ae_mono hSeedLe (hJFirst i), (hRF (du i)).2] with z hCut hSame hFlat
      exact hCut.trans (hSame.trans (congrArg lith hFlat.symm))
    have hEnergy : ‖rp u‖ ^ 2 + ‖rp gSeed‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖gSeed‖ ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hRP u).1 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hRP gSeed).1 2)
    exact ⟨hMem, hUShift, hGShift, hGreenSmall, hFirstSmall, hJSmallZero, hJSmallFirst,
      hRJWeak 2 J₂ hJWeak, hEnergy⟩



private def expectedType : Prop :=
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
  let ad := ASDAdjoint.AdjointModel;
  0 < ν → S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let pc := fun z : ASDAdjoint.OffAxisSource (G := G) ν C.chart =>
      ASDAdjoint.coverPoint ν C.chart z;
    let EndA := ad →L[ℝ] ad;
    let V := Model 4;
    let M := Completion.Ambient disk;
    let Φ := ASDGeometry.uniformizingMap G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let vol := (volume : Measure V);
    let axis : Set V := {z | ASDGeometry.normalProjection z = 0};
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
    let Test := fun (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (W : Set V) (v : V → A) =>
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
    let lith := (stdOrthonormalBasis ℝ ad).repr;
    let flat := fun W : Set V => vol.restrict W;
    let phys := fun W : Set V => (flat W).withDensity (fun z => ENNReal.ofReal (ρ z));
    let offPhys := fun W : Set V => ((vol.comap (Subtype.val : Off → V)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
    let Weak := fun (W : Set V) (n : ℕ) (j : List (Fin 4) → Lp F 2 (flat W)) =>
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < n → ∀ v : V → F, Test F W v →
        (∫ x : V, inner ℝ (j (i :: word) x) (v x) ∂(flat W)) =
          -(∫ x : V, inner ℝ (j word x) (fderiv ℝ v x (dir i)) ∂(flat W));
    ∃ (w : V → ℝ) (gc : SmoothMetric (n := 4) V) (B : V → V →L[ℝ] ad →L[ℝ] ad),
      ContDiffOn ℝ ∞ w U ∧ (∀ x ∈ U, 0 < w x) ∧
      (∀ z : Off, w z.val = S.weight (pc z)) ∧
      (∀ (a : ℤ) x, x ∈ U → w (ASDAdjoint.deckCoordinates ν a x) = w x) ∧
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ u v : Model 4,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z u)
          (ASDAdjoint.coverTangent ν C.chart z v)) ∧
      let gram := fun x : Model 4 => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Matrix (Fin 4) (Fin 4) ℝ);
      let Γ := fun (i j k : Fin 4) (x : Model 4) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      let I := ContinuousLinearMap.id ℝ ad;
      let Bφ := fun (i : Fin 4) (x : Model 4) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let lower := fun (k : Fin 4) (x : Model 4) =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I) : EndA);
      let zero := fun x : Model 4 =>
        (-∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
          (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) -
            ∑ k : Fin 4, (Γ i j k x) • Bφ k x) : EndA);      ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) ∧
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) ∧ ContDiffOn ℝ ∞ zero U ∧
      let Pcover := fun (v : V → ad) (z : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4,
          ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z)) i j) •
            fderiv ℝ (fun x => fderiv ℝ v x (dir j)) z (dir i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ v z (dir i))) + zero z (v z);
      (∀ (T : ASDAdjoint.CovariantTensor E 0) (θ : V → ad),
        CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ θ U →
        (∀ z : Off, θ z.val = C.fiberIsometry z (T (pc z) 0)) →
        ∀ z : Off, Pcover θ z.val = C.fiberIsometry z (((S.weight (pc z))⁻¹) •
          scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0)) ∧
      x₀ ∈ U ∧ ASDGeometry.normalProjection x₀ = 0 ∧ Φ x₀ = Completion.surfaceMap disk s ∧
      ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
        let IsActual := fun (h : Gamma) (a : ℤ) =>
          (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν a x) ∧
          (∀ v : ad, h.val.2 v = C.isotropy a v);
        let act := fun (h : Gamma) (v : V → ad) x => h.val.2 (v (h.val.1.symm x));
        (∀ h : Gamma, ∃ a : ℤ, IsActual h a) ∧ (∀ a : ℤ, ∃ h : Gamma, IsActual h a) ∧
        (∀ h : Gamma, h.val.1 x₀ = x₀ ∧ MapsTo (h.val.1 : V → V) U U) ∧
        (∀ (z : Off) (h : Gamma), h.val.1 z.val = z.val → h = 1) ∧
        (∀ v : V → ad, ContDiff ℝ ∞ v → ContDiffOn ℝ ∞ (Pcover v) U ∧
          tsupport (Pcover v) ⊆ tsupport v ∧
          ∀ (h : Gamma) x, x ∈ U → Pcover (act h v) x = act h (Pcover v) x) ∧
        ∀ (e : Bool) (region : Bool → Set P) (readTime : Bool → P → ℝ) (q₀ : P) (Ω : Set M),
          IsOpen Ω → Completion.surfaceMap disk s ∈ Ω →
          (∀ q : P, q.val ∈ Ω → q ∈ region e ∧ readTime e q ∈ Ioo (23/16 : ℝ) (49/16)) →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          let O := ((Subtype.val : P → M) ⁻¹' Ω) ∩ ec.target;
          IsOpen O ∧ O ⊆ region e ∩ ec.target ∧
          (∀ q ∈ O, readTime e q ∈ Ioo (23/16 : ℝ) (49/16)) ∧
          ∃ R₀ > (0 : ℝ),
            Metric.closedBall x₀ R₀ ⊆ U ∧ Metric.closedBall (0 : V) R₀ ⊆ box ∧
            (Φ '' Metric.closedBall x₀ R₀) ⊆ Ω ∧
            ∀ (Rbig Rseed Rsmall : ℝ), 0 < Rsmall → Rsmall ≤ Rseed → Rseed ≤ Rbig → Rbig ≤ R₀ →
              let W := Metric.ball x₀ Rbig;
              let H := Metric.ball x₀ Rseed;
              let W' := Metric.ball x₀ Rsmall;
              let physShift := fun K : Set V => (flat K).withDensity (fun z => ENNReal.ofReal (ρ z * w z ^ 2));
              (∀ z : Off, z.val ∈ closure W → pc z ∈ O) ∧
              (∀ h : Gamma, MapsTo (h.val.1 : V → V) W W ∧ MapsTo (h.val.1 : V → V) W' W') ∧
              (flat W').AbsolutelyContinuous (phys W') ∧ (flat W').AbsolutelyContinuous (physShift W') ∧
              ∃ (rf : Lp ad 2 (flat W) →L[ℝ] Lp ad 2 (flat W'))
                (rp : Lp ad 2 (phys W) →L[ℝ] Lp ad 2 (phys W'))
                (rs : Lp ad 2 (physShift W) →L[ℝ] Lp ad 2 (physShift W'))
                (rj : Lp F 2 (flat H) →L[ℝ] Lp F 2 (flat W')),
                (∀ v, ‖rf v‖ ≤ ‖v‖ ∧ (fun z : V => rf v z) =ᵐ[flat W'] fun z => v z) ∧
                (∀ v, ‖rp v‖ ≤ ‖v‖ ∧ (fun z : V => rp v z) =ᵐ[phys W'] fun z => v z) ∧
                (∀ v, ‖rs v‖ ≤ ‖v‖ ∧ (fun z : V => rs v z) =ᵐ[physShift W'] fun z => v z) ∧
                (∀ v, ‖rj v‖ ≤ ‖v‖ ∧ (fun z : V => rj v z) =ᵐ[flat W'] fun z => v z) ∧
                (∀ (v : Lp ad 2 (phys W)) (a : Off → ad),
                  (fun z : Off => v z.val) =ᵐ[offPhys W] a →
                  (fun z : Off => rp v z.val) =ᵐ[offPhys W'] a) ∧
                ∀ (u g : Lp ad 2 (phys W)) (us gs : Lp ad 2 (physShift W))
                  (du : Fin 4 → Lp ad 2 (flat W)) (J₂ : List (Fin 4) → Lp F 2 (flat H)),
                  MemLp (fun z : V => u z) 2 (flat W) →
                  ((fun z : V => us z) =ᵐ[flat W] fun z => u z) →
                  ((fun z : V => gs z) =ᵐ[flat W] fun z => g z) →
                  (∀ v : V → ad, Test ad W v →
                    (∫ z : V, inner ℝ (us z) (Pcover v z) ∂(physShift W)) =
                    ∫ z : V, inner ℝ (gs z) (v z) ∂(physShift W)) →
                  (∀ (i : Fin 4) (v : V → ad), Test ad (W \ axis) v →
                    (∫ z : V, inner ℝ (du i z) (v z) ∂(flat W)) =
                      -(∫ z : V, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂(flat W))) →
                  ((fun z : V => J₂ [] z) =ᵐ[flat H] fun z => lith (u z)) →
                  (∀ i : Fin 4, (fun z : V => J₂ [i] z) =ᵐ[flat H] fun z => lith (du i z)) →
                  Weak H 2 J₂ →
                  MemLp (fun z : V => rp u z) 2 (flat W') ∧
                  ((fun z : V => rs us z) =ᵐ[flat W'] fun z => rp u z) ∧
                  ((fun z : V => rs gs z) =ᵐ[flat W'] fun z => rp g z) ∧
                  (∀ v : V → ad, Test ad W' v →
                    (∫ z : V, inner ℝ (rs us z) (Pcover v z) ∂(physShift W')) =
                    ∫ z : V, inner ℝ (rs gs z) (v z) ∂(physShift W')) ∧
                  (∀ (i : Fin 4) (v : V → ad), Test ad (W' \ axis) v →
                    (∫ z : V, inner ℝ (rf (du i) z) (v z) ∂(flat W')) =
                      -(∫ z : V, inner ℝ (rp u z) (fderiv ℝ v z (dir i)) ∂(flat W'))) ∧
                  ((fun z : V => rj (J₂ []) z) =ᵐ[flat W'] fun z => lith (rp u z)) ∧
                  (∀ i : Fin 4, (fun z : V => rj (J₂ [i]) z) =ᵐ[flat W'] fun z => lith (rf (du i) z)) ∧
                  Weak W' 2 (fun word => rj (J₂ word)) ∧
                  ‖rp u‖ ^ 2 + ‖rp g‖ ^ 2 ≤ ‖u‖ ^ 2 + ‖g‖ ^ 2


set_option linter.style.haveILetI false in
/-- The original axis operator and all seed representatives restrict to the same nested window. -/
theorem the_same_actual_axis_operator_and_seed_restrict_to_every_nested_physical_window : expectedType.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  intro E J g Aref Dref ad hν hGeom reducible hRegular s C U dir pc EndA V M Φ Off x₀ ρ vol axis box
    Test F lith flat phys offPhys Weak
  obtain ⟨_, hWeightSmooth, _, hWeights⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  obtain ⟨w, hw, hwRead, hwDeck, hwPos, _, _⟩ := hWeights s
  obtain ⟨gc, B, hB, hMetric, hFields⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hGeom hWeightSmooth s w hw hwPos hwRead
  refine ⟨w, gc, B, hw, hwPos, hwRead, hwDeck, hB, hMetric, ?_⟩
  intro gram Γ I Bφ lower zero
  obtain ⟨hGram, hPos, hLower, hZero, hNativeEq⟩ := hFields
  refine ⟨hGram, hPos, hLower, hZero, ?_⟩
  intro Pcover
  have hNative (T : ASDAdjoint.CovariantTensor E 0) (θ : V → ad)
      (hT : CovariantSobolev.SmoothTensor ad T) (hθ : ContDiffOn ℝ ∞ θ U)
      (hRead : ∀ z : Off, θ z.val = C.fiberIsometry z (T (pc z) 0)) (z : Off) :
      Pcover θ z.val = C.fiberIsometry z (((S.weight (pc z))⁻¹) •
        scalarNativeDeltaCore E J g Aref Dref (fun p => S.weight p • T p) (pc z) 0) :=
    (hNativeEq T θ hT hθ hRead z).symm
  obtain ⟨hx₀, hxAxis, hxImage, Gamma, iGamma, hFromDeck, hToDeck, hFixed, hFree, _⟩ :=
    OriginalASDAtlasChartHasItsActualFiniteDeckAndAxisCenter.same_original_axis_chart_has_its_actual_finite_free_punctured_deck
      S s
  letI : Fintype Gamma := iGamma
  have hDeckOperator :=
    OriginalASDWeightedReferenceLaplacianCommutesWithItsActualFullAxisDeck.the_actual_weighted_scalar_local_operator_is_deck_equivariant_at_every_point_of_the_cover
      S hGeom s Gamma (fun h => (hFixed h).2) hFromDeck hToDeck hFree gram lower zero
      hGram hPos hLower hZero hNative
  refine ⟨hNative, hx₀, hxAxis, hxImage, Gamma, iGamma, ?_⟩
  intro IsActual act
  refine ⟨hFromDeck, hToDeck, hFixed, hFree, hDeckOperator, ?_⟩

  have hU : IsOpen U := C.uniformizing_open
  have hOff : MeasurableSet Off := C.offAxis_open.measurableSet
  obtain ⟨hNormalCont, _, _, _, _⟩ :=
    OriginalASDNormalUniformizerIsTheSameOpenDeckQuotient.the_actual_radius_preserving_normal_uniformizer_is_the_same_open_integer_deck_quotient
      ν hν
  have hΦ : ContinuousOn Φ U :=
    C.chart.chart.continuousOn.comp hNormalCont.continuousOn (fun z hz => hz)
  have hBoxEq : box = ⋂ i : Fin 4, (fun z : V => z.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [box, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  have hBox : IsOpen box := by
    rw [hBoxEq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).continuous
  have hBoxZero : (0 : V) ∈ box := by
    intro i
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  obtain ⟨hρ, hρpos, _, hCone⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)

  intro e region readTime q₀ Ω hΩ hCenter hBand ec O
  have hOpenO : IsOpen O := (hΩ.preimage continuous_subtype_val).inter ec.open_target
  have hInO (q : P) (hq : q ∈ O) : q ∈ region e ∩ ec.target :=
    ⟨(hBand q hq.1).1, hq.2⟩
  refine ⟨hOpenO, hInO, fun q hq => (hBand q hq.1).2, ?_⟩
  have hAt : ContinuousAt Φ x₀ := (hΦ x₀ hx₀).continuousAt (hU.mem_nhds hx₀)
  have hImage : Φ x₀ = Completion.surfaceMap disk s := hxImage
  have hCenterAt : Φ x₀ ∈ Ω := by
    rw [hImage]
    exact hCenter
  have hNear : Φ ⁻¹' Ω ∈ 𝓝 x₀ := hAt.preimage_mem_nhds (hΩ.mem_nhds hCenterAt)
  obtain ⟨R₀, hR₀, hBoth, hRbox⟩ :=
    two_centered_closed_balls (inter_mem (hU.mem_nhds hx₀) hNear) (hBox.mem_nhds hBoxZero)
  have hR₀U : Metric.closedBall x₀ R₀ ⊆ U := hBoth.trans inter_subset_left
  have hR₀Ω : Φ '' Metric.closedBall x₀ R₀ ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBoth hx).2
  refine ⟨R₀, hR₀, hR₀U, hRbox, hR₀Ω, ?_⟩

  intro Rbig Rseed Rsmall hSmall hSH hHW hWR W H W' physShift
  have hBig : IsOpen W := Metric.isOpen_ball
  have hSeed : IsOpen H := Metric.isOpen_ball
  have hTiny : IsOpen W' := Metric.isOpen_ball
  have hSubSeed : W' ⊆ H := Metric.ball_subset_ball hSH
  have hSubBig : W' ⊆ W := Metric.ball_subset_ball (hSH.trans hHW)
  have hClW : closure W ⊆ Metric.closedBall x₀ R₀ :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_closedBall hWR)
  have hTinyU : W' ⊆ U := (hSubBig.trans (subset_closure.trans hClW)).trans hR₀U
  have hCoverInO (z : Off) (hz : z.val ∈ closure W) : pc z ∈ O := by
    have hzSource : ASDGeometry.normalUniformizingCoordinates ν z.val ∈ ec.source := by
      change z.val ∈ ASDGeometry.normalUniformizingCoordinates ν ⁻¹'
        (originalComplementAdaptedChart G C.chart q₀).source
      rw [original_adapted_chart_normal_cover_preimage]
      exact z.property
    have hEq : ec (ASDGeometry.normalUniformizingCoordinates ν z.val) = pc z :=
      Subtype.ext (original_complement_adapted_chart_value G C.chart q₀
        (ASDGeometry.normalUniformizingCoordinates ν z.val) hzSource)
    exact ⟨(hBoth (hClW hz)).2, hEq ▸ ec.map_source hzSource⟩
  have hDeckBall (h : Gamma) (r : ℝ) :
      MapsTo (h.val.1 : V → V) (Metric.ball x₀ r) (Metric.ball x₀ r) := by
    have hMap := h.val.1.isometry.mapsTo_ball x₀ r
    rw [(hFixed h).1] at hMap
    exact hMap

  have hTinyCompact : IsCompact (closure W') :=
    (isCompact_closedBall x₀ Rsmall).closure_of_subset Metric.ball_subset_closedBall
  have hOffSub : W' \ axis ⊆ Off := by
    intro z hz
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hTinyU hz.1, hz.2⟩
  obtain ⟨_, _, _, _, hMeasure⟩ :=
    hCone Gamma (fun h => by
      obtain ⟨a, ha, _⟩ := hFromDeck h
      exact ⟨a, ha⟩) W' hTiny hTinyCompact (fun h => hDeckBall h Rsmall)
  have hInc : MeasurePreserving (Subtype.val : Off → V) (offPhys W') (phys W') :=
    hMeasure Off hOff hOffSub
  refine ⟨hCoverInO, fun h => ⟨hDeckBall h _, hDeckBall h _⟩, ?_⟩
  exact same_measured_seed_restriction (Module.finrank ℝ ad) lith hSeed hTiny hSubSeed hSubBig
    hρ.continuous hρpos (hw.mono hTinyU) (fun z hz => hwPos z (hTinyU hz)) Pcover
    (fun v hv => (hDeckOperator v hv).2.1) hInc

end KnotHolonomy.ProofExecution20261113.OriginalASDAxisSeedRestrictsWithTheSamePhysicalOperator
