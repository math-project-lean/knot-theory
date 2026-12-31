import KnotHolonomy.ProofExecution20261113.OriginalASDShiftedAxisForcingAndConnectionGiveTheSameHighScalar
import KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndSameNativeScalarGainsItsFullOrderedHighWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceWorksAtItsArbitraryCenter
import KnotHolonomy.ProofExecution20261113.OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSingularChartSuppliesItsActualDifferenceAtEveryNestedRadius
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow

universe u

private abbrev Coords := Model 4

private abbrev Flat (W : Set Coords) : Measure Coords :=
  (volume : Measure Coords).restrict W

private abbrev direction (i : Fin 4) : Coords := EuclideanSpace.single i (1 : ℝ)

private abbrev Cover (ρ : Coords → ℝ) (Off W : Set Coords) : Measure Off :=
  (((volume : Measure Coords).comap (Subtype.val : Off → Coords)).withDensity
    (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W)

private abbrev OrderedWeak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Set Coords) (k : ℕ) (jet : List (Fin 4) → Lp F 2 (Flat W)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : Coords → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      (∫ z : Coords, inner ℝ (jet (i :: word) z) (v z) ∂Flat W) =
        -(∫ z : Coords, inner ℝ (jet word z) (fderiv ℝ v z (direction i)) ∂Flat W)

/-- Select the fixed tensor coordinates with one chosen ordered tangent tuple. -/
private def directionRead {ι ι' : Type} [Fintype ι] [Fintype ι'] (pick : ι' → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι' :=
  ({ toFun := fun v => WithLp.toLp 2 fun i => v.ofLp (pick i)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι').toContinuousLinearMap

/-- A constant coordinate projection preserves the ordered weak test for every slot. -/
private theorem projected_ordered_weak {A F : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : A →L[ℝ] F) {W : Set Coords} {k : ℕ} (jet : List (Fin 4) → Lp A 2 (Flat W))
    (hJet : OrderedWeak W k jet) :
    OrderedWeak W k (fun word => L.compLpL 2 (Flat W) (jet word)) := by
  intro word i hword v hv hComp hSupp
  let test : Coords → A := L.adjoint ∘ v
  have hTest : ContDiff ℝ ∞ test := L.adjoint.contDiff.comp hv
  have hTestComp : HasCompactSupport test := hComp.comp_left L.adjoint.map_zero
  have hTestSupp : tsupport test ⊆ W := (tsupport_comp_subset L.adjoint.map_zero v).trans hSupp
  have hDeriv (z : Coords) : fderiv ℝ test z (direction i) = L.adjoint (fderiv ℝ v z (direction i)) :=
    DFunLike.congr_fun ((L.adjoint.hasFDerivAt.comp z
      (hv.differentiable (by simp) z).hasFDerivAt).fderiv) _
  have pair (j : List (Fin 4)) (q : Coords → F) :
      (∫ z : Coords, inner ℝ ((L.compLpL 2 (Flat W) (jet j)) z) (q z) ∂Flat W) =
        ∫ z : Coords, inner ℝ (jet j z) (L.adjoint (q z)) ∂Flat W := by
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L (jet j)] with z hz
    rw [hz, L.adjoint_inner_right]
  rw [pair, pair]
  simp only [← hDeriv]
  exact hJet word i hword test hTest hTestComp hTestSupp

/-- AE reads in the actual punctured density agree with AE reads on the full flat ball. -/
private theorem same_axis_ae {ρ : Coords → ℝ} (hρ : Measurable ρ) (hρpos : ∀ x, 0 < ρ x)
    {Off W : Set Coords} (hOff : MeasurableSet Off) (hW : MeasurableSet W)
    (hConull : ∀ᵐ z ∂Flat W, z ∈ Off) :
    Measure.QuasiMeasurePreserving (Subtype.val : Off → Coords) (Cover ρ Off W) (Flat W) ∧
    ∀ p : Coords → Prop, (∀ᵐ z : Off ∂Cover ρ Off W, p z.val) ↔ ∀ᵐ z ∂Flat W, p z := by
  let inc : Off → Coords := Subtype.val
  let ν := (Flat W).comap inc
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff
  have hPush : MeasurePreserving inc ν (Flat W) := by
    refine ⟨hEmb.measurable, ?_⟩
    change Measure.map (Subtype.val : Off → Coords) ((Flat W).comap Subtype.val) = Flat W
    rw [map_comap_subtype_coe hOff, Measure.restrict_eq_self_of_ae_mem hConull]
  have hDensity : Cover ρ Off W = ν.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    dsimp only [Cover, ν, Flat]
    rw [restrict_withDensity (hW.preimage hEmb.measurable), ← hEmb.comap_restrict]
  have hToFlat : Cover ρ Off W ≪ ν := hDensity.symm ▸ withDensity_absolutelyContinuous _ _
  have hFromFlat : ν ≪ Cover ρ Off W := by
    rw [hDensity]
    apply withDensity_absolutelyContinuous' ((hρ.comp hEmb.measurable).ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρpos z.val)).ne'
  refine ⟨hPush.quasiMeasurePreserving.mono_left hToFlat, fun p => ?_⟩
  have hAE : (∀ᵐ z : Off ∂ν, p z.val) ↔ ∀ᵐ z ∂Flat W, p z := by
    rw [← hPush.map_eq]
    exact hEmb.ae_map_iff.symm
  exact ⟨fun hp => hAE.mp (hFromFlat.ae_le hp), fun hp => hToFlat.ae_le (hAE.mpr hp)⟩

/-- The two measured restrictions carry the original almost-everywhere equality through the shift. -/
private theorem shifted_ae {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    {m : Measure A} {μ T : Measure P} {pc : A → P} {push f : P → P}
    {W : Set A} {O : Set P} (hW : MeasurableSet W) (hO : MeasurableSet O)
    (hPC : MeasurePreserving pc m μ) (hMap : MapsTo pc W O)
    (hPush : MeasurePreserving push (μ.restrict O) T) (hEq : EqOn push f O)
    {p : P → Prop} (hp : ∀ᵐ q ∂T, p q) : ∀ᵐ z ∂m.restrict W, p (f (pc z)) := by
  have hPCLe : Measure.map pc (m.restrict W) ≤ μ.restrict O := by
    rw [← (hPC.restrict_preimage hO).map_eq]
    exact Measure.map_mono (Measure.restrict_mono_set _ hMap) hPC.measurable
  have hShift : Measure.QuasiMeasurePreserving (push ∘ pc) (m.restrict W) T := by
    refine ⟨hPush.measurable.comp hPC.measurable, ?_⟩
    rw [← Measure.map_map hPush.measurable hPC.measurable, ← hPush.map_eq]
    exact (Measure.map_mono hPCLe hPush.measurable).absolutelyContinuous
  filter_upwards [hShift.ae hp, ae_restrict_mem hW] with z hz hzW
  simpa only [Function.comp_apply, hEq (hMap hzW)] using hz

/-- The projection's norm and the shifted forcing bound are fixed before the individual solution. -/
private theorem projected_energy {A F : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Coords} (L : Lp A 2 μ →L[ℝ] Lp F 2 μ) (x : Lp A 2 μ)
    {D M : ℝ} (h : ‖x‖ ^ 2 ≤ D * M) : ‖L x‖ ^ 2 ≤ (‖L‖ ^ 2 * D) * M := by
  calc
    ‖L x‖ ^ 2 ≤ (‖L‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2
    _ = ‖L‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private theorem unweight_scalar_smul {F : Type*} [AddCommMonoid F] [Module ℝ F]
    {c : ℝ} (hc : c ≠ 0) {a b : F} (h : a = c • b) : b = c⁻¹ • a := by
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

set_option linter.style.haveILetI false in
private theorem fiber_read_surjective {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : ℕ} (b : Module.Basis (Fin r) ℝ A) (read : A →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r)) :
    Function.Surjective read := by
  letI := b.finiteDimensional_of_finite
  have hDim : Module.finrank ℝ A = Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin r) ℝ).toBasis]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := read.toLinearMap) hDim).mp read.injective

set_option linter.style.haveILetI false in
/-- At rank zero the actual metric readout is onto, since the tangent tuple is empty. -/
private theorem original_zero_readout_surjective
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (E.Fiber q) :=
      fun q => FramedSU2Bundle.normedFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => FramedSU2Bundle.hermitianFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (E.Fiber q) :=
      fun q => FramedSU2Bundle.realNormedFiber E q;
    letI : ∀ q : ASDGeometry.Complement G, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => FramedSU2Bundle.scalarTower E q;
    letI : ∀ q : ASDGeometry.Complement G, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q;
    letI : ∀ q : ASDGeometry.Complement G, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q;
    letI : ∀ q : ASDGeometry.Complement G, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : ASDGeometry.Complement G, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : ∀ q : ASDGeometry.Complement G, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)));
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G),
      Function.Surjective (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
        ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  let P := ASDGeometry.Complement G
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q z
  let b : Module.Basis (Fin ASDDomains.coefficientDimension) ℝ (ASDAdjoint.Fiber E q) :=
    ASDDomains.coefficientBasis.map
      (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q).symm.toLinearEquiv
  let read := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  let emptyWord : Fin 0 → Fin 4 := fun t => Fin.elim0 t
  let z0 : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) :=
    WithLp.toLp 2 (fun i => z.ofLp (emptyWord, i))
  obtain ⟨v, hv⟩ := fiber_read_surjective b read z0
  refine ⟨ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) q) v, ?_⟩
  apply PiLp.ext
  intro i
  have hCoord := congrArg (fun v : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => v.ofLp i.2) hv
  have hIdx : (emptyWord, i.2) = i := Prod.ext (Subsingleton.elim _ _) rfl
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis q v i.2 = z.ofLp (emptyWord, i.2) at hCoord
  change CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis q v i.2 = z.ofLp i
  exact hCoord.trans (congrArg (fun j => z.ofLp j) hIdx)

private abbrev weightedMeasure (ρ : Coords → ℝ) (O : Set Coords) : Measure Coords :=
  (Flat O).withDensity fun z => ENNReal.ofReal (ρ z)

/-- Restriction of the same functions defines a contractive map between the two L² spaces. -/
private theorem l2_restriction {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ ν : Measure Coords} (h : ν ≤ μ) :
    ∃ R : Lp A 2 μ →L[ℝ] Lp A 2 ν,
      (∀ v : Lp A 2 μ, (fun z => R v z) =ᵐ[ν] fun z => v z) ∧
      (∀ v : Lp A 2 μ, ‖R v‖ ≤ ‖v‖) := by
  have hScaled : ν ≤ (1 : ℝ≥0∞) • μ := by simpa only [one_smul] using h
  let R : Lp A 2 μ →L[ℝ] Lp A 2 ν := Lp.LpToLpOfMeasureLeSMul (by simp) hScaled
  have hNorm : ‖R‖ ≤ 1 := by
    simpa only [R, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := A) (p := 2) (by simp) hScaled)
  refine ⟨R, fun v => Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hScaled v, fun v => ?_⟩
  exact (R.le_opNorm v).trans (by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hNorm (norm_nonneg v)))

/-- The smaller physical L² measure is a restriction of the original measure. -/
private theorem weighted_measure_le {ρ : Coords → ℝ} {O P : Set Coords}
    (hO : MeasurableSet O) (hOP : O ⊆ P) : weightedMeasure ρ O ≤ weightedMeasure ρ P := by
  have hEq : weightedMeasure ρ O = (weightedMeasure ρ P).restrict O := by
    simp only [weightedMeasure, Flat, restrict_withDensity hO,
      Measure.restrict_restrict_of_subset hOP]
  rw [hEq]
  exact Measure.restrict_le_self

private theorem flat_absolutelyContinuous_weighted {ρ : Coords → ℝ} (hρ : Measurable ρ)
    (hρPos : ∀ z, 0 < ρ z) (O : Set Coords) : Flat O ≪ weightedMeasure ρ O := by
  apply withDensity_absolutelyContinuous' hρ.ennreal_ofReal.aemeasurable
  exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρPos z)).ne'

/-- A test supported in the smaller set pairs against the same integral in either flat measure. -/
private theorem restrict_pairing {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {O P : Set Coords} (hOP : O ⊆ P) {f g v : Coords → A}
    (hfg : f =ᵐ[Flat O] g) (hv : tsupport v ⊆ O) :
    (∫ z : Coords, inner ℝ (f z) (v z) ∂Flat O) =
      ∫ z : Coords, inner ℝ (g z) (v z) ∂Flat P := by
  calc
    _ = ∫ z : Coords, inner ℝ (g z) (v z) ∂Flat O := by
      exact integral_congr_ae (hfg.mono fun z hz => congrArg (fun w => inner ℝ w (v z)) hz)
    _ = _ := by
      have hEq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := Flat P)
        (s := O) (f := fun z => inner ℝ (g z) (v z)) fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hv h)), inner_zero_right]
      rw [Flat, Measure.restrict_restrict_of_subset hOP] at hEq
      exact hEq

/-- Both the original first derivative representative and its punctured integration by parts
survive restriction to the smaller ball, with the same first-read energy constant. -/
private theorem restrict_first_read {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {ρ : Coords → ℝ} {Off O P Axis : Set Coords} (hOP : O ⊆ P)
    (hInc : Measure.QuasiMeasurePreserving (Subtype.val : Off → Coords)
      (Cover ρ Off O) (Flat O))
    {μ ν : Measure Coords} (u : Lp A 2 μ) (uSmall : Lp A 2 ν)
    (hSame : (fun z => uSmall z) =ᵐ[Flat O] fun z => u z)
    (hNorm : ‖uSmall‖ ≤ ‖u‖) (hMem : MemLp (fun z => u z) 2 (Flat P))
    (du : Fin 4 → Lp A 2 (Flat P))
    (dir : Fin 4 → Coords) (first : Fin 4 → Off → A) (connection : Fin 4 → Coords → A → A)
    (hRead : ∀ i, (fun z : Off => du i z.val) =ᵐ[Cover ρ Off P]
      fun z => first i z - connection i z.val (u z.val))
    (hIBP : ∀ i (v : Coords → A), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ P \ Axis →
      (∫ z : Coords, inner ℝ (du i z) (v z) ∂Flat P) =
        -(∫ z : Coords, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂Flat P))
    {M : ℝ} (hEnergy : ‖u‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ M) :
    MemLp (fun z => uSmall z) 2 (Flat O) ∧
    ∃ duSmall : Fin 4 → Lp A 2 (Flat O),
      (∀ i, (fun z : Off => duSmall i z.val) =ᵐ[Cover ρ Off O]
        fun z => first i z - connection i z.val (uSmall z.val)) ∧
      (∀ i (v : Coords → A), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O \ Axis →
        (∫ z : Coords, inner ℝ (duSmall i z) (v z) ∂Flat O) =
          -(∫ z : Coords, inner ℝ (uSmall z) (fderiv ℝ v z (dir i)) ∂Flat O)) ∧
      ‖uSmall‖ ^ 2 + (∑ i : Fin 4, ‖duSmall i‖ ^ 2) ≤ M := by
  have hFlatLe : Flat O ≤ Flat P := Measure.restrict_mono hOP le_rfl
  have hCoverLe : Cover ρ Off O ≤ Cover ρ Off P :=
    Measure.restrict_mono (preimage_mono hOP) le_rfl
  obtain ⟨cut, hCut, hCutNorm⟩ := l2_restriction (A := A) hFlatLe
  refine ⟨(memLp_congr_ae hSame).2 (MemLp.mono_measure hFlatLe hMem), fun i => cut (du i), ?_, ?_, ?_⟩
  · intro i
    filter_upwards [hInc.ae (hCut (du i)), ae_mono hCoverLe (hRead i), hInc.ae hSame] with z hDz hRz hUz
    exact hDz.trans (hRz.trans (congrArg (fun a => first i z - connection i z.val a) hUz.symm))
  · intro i v hSmooth hCompact hSupp
    have hSuppO : tsupport v ⊆ O := hSupp.trans sdiff_subset
    have hSuppP : tsupport v ⊆ P \ Axis := fun z hz => ⟨hOP (hSupp hz).1, (hSupp hz).2⟩
    have hDerivSupp : tsupport (fun z => fderiv ℝ v z (dir i)) ⊆ O :=
      (tsupport_fderiv_apply_subset ℝ (dir i)).trans hSuppO
    calc
      _ = ∫ z : Coords, inner ℝ (du i z) (v z) ∂Flat P := restrict_pairing hOP (hCut (du i)) hSuppO
      _ = -(∫ z : Coords, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂Flat P) :=
        hIBP i v hSmooth hCompact hSuppP
      _ = _ := congrArg Neg.neg (restrict_pairing hOP hSame hDerivSupp).symm
  · exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hCutNorm (du i)) 2)).trans hEnergy

private abbrev Word := List (Fin 4)

private theorem restrict_ordered_slots (r : ℕ) {O P : Set Coords}
    (hO : IsOpen O) (hP : IsOpen P) (hSub : P ⊆ O)
    (k : ℕ) (w : Word → Lp (EuclideanSpace ℝ (Fin r)) 2 (Flat O))
    (hw : OrderedWeak O k w) :
    ∃ v : Word → Lp (EuclideanSpace ℝ (Fin r)) 2 (Flat P),
      OrderedWeak P k v ∧
        (∀ word, (fun z : Coords => v word z) =ᵐ[Flat P] fun z => w word z) ∧
        (∀ word, ‖v word‖ ≤ ‖w word‖) := by
  obtain ⟨R, hNorm, hRead, hWeak, _⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      r O P hO hP hSub
  have hIn (word : Word) (i : Fin 4) (hi : word.length < k)
      (ψ : Coords → EuclideanSpace ℝ (Fin r))
      (ht : ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O) :=
    hw word i hi ψ ht.1 ht.2.1 ht.2.2
  have hOut := hWeak k w hIn
  exact ⟨fun word => R (w word),
    fun word i hi ψ hψ hc ht => hOut word i hi ψ ⟨hψ, hc, ht⟩,
    fun word => hRead (w word), fun word => hNorm (w word)⟩

private theorem ordered_subtract {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {O : Set Coords} {k : ℕ} {a b : Word → Lp F 2 (Flat O)}
    (ha : OrderedWeak O k a) (hb : OrderedWeak O k b) :
    OrderedWeak O k (fun word => a word - b word) := by
  intro word i hw ψ hs hc ht
  let μ := Flat O
  let dψ : Coords → F := fun z => fderiv ℝ ψ z (EuclideanSpace.single i (1 : ℝ))
  have hψ : MemLp ψ 2 μ := hs.continuous.memLp_of_hasCompactSupport hc
  have hdSmooth : ContDiff ℝ ∞ dψ :=
    (hs.fderiv_right (by simp)).clm_apply contDiff_const
  have hdψ : MemLp dψ 2 μ :=
    hdSmooth.continuous.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  have subPair (A B : Lp F 2 μ) (v : Coords → F) (hv : MemLp v 2 μ) :
      (∫ z, inner ℝ ((A - B) z) (v z) ∂μ) =
        (∫ z, inner ℝ (A z) (v z) ∂μ) - ∫ z, inner ℝ (B z) (v z) ∂μ := by
    have hp (C : Lp F 2 μ) : Integrable (fun z => inner ℝ (C z) (v z)) μ :=
      (L2.integrable_inner (𝕜 := ℝ) C (hv.toLp v)).congr
        (hv.coeFn_toLp.mono fun z hz => congrArg (inner ℝ (C z)) hz)
    rw [← integral_sub (hp A) (hp B)]
    exact integral_congr_ae ((Lp.coeFn_sub A B).mono fun z hz => by
      simp only [hz, Pi.sub_apply, inner_sub_left])
  change (∫ z, inner ℝ ((a (i :: word) - b (i :: word)) z) (ψ z) ∂μ) =
    -(∫ z, inner ℝ ((a word - b word) z) (dψ z) ∂μ)
  rw [subPair _ _ ψ hψ, subPair _ _ dψ hdψ, ha word i hw ψ hs hc ht, hb word i hw ψ hs hc ht]
  ring

private theorem flat_ball_absolutelyContinuous {U : Set Coords} {x₀ : Coords} {r : ℝ} (hSub : Metric.ball x₀ r ⊆ U)
    {ρ : Coords → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρpos : ∀ z, 0 < ρ z) :
    Flat (Metric.ball x₀ r) ≪ (Flat U).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
  have hAEMeas : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) (Flat U) :=
    hρ.continuous.measurable.ennreal_ofReal.aemeasurable
  have hUAC : Flat U ≪ (Flat U).withDensity (fun z => ENNReal.ofReal (ρ z)) := by
    apply withDensity_absolutelyContinuous' hAEMeas
    exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρpos z)).ne'
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hSub le_rfl)).trans hUAC

private theorem subtract_same_zero_slot {A F : Type}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {flat phys : Measure Coords} (hAC : flat ≪ phys)
    (lith : A ≃ₗᵢ[ℝ] F) (y p f : Lp A 2 phys) (hEq : y - p = f)
    (a b : Lp F 2 flat)
    (ha : (fun z : Coords => a z) =ᵐ[flat] fun z => lith (y z))
    (hb : (fun z : Coords => b z) =ᵐ[flat] fun z => lith (p z)) :
    (fun z : Coords => (a - b) z) =ᵐ[flat] fun z => lith (f z) := by
  have hf : (fun z : Coords => f z) =ᵐ[flat] fun z => y z - p z := by
    rw [← hEq]
    exact hAC.ae_eq (Lp.coeFn_sub y p)
  filter_upwards [Lp.coeFn_sub a b, ha, hb, hf] with z hz hay hbp hfp
  rw [hz, Pi.sub_apply, hay, hbp, hfp, map_sub]

private def wordCount (k : ℕ) : ℝ :=
  ∑ j : Fin (k+1), ∑ _ : Fin j.val → Fin 4, (1 : ℝ)

private theorem wordCount_nonneg (k : ℕ) : 0 ≤ wordCount k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one

private theorem mass_le {F : Type} [NormedAddCommGroup F] {μ : Measure Coords}
    (k : ℕ) (v : Word → Lp F 2 μ) (C : ℝ)
    (h : ∀ word, word.length ≤ k → ‖v word‖ ≤ C) :
    (∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖) ≤ wordCount k * C := by
  unfold wordCount
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => by
    rw [one_mul]
    exact h _ (by simpa using Nat.lt_succ_iff.mp j.isLt)

private theorem norm_le_sqrt_of_sq_le {a energy : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ energy) (h : a ^ 2 ≤ energy) :
    a ≤ Real.sqrt energy := by
  apply (sq_le_sq₀ ha (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt he]


/-- Restricting each native connection slot never increases the total squared jet norm. -/
private theorem restricted_jet_energy {P : Type*} [MeasurableSpace P]
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] {μ : Measure P} (T : Set P)
    (v : PiLp 2 (fun j => Lp (F j) 2 μ)) :
    (∑ j, ∫ q in T, ‖v.ofLp j q‖ ^ 2 ∂μ) ≤ ‖v‖ ^ 2 := by
  have hNorm (j : ι) : ‖v.ofLp j‖ ^ 2 = ∫ q, ‖v.ofLp j q‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro j _
  rw [hNorm]
  have hmem := Lp.memLp (v.ofLp j)
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)




private abbrev Ad := ASDAdjoint.AdjointModel

private abbrev End := Ad →L[ℝ] Ad

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

private abbrev δ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Coords → F) (i : Fin 4) (x : Coords) : F :=
  fderiv ℝ v x (direction i)

private abbrev Test {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (W : Set Coords) (v : Coords → A) :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W

/-- An inverse weight smooth on the chart multiplies a compact test without enlarging its support. -/
private theorem scale_test {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W : Set Coords} (hW : IsOpen W)
    {a : Coords → ℝ} (ha : ContDiffOn ℝ ∞ a W)
    {v : Coords → A} (hv : Test W v) : Test W (fun x => a x • v x) := by
  have hSupp : Function.support (fun x => a x • v x) ⊆ Function.support v :=
    fun _ hx hz => hx (smul_eq_zero_of_right _ hz)
  refine ⟨?_, hv.2.1.mono hSupp, (closure_mono hSupp).trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ W
  · exact ((ha.smul hv.1.contDiffOn) x hx).contDiffAt (hW.mem_nhds hx)
  · apply (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun hxV => hx (hv.2.2 hxV))] with y hy
    exact smul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hy)

private def local_operator (c : Fin 4 → Fin 4 → Coords → ℝ)
    (lower : Fin 4 → Coords → End) (zero : Coords → End) (v : Coords → Ad) (x : Coords) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, c i j x • δ (δ v j) i x) +
    (∑ i : Fin 4, lower i x (δ v i x)) + zero x (v x)

private theorem inverse_test_cancels {w : Coords → ℝ} {x : Coords} (hx : 0 < w x) :
    (w x)^2 * ((w x)⁻¹)^2 = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ hx.ne', one_pow]

/-- The physical density is converted using the very same pair of coefficient functions. -/
private theorem shifted_primal_to_reciprocal {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {W : Set Coords} (hW : IsOpen W)
    {ρ w : Coords → ℝ} (hρ : Measurable ρ) (hρpos : ∀ x, 0 < ρ x)
    (hw : ContDiffOn ℝ ∞ w W) (hwpos : ∀ x ∈ W, 0 < w x)
    {P : (Coords → A) → Coords → A}
    {uP fP uS fS : Coords → A}
    (hu : uS =ᵐ[Flat W] uP) (hf : fS =ᵐ[Flat W] fP)
    (hPrimal : ∀ v : Coords → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      (∫ x, inner ℝ (uS x) (P v x) ∂ weightedMeasure (fun x => ρ x * (w x)^2) W) =
        ∫ x, inner ℝ (fS x) (v x) ∂ weightedMeasure (fun x => ρ x * (w x)^2) W)
    (v : Coords → A) (hv : Test W v) :
    (∫ x, inner ℝ (uP x) ((w x)^2 • P (fun y => ((w y)⁻¹)^2 • v y) x) ∂ weightedMeasure ρ W) =
      ∫ x, inner ℝ (fP x) (v x) ∂ weightedMeasure ρ W := by
  let phys := weightedMeasure ρ W
  let physShift := weightedMeasure (fun x => ρ x * (w x)^2) W
  let r := fun x : Coords => ENNReal.ofReal (ρ x)
  let q := fun x : Coords => ENNReal.ofReal ((w x)^2)
  have hrM : AEMeasurable r (Flat W) := hρ.ennreal_ofReal.aemeasurable
  have hqM : AEMeasurable q (Flat W) :=
    ((hw.pow 2).continuousOn.aemeasurable hW.measurableSet).ennreal_ofReal
  have hPF : phys ≪ Flat W := withDensity_absolutelyContinuous _ _
  have hqP : AEMeasurable q phys := hqM.mono_ac hPF
  have hEq : physShift = phys.withDensity q := by
    change (Flat W).withDensity (fun x => ENNReal.ofReal (ρ x * (w x)^2)) = _
    have hfun : (fun x => ENNReal.ofReal (ρ x * (w x)^2)) = r * q :=
      funext fun x => ENNReal.ofReal_mul (hρpos x).le
    rw [hfun]
    exact withDensity_mul₀ hrM hqM
  have hSP : physShift ≪ Flat W := withDensity_absolutelyContinuous _ _
  let vInv : Coords → A := fun x => ((w x)⁻¹)^2 • v x
  have hvInv : Test W vInv := scale_test hW ((hw.inv (fun x hx => (hwpos x hx).ne')).pow 2) hv
  have hWPhys : ∀ᵐ x ∂phys, x ∈ W := hPF.ae_le (ae_restrict_mem hW.measurableSet)
  have finite : ∀ᵐ x ∂phys, q x < ⊤ := Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have transport (a b g : Coords → A) (hab : a =ᵐ[Flat W] b) :
      (∫ x, inner ℝ (a x) (g x) ∂physShift) =
        ∫ x, inner ℝ (b x) ((w x)^2 • g x) ∂phys := by
    calc
      _ = ∫ x, inner ℝ (b x) (g x) ∂physShift :=
        integral_congr_ae ((hSP.ae_eq hab).mono fun x hx => congrArg (fun a : A => inner ℝ a (g x)) hx)
      _ = ∫ x, (q x).toReal • inner ℝ (b x) (g x) ∂phys := by
        rw [hEq, integral_withDensity_eq_integral_toReal_smul₀ hqP finite]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [real_inner_smul_right, show (q x).toReal = (w x)^2 from ENNReal.toReal_ofReal (sq_nonneg _)]
        rfl
  calc
    _ = ∫ x, inner ℝ (uS x) (P vInv x) ∂physShift := (transport uS uP _ hu).symm
    _ = ∫ x, inner ℝ (fS x) (vInv x) ∂physShift := hPrimal vInv hvInv.1 hvInv.2.1 hvInv.2.2
    _ = ∫ x, inner ℝ (fP x) ((w x)^2 • vInv x) ∂phys := transport fS fP _ hf
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hWPhys] with x hx
      rw [show (w x)^2 • vInv x = v x by
        dsimp only [vInv]
        rw [smul_smul, inverse_test_cancels (hwpos x hx), one_smul]]

/-- Each coordinate derivative of a smooth field on an open chart is smooth on that chart. -/
private theorem directional_smooth_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Set Coords} (hW : IsOpen W) {v : Coords → F} (hv : ContDiffOn ℝ ∞ v W) (i : Fin 4) :
    ContDiffOn ℝ ∞ (δ v i) W :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hW).1 hv).2.clm_apply contDiffOn_const

private theorem directional_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : Coords → ℝ} {v : Coords → F} {x : Coords}
    (ha : DifferentiableAt ℝ a x) (hv : DifferentiableAt ℝ v x) (i : Fin 4) :
    δ (fun y => a y • v y) i x = a x • δ v i x + δ a i x • v x := by
  dsimp only [δ]
  rw [fderiv_fun_smul ha hv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]

private theorem directional_differentiable_at {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set Coords} (hW : IsOpen W)
    {v : Coords → F} (hv : ContDiffOn ℝ ∞ v W) {x : Coords} (hx : x ∈ W) :
    DifferentiableAt ℝ v x :=
  ((hv x hx).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)

/-- The mixed second derivative retains both first-order cross terms. -/
private theorem second_directional_smul {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {W : Set Coords} (hW : IsOpen W)
    {a : Coords → ℝ} (ha : ContDiffOn ℝ ∞ a W) {v : Coords → A}
    (hv : ContDiffOn ℝ ∞ v W) {x : Coords} (hx : x ∈ W) (i j : Fin 4) :
    δ (δ (fun y => a y • v y) j) i x =
      a x • δ (δ v j) i x + δ a i x • δ v j x + δ a j x • δ v i x + δ (δ a j) i x • v x := by
  let p : Coords → A := fun y => a y • δ v j y
  let q : Coords → A := fun y => δ a j y • v y
  have hNear : (δ (fun y => a y • v y) j) =ᶠ[𝓝 x] (fun y => p y + q y) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact directional_smul (directional_differentiable_at hW ha hy)
      (directional_differentiable_at hW hv hy) j
  have hAt : δ (δ (fun y => a y • v y) j) i x = δ (fun y => p y + q y) i x :=
    congrArg (fun D : Coords →L[ℝ] A => D (direction i)) hNear.fderiv_eq
  have ha' := directional_smooth_on hW ha j
  have hv' := directional_smooth_on hW hv j
  have hp : ContDiffOn ℝ ∞ p W := ha.smul hv'
  have hq : ContDiffOn ℝ ∞ q W := ha'.smul hv
  have hSum : δ (fun y => p y + q y) i x = δ p i x + δ q i x :=
    congrArg (fun D : Coords →L[ℝ] A => D (direction i))
      (fderiv_fun_add (directional_differentiable_at hW hp hx) (directional_differentiable_at hW hq hx))
  have hpDeriv : δ p i x = a x • δ (δ v j) i x + δ a i x • δ v j x :=
    directional_smul (directional_differentiable_at hW ha hx) (directional_differentiable_at hW hv' hx) i
  have hqDeriv : δ q i x = δ a j x • δ v i x + δ (δ a j) i x • v x :=
    directional_smul (directional_differentiable_at hW ha' hx) (directional_differentiable_at hW hv hx) i
  rw [hAt, hSum, hpDeriv, hqDeriv]
  abel

private theorem matrix_inv_smooth {U : Set Coords} {gram : Coords → Mat}
    (hg : ContDiffOn ℝ ∞ gram U) (hp : ∀ x ∈ U, (gram x).PosDef) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => @Inv.inv Mat Matrix.inv (gram x) i j) U := by
  have detSmooth (g : Coords → Mat) (hs : ContDiffOn ℝ ∞ g U) :
      ContDiffOn ℝ ∞ (fun x => (g x).det) U := by
    simp_rw [Matrix.det_apply']
    apply ContDiffOn.sum
    intro σ _
    apply ContDiffOn.mul contDiffOn_const
    apply contDiffOn_prod
    intro k _
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp hs (σ k))) k
  have ha : ContDiffOn ℝ ∞ (fun x => (gram x).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply]
    apply detSmooth
    apply contDiffOn_pi.mpr
    intro k
    apply contDiffOn_pi.mpr
    intro l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne hk] using (contDiffOn_pi.mp (contDiffOn_pi.mp hg k) l)
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((detSmooth gram hg).inv (fun x hx => (hp x hx).det_pos.ne')).mul ha


private def reciprocal_lower (c : Fin 4 → Fin 4 → Coords → ℝ)
    (lower : Fin 4 → Coords → End) (w h : Coords → ℝ) (j : Fin 4) (x : Coords) : End :=
  lower j x - ((w x)^2 * ∑ i : Fin 4, (c i j x + c j i x) * δ h i x) • ContinuousLinearMap.id ℝ Ad

private def reciprocal_zero (c : Fin 4 → Fin 4 → Coords → ℝ)
    (lower : Fin 4 → Coords → End) (zero : Coords → End) (w h : Coords → ℝ) (x : Coords) : End :=
  zero x + (∑ i : Fin 4, ((w x)^2 * δ h i x) • lower i x) -
    ((w x)^2 * ∑ i : Fin 4, ∑ j : Fin 4, c i j x * δ (δ h j) i x) • ContinuousLinearMap.id ℝ Ad

private theorem reciprocal_coefficients_smooth {W : Set Coords} (hW : IsOpen W)
    {c : Fin 4 → Fin 4 → Coords → ℝ} (hc : ∀ i j, ContDiffOn ℝ ∞ (c i j) W)
    {lower : Fin 4 → Coords → End} (hl : ∀ i, ContDiffOn ℝ ∞ (lower i) W)
    {zero : Coords → End} (hz : ContDiffOn ℝ ∞ zero W)
    {w h : Coords → ℝ} (hw : ContDiffOn ℝ ∞ w W) (hh : ContDiffOn ℝ ∞ h W) :
    (∀ j, ContDiffOn ℝ ∞ (reciprocal_lower c lower w h j) W) ∧
    ContDiffOn ℝ ∞ (reciprocal_zero c lower zero w h) W := by
  have hδ (i : Fin 4) := directional_smooth_on hW hh i
  have hδδ (i j : Fin 4) := directional_smooth_on hW (hδ j) i
  have hsq := hw.pow 2
  refine ⟨fun j => ?_, ?_⟩
  · unfold reciprocal_lower
    exact (hl j).sub ((hsq.mul (ContDiffOn.sum fun i _ => ((hc i j).add (hc j i)).mul (hδ i))).smul
      contDiffOn_const)
  · unfold reciprocal_zero
    exact (hz.add (ContDiffOn.sum fun i _ => (hsq.mul (hδ i)).smul (hl i))).sub
      ((hsq.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hc i j).mul (hδδ i j))).smul
        contDiffOn_const)

/-- Collect the four terms of the second-order product rule for the literal inverse metric. -/
private theorem sum_principal_product (a b : ℝ) (hab : a * b = 1)
    (c : Fin 4 → Fin 4 → ℝ) (h₁ : Fin 4 → ℝ) (h₂ : Fin 4 → Fin 4 → ℝ)
    (v₀ : Ad) (v₁ : Fin 4 → Ad) (v₂ : Fin 4 → Fin 4 → Ad) :
    a • (∑ i : Fin 4, ∑ j : Fin 4,
      c i j • (b • v₂ i j + h₁ i • v₁ j + h₁ j • v₁ i + h₂ i j • v₀)) =
        (∑ i : Fin 4, ∑ j : Fin 4, c i j • v₂ i j) +
        (∑ j : Fin 4, (a * ∑ i : Fin 4, (c i j + c j i) * h₁ i) • v₁ j) +
        (a * ∑ i : Fin 4, ∑ j : Fin 4, c i j * h₂ i j) • v₀ := by
  have hLead :
      (∑ i : Fin 4, ∑ j : Fin 4, (a * (c i j * b)) • v₂ i j) =
        ∑ i : Fin 4, ∑ j : Fin 4, c i j • v₂ i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show a * (c i j * b) = c i j by
      calc
        _ = (a * b) * c i j := by ring
        _ = _ := by rw [hab, one_mul]]
  have hCross :
      (∑ i : Fin 4, ∑ j : Fin 4, (a * (c i j * h₁ i)) • v₁ j) +
        (∑ i : Fin 4, ∑ j : Fin 4, (a * (c i j * h₁ j)) • v₁ i) =
        ∑ j : Fin 4, (a * ∑ i : Fin 4, (c i j + c j i) * h₁ i) • v₁ j := by
    rw [show (∑ i : Fin 4, ∑ j : Fin 4, (a * (c i j * h₁ i)) • v₁ j) =
      ∑ j : Fin 4, ∑ i : Fin 4, (a * (c i j * h₁ i)) • v₁ j from Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_smul]
    congr 1
    ring
  have hZeroth :
      (∑ i : Fin 4, ∑ j : Fin 4, (a * (c i j * h₂ i j)) • v₀) =
        (a * ∑ i : Fin 4, ∑ j : Fin 4, c i j * h₂ i j) • v₀ := by
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
  simp only [Finset.smul_sum, smul_add, smul_smul, Finset.sum_add_distrib] at ⊢
  rw [hLead, ← hCross, ← hZeroth]
  abel

/-- The normalized reciprocal test is exactly the scalar-conjugated primal operator on this chart. -/
private theorem reciprocal_operator_on {W : Set Coords} (hW : IsOpen W)
    (c : Fin 4 → Fin 4 → Coords → ℝ) (lower : Fin 4 → Coords → End) (zero : Coords → End)
    (w : Coords → ℝ)
    {h : Coords → ℝ} (hh : ContDiffOn ℝ ∞ h W) (hInv : ∀ x ∈ W, (w x)^2 * h x = 1)
    {v : Coords → Ad} (hv : ContDiffOn ℝ ∞ v W) {x : Coords} (hx : x ∈ W) :
    (w x)^2 • local_operator c lower zero (fun y => h y • v y) x =
      local_operator c (reciprocal_lower c lower w h) (reciprocal_zero c lower zero w h) v x := by
  let a := (w x)^2
  have hCancel : a * h x = 1 := hInv x hx
  have hFirst (i : Fin 4) :=
    directional_smul (directional_differentiable_at hW hh hx)
      (directional_differentiable_at hW hv hx) i
  have hSecond (i j : Fin 4) :=
    second_directional_smul hW hh hv hx i j
  have hPrincipal :=
    sum_principal_product a (h x) hCancel (fun i j => c i j x) (fun i => δ h i x)
      (fun i j => δ (δ h j) i x) (v x) (fun i => δ v i x) (fun i j => δ (δ v j) i x)
  have hLower :
      a • (∑ i : Fin 4, lower i x (h x • δ v i x + δ h i x • v x)) =
        (∑ i : Fin 4, lower i x (δ v i x)) + (∑ i : Fin 4, (a * δ h i x) • lower i x) (v x) := by
    simp only [Finset.smul_sum, map_add, map_smul, smul_add, smul_smul, hCancel, one_smul,
      Finset.sum_add_distrib, _root_.sum_apply, smul_apply]
  have hZ : a • zero x (h x • v x) = zero x (v x) := by
    rw [map_smul, smul_smul, hCancel, one_smul]
  unfold local_operator
  change a • (-(∑ i : Fin 4, ∑ j : Fin 4, c i j x •
      δ (δ (fun y => h y • v y) j) i x) +
    (∑ i : Fin 4, lower i x (δ (fun y => h y • v y) i x)) + zero x (h x • v x)) = _
  simp_rw [hFirst, hSecond]
  rw [smul_add, smul_add, smul_neg, hPrincipal, hLower, hZ]
  simp only [reciprocal_lower, reciprocal_zero, sub_apply,
    add_apply, smul_apply, ContinuousLinearMap.id_apply,
    Finset.sum_sub_distrib, ← show a = (w x)^2 from rfl]
  abel


set_option linter.unusedVariables false in
private theorem same_gram_on_open_axis_source {U Off : Set (Model 4)}
    {gram' gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U)
    (hOff : ∀ᵐ z ∂((volume : Measure (Model 4)).restrict U), z ∈ Off)
    (hGram' : ContinuousOn gram' U) (hGram : ContinuousOn gram U)
    (hAgreement : ∀ z : Off, gram' z.val = gram z.val) :
    Set.EqOn gram' gram U := by
  have hAE : gram' =ᵐ[((volume : Measure (Model 4)).restrict U)] gram :=
    hOff.mono fun z hz => hAgreement ⟨z, hz⟩
  exact Measure.eqOn_open_of_ae_eq hAE hU hGram' hGram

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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
  0 < ν →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → 4 ≤ S.order →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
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
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      let V := Model 4;
      let rank := Module.finrank ℝ ad;
      let F := EuclideanSpace ℝ (Fin rank);
      let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let vol := (volume : Measure V);
      let lith := (stdOrthonormalBasis ℝ ad).repr;
      let Weak := fun (W : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict W)) =>
        ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
            (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂(vol.restrict W)) =
              -(∫ z : V, inner ℝ (jets word z) (fderiv ℝ v z (d i)) ∂(vol.restrict W));
      ∀ (e : Bool) (s : Completion.Surface disk),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let inc : Off → V := Subtype.val;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Mat := Matrix (Fin 4) (Fin 4) ℝ;
        let I := ContinuousLinearMap.id ℝ ad;
        ∃ (B : V → V →L[ℝ] ad →L[ℝ] ad) (gc : SmoothMetric (n := 4) V),
          ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
          (∀ z : Off, ∀ v w : V,
            gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
            g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z v)
              (ASDAdjoint.coverTangent ν C.chart z w)) ∧
          let gram := fun x : V => (fun i j : Fin 4 =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) : Mat);
          let Γ := fun (i j k : Fin 4) (x : V) =>
            (originalCoverChristoffelLinear gc x (d i) (d j)).ofLp k;
          (ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x))) ∧
          (∀ gram' : V → Mat, ContinuousOn gram' U →
            (∀ z : Off, gram' z.val = gram z.val) → Set.EqOn gram' gram U) ∧
          ∀ (x₀ : V) (R : ℝ), 0 < R → Metric.closedBall x₀ R ⊆ U →
            Metric.closedBall (0 : V) R ⊆ openBox →
            let W := Metric.ball x₀ R;
            ∀ (q₀ : P) (O : Set P), IsOpen O →
              O ⊆ region e ∩ (originalComplementAdaptedChart G C.chart q₀).target →
              (∀ z : Off, z.val ∈ closure W → pc z ∈ O) →
            ∀ w : V → ℝ, ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
              (∀ z : Off, w z.val = S.weight (pc z)) →
              let flat := vol.restrict W;
              let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
              let physShift := flat.withDensity (fun z => ENNReal.ofReal (ρ z * (w z)^2));
              let mZ := ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W);
              let k := S.order;
              let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
              let Z1 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 1;
              let T0 := ASDAdjoint.CovariantTensor E 0;
              let T1 := ASDAdjoint.CovariantTensor E 1;
              let JR := fun p n => ASDDomains.JetSpace μ p n;
              let Native := fun p n => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p n;
              let Sob := fun p n => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p n;
              let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
              let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
              let coeff := fun T : T0 => fun q : P =>
                (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
                  ad g q ASDDomains.coefficientBasis (T q) : Z);
              ∀ (lower : Fin 4 → V → ad →L[ℝ] ad) (zero : V → ad →L[ℝ] ad),
                (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
                let Pcover := fun (v : V → ad) (z : V) =>
                  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram z)) i j) •
                    fderiv ℝ (fun y => fderiv ℝ v y (d j)) z (d i)) +
                    (∑ i : Fin 4, lower i z (fderiv ℝ v z (d i))) + zero z (v z);
                ∀ (Mconn : ℝ), 0 ≤ Mconn →
                  ∃ (rFinal D : ℝ), 0 < rFinal ∧ rFinal ≤ R ∧ 0 < D ∧
                    ∀ (a : ℝ) (ha : 0 ≤ a) (f : OpenPartialHomeomorph P P),
                      let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
                      f.source = region e → f.target = tail →
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source →
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target →
                      (∀ q ∈ f.source, ∀ v v' : TangentSpace (𝓡 4) q,
                        g.tensor q v v' = g.tensor (f q)
                          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) →
                      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                        f (ASDGeometry.endPoint G e z hz) =
                          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                            (original_actual_end_time_shift_preserves_complement G e z hz a ha)) →
                      let push : P → P := by classical exact (region e).piecewise f id;
                      let target := {q : P | q ∈ tail ∧ f.symm q ∈ O};
                      MeasurePreserving push (μ.restrict O) (μ.restrict target) →
                      let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
                      let factor := Real.exp (κ * a);
                      ∀ (A : T1) (aH : Sob 1 k)
                        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref A))
                        (model : ASDAdjoint.ModelIdentification),
                        ‖aH.val‖ ≤ Mconn →
                        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k S.weight aH A →
                        CovariantSobolev.SmoothTensor ad A →
                        ∀ (XA : Submodule ℝ (JR 1 k)), (XA : Set (JR 1 k)) = Native 1 k →
                        ∀ (X : Submodule ℝ (JR 0 2)) (Y : Submodule ℝ (JR 0 0)),
                          (X : Set (JR 0 2)) = Native 0 2 → (Y : Set (JR 0 0)) = Native 0 0 →
                        ∀ (Xh : (j : ℕ) → Submodule ℝ (JR 0 j)),
                          (∀ j, (Xh j : Set (JR 0 j)) = Native 0 j) →
                          Xh 2 = X → Xh 0 = Y →
                        ∀ (L₀ Nref : X →L[ℝ] Y) (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys)
                          (R₀ : Off → Z →L[ℝ] ad) (R₁ : Off → Fin 4 → Z1 →L[ℝ] ad),
                          let AX : Set V := {z | ASDGeometry.normalProjection z = 0};
                          (∀ z : Off, z.val ∈ W → Isometry (R₀ z)) →
                          (∀ b : Lp Z 2 μ, (fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => R₀ z (b (f (pc z)))) →
                          (∃ Cread > (0 : ℝ), ∀ x : X,
                            let uG := G₀ (x.val.ofLp 0);
                            MemLp (fun z : V => uG z) 2 flat ∧
                            ∃ du : Fin 4 → Lp ad 2 flat,
                              (∀ i, (fun z : Off => du i z.val) =ᵐ[mZ] fun z =>
                                R₁ z i (x.val.ofLp 1 (f (pc z))) - B z.val (d i) (uG z.val)) ∧
                              (∀ i (v : V → ad), ContDiff ℝ ∞ v → HasCompactSupport v →
                                tsupport v ⊆ W \ AX →
                                (∫ z : V, inner ℝ (du i z) (v z) ∂flat) =
                                  -(∫ z : V, inner ℝ (uG z) (fderiv ℝ v z (d i)) ∂flat)) ∧
                              ‖uG‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ Cread * ‖x‖ ^ 2) →
                          (∀ (T : T0) (b : Lp Z 2 μ), (fun q => b q) =ᵐ[μ] coeff T →
                            (fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => C.fiberIsometry z
                              (originalActualAdjointTensorPullback E J e f T (pc z) 0)) →
                          (∀ (u : Core2) (x : X), x.val = jet2 u →
                            let U := fun q : P => S.weight q • u.val.val q;
                            let actual := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref A) DA U;
                            let ref := scalarNativeDeltaCore E J g Aref Dref U;
                            (fun q : P => ((L₀-Nref) x).val.ofLp 0 q) =ᵐ[μ]
                              coeff (fun q => (S.weight q)⁻¹ • (actual q - ref q))) →
                              let small := Metric.ball x₀ rFinal;
                              ∀ (x : X) (y : Xh (k-1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                                let uG := G₀ (x.val.ofLp 0);
                                let fG := G₀ ((Nref x).val.ofLp 0);
                                ∀ uShift fShift : Lp ad 2 physShift,
                                  ((fun z : V => uShift z) =ᵐ[flat] fun z => uG z) →
                                  ((fun z : V => fShift z) =ᵐ[flat] fun z => fG z) →
                                  (∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                    (∫ z : V, inner ℝ (uShift z) (Pcover v z) ∂physShift) =
                                      ∫ z : V, inner ℝ (fShift z) (v z) ∂physShift) →
                                ∀ (J2 : List (Fin 4) → Lp F 2 flat),
                                  ((fun z : V => J2 [] z) =ᵐ[flat] fun z => lith (uG z)) →
                                  Weak W 2 J2 →
                                ∀ E₀ : ℝ, 0 ≤ E₀ → ‖uG‖ ^ 2 + ‖fG‖ ^ 2 ≤ E₀ →
                                  (∀ word, word.length ≤ 2 → ‖J2 word‖ ^ 2 ≤ E₀) →
                                  ∃ out : List (Fin 4) → Lp F 2 (vol.restrict small),
                                    ((fun z : V => out [] z) =ᵐ[vol.restrict small] fun z => lith (uG z)) ∧
                                    Weak small (k+1) out ∧
                                    (∀ word, word.length ≤ k+1 → ‖out word‖ ^ 2 ≤
                                      D * (E₀ + ∑ j : Fin (k-1+1), ∫ q in target, ‖y.val.ofLp j q‖ ^ 2 ∂μ))


set_option linter.style.haveILetI false in
/-- The original local primal Green pair supplies a common high-order window for the same shifted scalar. -/
theorem the_same_actual_axis_seed_has_uniform_high_jets_at_the_original_axis_center :
    expectedType.{u} := by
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
  intro E J g Aref Dref μ ad endMap hGeom hν hWeight hk reducible hRegular
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    region readTime hRegionOpen hRegion hTime V rank F d vol lith Weak e s C U Off inc pc ρ openBox Mat _I
  obtain ⟨B, gc, hConn, hMetric, hFixed⟩ :=
    OriginalASDAxisEndReferenceDifferenceWorksAtItsArbitraryCenter.the_same_actual_axis_end_hessian_difference_has_its_ordered_weak_jets_at_the_original_center
      S hGeom hWeight hk reducible hRegular region readTime hRegion hTime e s
  refine ⟨B, gc, hConn, hMetric, ?_⟩
  intro gram Γ
  have hU : IsOpen U := C.uniformizing_open
  have hOffEq : Off = U \ {z | ASDGeometry.normalProjection z = 0} :=
    original_off_axis_source_eq ν C.chart
  have hConull {P' : Set V} (hP' : MeasurableSet P') (hP'U : P' ⊆ U) :
      ∀ᵐ z ∂vol.restrict P', z ∈ Off := by
    filter_upwards [ae_restrict_mem hP', ae_restrict_of_ae (μ := vol) (s := P')
      original_normal_axis_ae_nonzero] with z hz hn
    rw [hOffEq]
    exact ⟨hP'U hz, hn⟩
  have hSameGram (gram' : V → Mat) (hContinuous : ContinuousOn gram' U)
      (hOffGram : ∀ z : Off, gram' z.val = gram z.val) : Set.EqOn gram' gram U :=
    same_gram_on_open_axis_source hU (hConull hU.measurableSet (fun _ hz => hz))
      hContinuous hFixed.1.1.continuousOn hOffGram
  refine ⟨hFixed.1, hSameGram, ?_⟩
  intro x₀ R hR hClosedU hClosedBox W q₀ O hO hOsub hPCO w hw hwPos hwRead flat phys physShift mZ k Z Z1 T0 T1 JR Native Sob
    Core2 jet2 coeff lower zero hLower hZero Pcover Mconn hMconn
  have hOrderFour : 4 ≤ k := hk
  have hCompactW : IsCompact (closure W) :=
    (isCompact_closedBall x₀ R).closure_of_subset Metric.ball_subset_closedBall
  have hClWU : closure W ⊆ U :=
    (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hClosedU
  have hWU : W ⊆ U := subset_closure.trans hClWU
  have hW : IsOpen W := Metric.isOpen_ball
  have hOff : MeasurableSet Off := C.offAxis_open.measurableSet
  obtain ⟨hρ, hρpos, _, _⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  have hρMeasure : Measurable ρ := hρ.continuous.measurable
  obtain ⟨hIncQ, hSameAxis⟩ :=
    same_axis_ae hρMeasure hρpos hOff hW.measurableSet (hConull hW.measurableSet hWU)
  have hRegPC (z : Off) (hz : z.val ∈ W) : pc z ∈ region e :=
    (hOsub (hPCO z (subset_closure hz))).1
  let originalJets :=
    OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover.the_actual_end_shift_reads_the_same_higher_forcing_and_connection_in_the_fixed_axis_chart
      S hGeom reducible hRegular hFrames region readTime hRegionOpen hRegion hTime hν
      e s q₀ O W hO hOsub hW hCompactW hClWU hPCO
  obtain ⟨DaRead, hDaRead, hConnectionRead⟩ := originalJets 1 k (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨Dforce, hDforce, hScalarRead⟩ := originalJets 0 (k-1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨Cbound, hCbound, hMultiply⟩ :=
    OriginalASDSameTranslatedNormalizedConnectionGivesItsWeightedWeakArrays.the_same_translated_connection_has_its_literal_weighted_four_weak_coefficient_arrays
      S hGeom reducible hRegular region readTime hRegion hTime e s x₀ R hU hR hClosedU hRegPC w hw hwRead

  let projA (i : Fin 4) : EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 1) →L[ℝ] F :=
    directionRead (fun j => (fun _ => i, j))
  let projF : EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 0) →L[ℝ] F :=
    directionRead (fun j => (fun t : Fin 0 => Fin.elim0 t, j))
  let lpProj := projF.compLpL 2 flat
  let Dhi := ‖lpProj‖ ^ 2 * Dforce
  have hDhi : 0 ≤ Dhi := mul_nonneg (sq_nonneg _) hDforce.le
  let Cenergy := max 1 Dhi
  have hCenergy : 0 < Cenergy := zero_lt_one.trans_le (le_max_left _ _)
  let Mslot (i : Fin 4) := ‖(projA i).compLpL 2 flat‖ * Real.sqrt (DaRead * Mconn ^ 2)
  let Mact (i : Fin 4) := Cbound * (wordCount k * Mslot i)
  let M := ∑ i : Fin 4, wordCount k * Mact i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ =>
    mul_nonneg (wordCount_nonneg _) (mul_nonneg hCbound.le
      (mul_nonneg (wordCount_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))))

  have hwW : ContDiffOn ℝ ∞ w W := hw.mono hWU
  have hwWpos (z : V) (hz : z ∈ W) : 0 < w z := hwPos z (hWU hz)
  let h := fun z : V => ((w z)⁻¹)^2
  have hhW : ContDiffOn ℝ ∞ h W := (hwW.inv (fun z hz => (hwWpos z hz).ne')).pow 2
  have hInvW (z : V) (hz : z ∈ W) : (w z)^2 * h z = 1 := inverse_test_cancels (hwWpos z hz)
  let c := fun (i j : Fin 4) (z : V) => (@Inv.inv Mat Matrix.inv (gram z)) i j
  have hGramW : ContDiffOn ℝ ∞ gram W := hFixed.1.1.mono hWU
  have hPosW (z : V) (hz : z ∈ W) : Matrix.PosDef (gram z) := hFixed.1.2 z (hWU hz)
  let lowerQ := reciprocal_lower c lower w h
  let zeroQ := reciprocal_zero c lower zero w h
  obtain ⟨hLowerQ, hZeroQ⟩ := reciprocal_coefficients_smooth hW
    (matrix_inv_smooth hGramW hPosW) (fun i => (hLower i).mono hWU) (hZero.mono hWU) hwW hhW
  have hx₀ : x₀ ∈ W := Metric.mem_ball_self hR
  obtain ⟨Rreg, η, hRreg, hη, hηlt, _, gainAt⟩ :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      W x₀ hW hx₀ gram lowerQ zeroQ ρ hGramW hPosW hLowerQ hZeroQ hρ.contDiffOn
      (fun z _ => hρpos z)

  -- Both the contraction and the perturbation constants are chosen before the translate.
  let rStart := min R Rreg
  have hStart : 0 < rStart := lt_min hR hRreg
  have hStartSeed : rStart ≤ R := min_le_left _ _
  have hStartReg : rStart ≤ Rreg := min_le_right _ _
  let γ := η / 2
  have hγ : 0 < γ := half_pos hη
  have hγle : γ ≤ 1 := by dsimp only [γ]; linarith
  let rad (n : ℕ) := rStart * γ ^ n
  let mid (n : ℕ) := rad n / 2
  let ball (t : ℝ) := Metric.ball x₀ t
  have hRad (n : ℕ) : 0 < rad n := mul_pos hStart (pow_pos hγ n)
  have hRadLe (n : ℕ) : rad n ≤ rStart :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hγ.le hγle) hStart.le).trans_eq (mul_one _)
  have hMid (n : ℕ) : 0 < mid n := half_pos (hRad n)
  have hMidRad (n : ℕ) : mid n ≤ rad n := half_le_self (hRad n).le
  have hMidLe (n : ℕ) : mid n ≤ rStart := (hMidRad n).trans (hRadLe n)
  have hRadSucc (n : ℕ) : rad (n+1) = η * mid n := by
    dsimp only [rad, mid, γ]
    rw [pow_succ]
    ring
  have hBallSub {t : ℝ} (ht : t ≤ R) : ball t ⊆ W := Metric.ball_subset_ball ht
  have hBallAC {t : ℝ} (ht : t ≤ R) : Flat (ball t) ≪ phys :=
    flat_ball_absolutelyContinuous (hBallSub ht) hρ hρpos
  let mass (B : Set V) (j : ℕ) (jets : Word → Lp F 2 (Flat B)) :=
    ∑ l : Fin (j+1), ∑ b : Fin l.val → Fin 4, ‖jets (List.ofFn b)‖
  have hOrderAt (n : Fin (k-1)) : n.val + 1 + 1 ≤ k := by omega
  have hMiddle₁ (n : ℕ) : mid n < 3 * rad n / 4 := by
    dsimp only [mid]
    linarith only [hRad n]
  have hMiddle₂ (n : ℕ) : 3 * rad n / 4 < rad n := by
    linarith only [hRad n]
  have hClosedUAt (n : ℕ) : Metric.closedBall x₀ (rad n) ⊆ U :=
    (Metric.closedBall_subset_closedBall ((hRadLe n).trans hStartSeed)).trans hClosedU
  have hClosedBoxAt (n : ℕ) : Metric.closedBall (0 : V) (rad n) ⊆ openBox :=
    (Metric.closedBall_subset_closedBall ((hRadLe n).trans hStartSeed)).trans hClosedBox
  have hRegionAt (n : ℕ) (z : Off) (hz : z.val ∈ ball (rad n)) : pc z ∈ region e :=
    hRegPC z (Metric.ball_subset_ball ((hRadLe n).trans hStartSeed) hz)
  have fixedAt (n : Fin (k-1)) :=
    hFixed.2 x₀ (rad n) (3 * rad n / 4) (mid n)
      (hMid n) (hMiddle₁ n) (hMiddle₂ n) (hClosedUAt n) (hClosedBoxAt n) (hRegionAt n) w hw hwPos hwRead
  have differenceAt (n : Fin (k-1)) :=
    (Classical.choose_spec (fixedAt n).2.2.2).2 (n.val+1) (hOrderAt n)
  choose Ddiff hDdiff atConnection using differenceAt
  have ellipticAt (n : Fin (k-1)) := gainAt (mid n) (hMid n) ((hMidLe n).trans hStartReg) (n.val+1)
  choose Ce hCe elliptic using ellipticAt
  let Cdiff (n : Fin (k-1)) := Ddiff n * (M + M ^ 2) + 1
  have hCdiff (n : Fin (k-1)) : 0 < Cdiff n :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (hDdiff n).le (add_nonneg hM (sq_nonneg _))) zero_lt_one
  let diffScale (n : Fin (k-1)) (B : ℝ) := Cdiff n * (wordCount (n.val+2) * B)
  let stepScale (n : Fin (k-1)) (B : ℝ) := Ce n * (2 + wordCount (n.val+1) * (1 + diffScale n B))
  let bound : ℕ → ℝ := Nat.rec 1 fun n B =>
    if hn : n < k-1 then stepScale ⟨n, hn⟩ B else 1
  have hBound (n : ℕ) : 0 < bound n := by
    induction n with
    | zero => exact zero_lt_one
    | succ n ih =>
      change 0 < (if hn : n < k-1 then stepScale ⟨n, hn⟩ (bound n) else 1)
      split
      · rename_i hn
        have hDiffPos := (hCdiff ⟨n, hn⟩).le
        have hEllPos := hCe ⟨n, hn⟩
        have hWordsIn := wordCount_nonneg (n+2)
        have hWordsOut := wordCount_nonneg (n+1)
        dsimp only [stepScale, diffScale]
        positivity
      · exact zero_lt_one
  let D := bound (k-1) ^ 2
  refine ⟨rad (k-1), D * Cenergy, hRad _, (hRadLe _).trans hStartSeed,
    mul_pos (sq_pos_of_pos (hBound _)) hCenergy, ?_⟩
  intro a ha f tail hSource hTarget hSmoothF hSmoothInv hIso hForward push target hPush _κ _factor
    A aH DA model hNormAFull hAReal hASmooth XA hXA X Y hX hY Xh hXh hX2 hX0 L₀ Nref G₀ R₀ R₁ AX
    hR₀ hG₀ hNativeRead hG₀Core hCore

  have hWz : ∀ᵐ z : Off ∂mZ, z.val ∈ W :=
    ae_restrict_mem (hW.measurableSet.preimage (MeasurableEmbedding.subtype_coe hOff).measurable)
  let cone (CC : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let ZCC := ASDAdjoint.OffAxisSource (G := G) ν CC
    let ι : ZCC → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν CC)
      ((vol.comap ι).withDensity (fun z => ENNReal.ofReal (ρ z.val)))
      (μ.restrict (originalComplementAdaptedChart G CC q₀).target)
  have hConeN : cone (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hCone : cone C.chart := (hGeom.atlasReduction.1 s).symm ▸ hConeN
  have hPushFromCone : MeasurePreserving push
      ((μ.restrict (originalComplementAdaptedChart G C.chart q₀).target).restrict O) (μ.restrict target) := by
    rw [Measure.restrict_restrict_of_subset (hOsub.trans inter_subset_right)]
    exact hPush
  have hTransfer (p : P → Prop) (hp : ∀ᵐ q ∂μ, p q) : ∀ᵐ z : Off ∂mZ, p (f (pc z)) := by
    exact shifted_ae (hW.measurableSet.preimage (MeasurableEmbedding.subtype_coe hOff).measurable)
      hO.measurableSet hCone (fun z hz => hPCO z (subset_closure hz)) hPushFromCone
      (fun q hq => Set.piecewise_eq_of_mem (region e) (⇑f) id ((hOsub hq).1))
      (ae_mono Measure.restrict_le_self hp)
  have hIsoRegion : ∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
      g.tensor q v v' = g.tensor (f q) (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v') :=
    fun q hq => hIso q (hSource.symm ▸ hq)
  obtain ⟨changeA, hChangeA, hConnectionSlots⟩ :=
    hConnectionRead a ha f hSource hTarget hSmoothF hSmoothInv hIsoRegion hForward hPush
  obtain ⟨readA, hReadA, hNormA, _, hWeakA, _⟩ := hConnectionSlots XA hXA
  obtain ⟨changeForce, hChangeForce, hScalarSlots⟩ :=
    hScalarRead a ha f hSource hTarget hSmoothF hSmoothInv hIsoRegion hForward hPush
  obtain ⟨readForce, hReadForce, hBoundForce, _, hWeakForce, _⟩ := hScalarSlots (Xh (k-1)) (hXh (k-1))
  let xa : XA := ⟨aH.val, by
    change aH.val ∈ (XA : Set (JR 1 k))
    rw [hXA]
    exact aH.property⟩
  let CoordOne := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension 1)
  let a0 (q : P) : CoordOne := xa.val.ofLp 0 q
  let coeffOne (q : P) : CoordOne :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1)
      ad g q ASDDomains.coefficientBasis (A q)
  have hWeightA : ∀ᵐ q ∂μ, a0 q = (S.weight q)⁻¹ • coeffOne q := by
    as_aux_lemma =>
      change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) A q) =ᵐ[μ]
          (fun q => S.weight q • (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 k aH) q) at hAReal
      filter_upwards [hAReal] with q hq
      change CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
        g ASDDomains.coefficientBasis (fun _ => 1) A q =
          S.weight q • (ASDDomains.zeroJet E J S.atlas g μ Aref Dref 1 k aH) q at hq
      have hCoeff : coeffOne q = S.weight q • a0 q := by
        apply PiLp.ext
        intro i
        let c := CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
          ASDDomains.coefficientBasis q (A q (fun j => CovariantSobolev.metricFrame g q (i.1 j))) i.2
        have hi := congrArg (fun v : EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) =>
          v.ofLp i) hq
        change 1 * c = S.weight q * (a0 q).ofLp i at hi
        change c = S.weight q * (a0 q).ofLp i
        exact (one_mul c).symm.trans hi
      exact unweight_scalar_smul (ne_of_gt (hRegular.1.2.1 q).1) hCoeff
  let ajet (i : Fin 4) (word : List (Fin 4)) : Lp F 2 flat :=
    (projA i).compLpL 2 flat (readA word xa)
  have hAjetWeak (i : Fin 4) : Weak W k (ajet i) := by
    exact projected_ordered_weak (projA i) (fun word => readA word xa)
      (fun word j hword v hv hvC hvS => hWeakA xa word j hword v ⟨hv, hvC, hvS⟩)
  have hAjetRead (i : Fin 4) :
      (fun z : Off => ajet i [] z.val) =ᵐ[mZ] fun z =>
        ((S.weight (f (pc z)))⁻¹) • lith (C.fiberIsometry z
          (originalActualAdjointTensorPullback E J e f A (pc z)
            (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i)))) := by
    as_aux_lemma =>
      filter_upwards [hIncQ.ae (ContinuousLinearMap.coeFn_compLpL (projA i) (readA [] xa)),
        hReadA xa, hTransfer _ hWeightA, hWz] with z hProjZ hReadZ hNativeZ hz
      let c := (S.weight (f (pc z)))⁻¹
      let q := f (pc z)
      let L := projA i
      calc
        ajet i [] z.val = L (readA [] xa z.val) := hProjZ
        _ = L (changeA z (a0 q)) := congrArg L hReadZ
        _ = L (changeA z (c • coeffOne q)) := congrArg (fun b : CoordOne => L (changeA z b)) hNativeZ
        _ = L (c • changeA z (coeffOne q)) := congrArg L ((changeA z).map_smul c _)
        _ = c • L (changeA z (coeffOne q)) := L.map_smul c _
        _ = _ := congrArg (fun a : EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 1) => c • L a)
          (hChangeA z hz A)

  -- Bound the actual four physical arrays on W, then identify every smaller array by its zero slot.
  have hNativeEnergy :
      (∑ j : Fin (k+1), ∫ q in target, ‖xa.val.ofLp j q‖ ^ 2 ∂μ) ≤ Mconn ^ 2 := by
    exact (restricted_jet_energy target xa.val).trans
      (pow_le_pow_left₀ (norm_nonneg _) hNormAFull 2)
  have hSlotNorm (i : Fin 4) (word : Word) (hWord : word.length ≤ k) :
      ‖ajet i word‖ ≤ Mslot i := by
    have hReadSq : ‖readA word xa‖ ^ 2 ≤ DaRead * Mconn ^ 2 :=
      (hNormA word hWord xa).trans (mul_le_mul_of_nonneg_left hNativeEnergy hDaRead.le)
    have hReadNorm := norm_le_sqrt_of_sq_le (norm_nonneg (readA word xa))
      (mul_nonneg hDaRead.le (sq_nonneg Mconn)) hReadSq
    exact (((projA i).compLpL 2 flat).le_opNorm (readA word xa)).trans
      (mul_le_mul_of_nonneg_left hReadNorm (norm_nonneg _))
  obtain ⟨actualW, hActualWeak, hActualRead, _, hActualBound⟩ :=
    hMultiply a ha f hForward A ajet hAjetWeak hAjetRead
  have hActualNorm (i : Fin 4) (word : Word) (hWord : word.length ≤ k) :
      ‖actualW i word‖ ≤ Mact i := by
    have hWordNorm := hActualBound i word.length word.get hWord
    rw [List.ofFn_get] at hWordNorm
    exact hWordNorm.trans (mul_le_mul_of_nonneg_left (mass_le k (ajet i) _ (hSlotNorm i)) hCbound.le)

  have difference (n : Fin (k-1)) (x : X) (jets : Word → Lp F 2 (Flat (ball (rad n))))
      (hZeroSlot : (fun z : V => jets [] z) =ᵐ[Flat (ball (rad n))]
        fun z => lith (G₀ (x.val.ofLp 0) z))
      (hJets : Weak (ball (rad n)) (n.val+2) jets) :
      ∃ out : Word → Lp F 2 (Flat (ball (mid n))),
        ((fun z : V => out [] z) =ᵐ[Flat (ball (mid n))]
          fun z => lith (G₀ (((L₀ - Nref) x).val.ofLp 0) z)) ∧
        Weak (ball (mid n)) (n.val+1) out ∧
        (∀ word, word.length ≤ n.val+1 → ‖out word‖ ≤ Cdiff n * mass (ball (rad n)) (n.val+2) jets) := by
    as_aux_lemma =>
    let radius := rad n
    let big := ball radius
    let half := ball (mid n)
    let bigFlat := Flat big
    let halfFlat := Flat half
    let bigPhys := weightedMeasure ρ big
    have hrR : radius ≤ R := (hRadLe n).trans hStartSeed

    have hBig : IsOpen big := Metric.isOpen_ball
    have hHalf : IsOpen half := Metric.isOpen_ball
    have hBigW : big ⊆ W := Metric.ball_subset_ball hrR
    have hHalfBig : half ⊆ big := Metric.ball_subset_ball (hMidRad n)
    obtain ⟨hBigInc, hBigRead⟩ := same_axis_ae hρMeasure hρpos hOff hBig.measurableSet
      (hConull hBig.measurableSet (hBigW.trans hWU))
    obtain ⟨hHalfInc, hHalfRead⟩ := same_axis_ae hρMeasure hρpos hOff hHalf.measurableSet
      (hConull hHalf.measurableSet (hHalfBig.trans (hBigW.trans hWU)))
    let bigCover := Cover ρ Off big
    let halfCover := Cover ρ Off half
    have hBigCoverLe : bigCover ≤ mZ := Measure.restrict_mono (preimage_mono hBigW) le_rfl
    have hHalfCoverEq : bigCover.restrict (inc ⁻¹' half) = halfCover :=
      Measure.restrict_restrict_of_subset (preimage_mono hHalfBig)
    have hPhysLe : bigPhys ≤ phys := weighted_measure_le (ρ := ρ) hBig.measurableSet hBigW
    have hPhysAC : bigFlat ≪ bigPhys := flat_absolutelyContinuous_weighted hρMeasure hρpos big
    have hHalfFlatLe : halfFlat ≤ bigFlat := Measure.restrict_mono hHalfBig le_rfl
    obtain ⟨cut, hCut, hCutNorm⟩ := l2_restriction (A := ad) hPhysLe
    let Gsmall : Lp Z 2 μ →L[ℝ] Lp ad 2 bigPhys := cut.comp G₀
    have hGsmall (b : Lp Z 2 μ) : (fun z : V => Gsmall b z) =ᵐ[bigPhys] fun z => G₀ b z :=
      hCut (G₀ b)
    have hReadFlat (b : Lp Z 2 μ) :
        (fun z : V => Gsmall b z) =ᵐ[bigFlat] fun z => G₀ b z := hPhysAC.ae_le (hGsmall b)
    have hReadBig (b : Lp Z 2 μ) :
        (fun z : Off => Gsmall b z.val) =ᵐ[bigCover] fun z => G₀ b z.val :=
      hBigInc.ae (hReadFlat b)
    have hGsmallRead (b : Lp Z 2 μ) :
        (fun z : Off => Gsmall b z.val) =ᵐ[bigCover] fun z => R₀ z (b (f (pc z))) :=
      (hReadBig b).trans (ae_mono hBigCoverLe (hG₀ b))
    have hGsmallCore (T : T0) (b : Lp Z 2 μ) (hb : (fun q => b q) =ᵐ[μ] coeff T) :
        (fun z : Off => Gsmall b z.val) =ᵐ[bigCover] fun z => C.fiberIsometry z
          (originalActualAdjointTensorPullback E J e f T (pc z) 0) :=
      (hReadBig b).trans (ae_mono hBigCoverLe (hG₀Core T b hb))
    have hFirstSmall : ∃ Cread > (0 : ℝ), ∀ x : X,
        let uG := Gsmall (x.val.ofLp 0);
        MemLp (fun z : V => uG z) 2 bigFlat ∧
        ∃ du : Fin 4 → Lp ad 2 bigFlat,
          (∀ i, (fun z : Off => du i z.val) =ᵐ[bigCover] fun z =>
            R₁ z i (x.val.ofLp 1 (f (pc z))) - B z.val (d i) (uG z.val)) ∧
          (∀ i (v : V → ad), ContDiff ℝ ∞ v → HasCompactSupport v →
            tsupport v ⊆ big \ AX →
            (∫ z : V, inner ℝ (du i z) (v z) ∂bigFlat) =
              -(∫ z : V, inner ℝ (uG z) (fderiv ℝ v z (d i)) ∂bigFlat)) ∧
          ‖uG‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ Cread * ‖x‖ ^ 2 := by
      obtain ⟨Cread, hCread, hEvery⟩ := hNativeRead
      refine ⟨Cread, hCread, fun x => ?_⟩
      obtain ⟨hMem, du, hDu, hIBP, hEnergy⟩ := hEvery x
      exact restrict_first_read hBigW hBigInc (G₀ (x.val.ofLp 0)) (Gsmall (x.val.ofLp 0))
        (hReadFlat _) (hCutNorm _) hMem du d (fun i z => R₁ z i (x.val.ofLp 1 (f (pc z))))
        (fun i z => B z (d i)) hDu hIBP hEnergy
    obtain ⟨cutJets, hCutJetsNorm, hCutJets, hRestrictWeak, hUnique⟩ :=
      OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
        rank W big hW hBig hBigW
    let ajetSmall : Fin 4 → List (Fin 4) → Lp F 2 bigFlat := fun i word => cutJets (ajet i word)
    have hAjetSmallWeak (i : Fin 4) : Weak big k (ajetSmall i) := by
      intro word j hword v hv hvC hvS
      exact hRestrictWeak k (ajet i)
        (fun word j hword v hTest => hAjetWeak i word j hword v hTest.1 hTest.2.1 hTest.2.2)
        word j hword v ⟨hv, hvC, hvS⟩
    have hAjetSmallRead (i : Fin 4) :
        (fun z : Off => ajetSmall i [] z.val) =ᵐ[bigCover] fun z =>
          ((S.weight (f (pc z)))⁻¹) • lith (C.fiberIsometry z
            (originalActualAdjointTensorPullback E J e f A (pc z)
              (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i)))) := by
      filter_upwards [hBigInc.ae (hCutJets (ajet i [])), ae_mono hBigCoverLe (hAjetRead i)] with z hCutZ hReadZ
      exact hCutZ.trans hReadZ

    obtain ⟨actual, hLocalWeak, hLocalRead, hAction⟩ :=
      atConnection n a ha f hSource hSmoothF hSmoothInv hIso hForward A aH DA model hAReal hASmooth
        X Y hX hY L₀ Nref Gsmall R₀ R₁ (fun z hz => hR₀ z (hBigW hz)) hGsmallRead hFirstSmall
        hGsmallCore hCore ajetSmall hAjetSmallWeak hAjetSmallRead
    have hActualSame (i : Fin 4) (word : Word) (hWord : word.length ≤ k) :
        cutJets (actualW i word) = actual i word := by
      have hSameZero : cutJets (actualW i []) = actual i [] := by
        apply Lp.ext
        apply (hBigRead (fun z => cutJets (actualW i []) z = actual i [] z)).mp
        filter_upwards [hBigInc.ae (hCutJets (actualW i [])),
          ae_mono hBigCoverLe (hActualRead i), hLocalRead i] with z hCutZ hGlobalZ hLocalZ
        exact hCutZ.trans (hGlobalZ.trans hLocalZ.symm)
      exact hUnique k k (actualW i) (actual i)
        (fun w j hw t ht => hActualWeak i w j hw t ht.1 ht.2.1 ht.2.2)
        (fun w j hw t ht => hLocalWeak i w j hw t ht.1 ht.2.1 ht.2.2) hSameZero word hWord hWord
    let massA : ℝ := ∑ i : Fin 4, mass big k (actual i)
    have hMassA : 0 ≤ massA :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hMassLe : massA ≤ M := by
      apply Finset.sum_le_sum
      intro i hi
      apply mass_le
      intro word hWord
      rw [← hActualSame i word hWord]
      exact (hCutJetsNorm _).trans (hActualNorm i word hWord)
    have hPertLe : Ddiff n * (massA + massA ^ 2) ≤ Cdiff n := by
      apply le_trans _ (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul_of_nonneg_left
        (add_le_add hMassLe (pow_le_pow_left₀ hMassA hMassLe 2)) (hDdiff n).le

    have hZeroBig : (fun z : Off => jets [] z.val) =ᵐ[bigCover]
        fun z => lith (Gsmall (x.val.ofLp 0) z.val) := by
      filter_upwards [hBigInc.ae hZeroSlot, hReadBig (x.val.ofLp 0)] with z hUz hReadZ
      exact hUz.trans (congrArg lith hReadZ.symm)
    obtain ⟨out, hOutWeak, _, hOutZero, hOutBound⟩ := hAction x jets hJets hZeroBig
    let b := ((L₀ - Nref) x).val.ofLp 0
    have hSameHalf : (fun z : Off => Gsmall b z.val) =ᵐ[halfCover] fun z => G₀ b z.val :=
      hHalfInc.ae (ae_mono hHalfFlatLe (hReadFlat b))
    have hOutCover : (fun z : Off => out [] z.val) =ᵐ[halfCover] fun z => lith (G₀ b z.val) := by
      rw [← hHalfCoverEq]
      refine hOutZero.trans ?_
      rw [hHalfCoverEq]
      exact hSameHalf.mono fun z hz => congrArg lith hz
    refine ⟨out, (hHalfRead (fun z => out [] z = lith (G₀ b z))).mp hOutCover, hOutWeak, ?_⟩
    intro word hWord
    have hSlot := hOutBound word.length word.get hWord
    rw [List.ofFn_get] at hSlot
    have hMass : 0 ≤ mass big (n.val+2) jets :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    exact hSlot.trans (mul_le_mul_of_nonneg_right hPertLe hMass)


  intro small x y hEquation uG fG uShift fShift huShift hfShift hPrimal J2 hJ2Zero hJ2Weak E₀ hE₀ hLow hJ2Energy
  have hGreen (v : V → ad) (hv : ContDiff ℝ ∞ v) (hvC : HasCompactSupport v) (hvS : tsupport v ⊆ W) :
      (∫ z : V, inner ℝ (uG z) (local_operator c lowerQ zeroQ v z) ∂phys) =
        ∫ z : V, inner ℝ (fG z) (v z) ∂phys := by
    have hPhysFlat : phys ≪ flat := withDensity_absolutelyContinuous _ _
    have hWPhys : ∀ᵐ z ∂phys, z ∈ W := hPhysFlat.ae_le (ae_restrict_mem hW.measurableSet)
    calc
      _ = ∫ z : V, inner ℝ (uG z) ((w z)^2 • Pcover (fun t => h t • v t) z) ∂phys := by
        apply integral_congr_ae
        filter_upwards [hWPhys] with z hz
        exact congrArg (inner ℝ (uG z))
          (reciprocal_operator_on hW c lower zero w hhW hInvW hv.contDiffOn hz).symm
      _ = _ := shifted_primal_to_reciprocal hW hρMeasure hρpos hwW hwWpos
        (P := Pcover) huShift hfShift hPrimal v ⟨hv, hvC, hvS⟩
  let yJet (word : List (Fin 4)) : Lp F 2 flat := lpProj (readForce word y)
  have hYWeak : Weak W (k-1) yJet := by
    exact projected_ordered_weak projF (fun word => readForce word y)
      (fun word j hword v hv hvC hvS => hWeakForce y word j hword v ⟨hv, hvC, hvS⟩)
  have hYZero : (fun z : V => yJet [] z) =ᵐ[flat] fun z => lith (G₀ (y.val.ofLp 0) z) := by
    let cert (q : P) := original_zero_readout_surjective E J g q (y.val.ofLp 0 q)
    let Ty : T0 := fun q => Classical.choose (cert q)
    have hTy (q : P) : y.val.ofLp 0 q = coeff Ty q := (Classical.choose_spec (cert q)).symm
    have hCoeffTy : (fun q => y.val.ofLp 0 q) =ᵐ[μ] coeff Ty := Eventually.of_forall hTy
    apply (hSameAxis (fun z => yJet [] z = lith (G₀ (y.val.ofLp 0) z))).mp
    filter_upwards [hIncQ.ae (ContinuousLinearMap.coeFn_compLpL projF (readForce [] y)),
      hReadForce y, hG₀Core Ty (y.val.ofLp 0) hCoeffTy, hWz] with z hProjZ hReadZ hGZ hz
    let v₀ (t : Fin 0) := ASDAdjoint.coverTangent ν C.chart z (d (Fin.elim0 t))
    let q := f (pc z)
    let pulled := originalActualAdjointTensorPullback E J e f Ty (pc z)
    have hSelected : projF (changeForce z (coeff Ty q)) = lith (C.fiberIsometry z (pulled v₀)) :=
      congrArg projF (hChangeForce z hz Ty)
    have hEmpty : v₀ = 0 := Subsingleton.elim _ _
    calc
      yJet [] z.val = projF (readForce [] y z.val) := hProjZ
      _ = projF (changeForce z (y.val.ofLp 0 q)) := congrArg projF hReadZ
      _ = projF (changeForce z (coeff Ty q)) := congrArg (fun b : Z => projF (changeForce z b)) (hTy q)
      _ = lith (C.fiberIsometry z (pulled v₀)) := hSelected
      _ = lith (C.fiberIsometry z (pulled 0)) := congrArg (fun v => lith (C.fiberIsometry z (pulled v))) hEmpty
      _ = _ := congrArg lith hGZ.symm
  let yEnergy : ℝ := ∑ j : Fin (k-1+1), ∫ q in target, ‖y.val.ofLp j q‖ ^ 2 ∂μ
  have hYnonneg : 0 ≤ yEnergy := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hHigh (word : List (Fin 4)) (hword : word.length ≤ k-1) : ‖yJet word‖ ^ 2 ≤ Dhi * yEnergy :=
    projected_energy lpProj (readForce word y) (hBoundForce word hword y)

  let energy := E₀ + Dhi * yEnergy
  have hEnergyLe : E₀ ≤ energy := le_add_of_nonneg_right (mul_nonneg hDhi hYnonneg)
  have hEnergy : 0 ≤ energy := hE₀.trans hEnergyLe
  have hUF := hLow.trans hEnergyLe
  have hSeedEnergy (word : Word) (hWord : word.length ≤ 2) : ‖J2 word‖ ^ 2 ≤ energy :=
    (hJ2Energy word hWord).trans hEnergyLe
  have hwEnergy (word : Word) (hWord : word.length ≤ k-1) : ‖yJet word‖ ^ 2 ≤ energy :=
    (hHigh word hWord).trans (le_add_of_nonneg_left hE₀)
  have hLift : energy ≤ Cenergy * (E₀ + yEnergy) := by
    rw [mul_add]
    exact add_le_add (by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Dhi) hE₀))
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Dhi) hYnonneg)


  have huNorm : ‖uG‖ ≤ Real.sqrt energy :=
    norm_le_sqrt_of_sq_le (norm_nonneg uG) hEnergy (by linarith only [hUF, sq_nonneg ‖fG‖])
  have hfNorm : ‖fG‖ ≤ Real.sqrt energy :=
    norm_le_sqrt_of_sq_le (norm_nonneg fG) hEnergy (by linarith only [hUF, sq_nonneg ‖uG‖])
  have hyNorm (word : Word) (hword : word.length ≤ k-1) : ‖yJet word‖ ≤ Real.sqrt energy :=
    norm_le_sqrt_of_sq_le (norm_nonneg (yJet word)) hEnergy (hwEnergy word hword)

  -- The perturbation is the same closed difference on the actual x.
  have hDiffLp : ((L₀ - Nref) x).val.ofLp 0 =
      (L₀ x).val.ofLp 0 - (Nref x).val.ofLp 0 := by
    rw [sub_apply]
    rfl
  have hNativeDifference :
      G₀ (y.val.ofLp 0) - G₀ (((L₀ - Nref) x).val.ofLp 0) = fG := by
    change G₀ (y.val.ofLp 0) - G₀ (((L₀ - Nref) x).val.ofLp 0) =
      G₀ ((Nref x).val.ofLp 0)
    rw [hDiffLp, map_sub, hEquation, sub_sub_cancel]

  have stage (n : ℕ) (hn : n ≤ k-1) :
      ∃ v : Word → Lp F 2 (Flat (ball (rad n))),
        ((fun z : V => v [] z) =ᵐ[Flat (ball (rad n))] fun z => lith (uG z)) ∧
        Weak (ball (rad n)) (n+2) v ∧
        (∀ word, word.length ≤ n+2 → ‖v word‖ ≤ bound n * Real.sqrt energy) := by
    induction n with
    | zero =>
      have hSub : ball (rad 0) ⊆ W :=
        Metric.ball_subset_ball ((hRadLe 0).trans hStartSeed)
      obtain ⟨v, hvW, hvRead, hvNorm⟩ := restrict_ordered_slots rank
        Metric.isOpen_ball Metric.isOpen_ball hSub 2 J2 hJ2Weak
      refine ⟨v, (hvRead []).trans (ae_mono (Measure.restrict_mono hSub le_rfl) hJ2Zero), hvW, ?_⟩
      intro word hword
      change ‖v word‖ ≤ 1 * Real.sqrt energy
      rw [one_mul]
      exact (hvNorm word).trans
        (norm_le_sqrt_of_sq_le (norm_nonneg (J2 word)) hEnergy (hSeedEnergy word hword))
    | succ n ih =>
      have hnlt : n < k-1 := by omega
      let i : Fin (k-1) := ⟨n, hnlt⟩
      obtain ⟨v, hv₀, hvW, hvNorm⟩ := ih (by omega)
      obtain ⟨q, hq₀, hqW, hqNorm⟩ := difference i x v hv₀ hvW
      have hMidSeed : mid n ≤ R := (hMidLe n).trans hStartSeed
      have hSub : ball (mid n) ⊆ W := Metric.ball_subset_ball hMidSeed
      obtain ⟨yMid, hyMidW, hyMidRead, hyMidNorm⟩ :=
        restrict_ordered_slots rank Metric.isOpen_ball Metric.isOpen_ball
          hSub (k-1) yJet hYWeak
      have hyMid₀ : (fun z : V => yMid [] z) =ᵐ[Flat (ball (mid n))]
          fun z => lith (G₀ (y.val.ofLp 0) z) :=
        (hyMidRead []).trans (ae_mono (Measure.restrict_mono hSub le_rfl) hYZero)

      -- Restrict the original higher RHS and subtract the local difference on exactly this measure.
      let source : Word → Lp F 2 (Flat (ball (mid n))) := fun word => yMid word - q word
      have hSourceW : Weak (ball (mid n)) (n+1) source := by
        apply ordered_subtract _ hqW
        intro word j hj test hs hc ht
        exact hyMidW word j (by omega) test hs hc ht
      have hSource₀ : (fun z : V => source [] z) =ᵐ[Flat (ball (mid n))] fun z => lith (fG z) :=
        subtract_same_zero_slot (hBallAC hMidSeed) lith _ _ fG hNativeDifference
          (yMid []) (q []) hyMid₀ hq₀
      have hInMass : mass (ball (rad n)) (n+2) v ≤
          wordCount (n+2) * (bound n * Real.sqrt energy) :=
        mass_le (n+2) v _ hvNorm
      have hQBound (word : Word) (hword : word.length ≤ n+1) :
          ‖q word‖ ≤ diffScale i (bound n) * Real.sqrt energy := by
        calc
          ‖q word‖ ≤ Cdiff i * mass (ball (rad n)) (n+2) v := hqNorm word hword
          _ ≤ Cdiff i * (wordCount (n+2) * (bound n * Real.sqrt energy)) :=
            mul_le_mul_of_nonneg_left hInMass (hCdiff i).le
          _ = _ := by dsimp only [diffScale, i]; ring
      have hSourceNorm (word : Word) (hword : word.length ≤ n+1) :
          ‖source word‖ ≤ (1 + diffScale i (bound n)) * Real.sqrt energy := by
        calc
          ‖source word‖ ≤ ‖yMid word‖ + ‖q word‖ := norm_sub_le _ _
          _ ≤ Real.sqrt energy + diffScale i (bound n) * Real.sqrt energy :=
            add_le_add ((hyMidNorm word).trans (hyNorm word (by omega))) (hQBound word hword)
          _ = _ := by ring
      have hSourceMass := mass_le (n+1) source _ hSourceNorm
      have hSourceForGain (word : Word) (j : Fin 4) (hj : word.length < n+1)
          (test : V → F) (ht : ContDiff ℝ ∞ test ∧ HasCompactSupport test ∧
            tsupport test ⊆ ball (mid n)) := hSourceW word j hj test ht.1 ht.2.1 ht.2.2
      obtain ⟨next, hNext₀, hNextW, hNextNorm⟩ :=
        elliptic i uG fG hGreen source hSource₀ hSourceForGain
      have hStep : bound (n+1) = stepScale i (bound n) := by
        change (if h' : n < k-1 then stepScale ⟨n, h'⟩ (bound n) else 1) = _
        rw [dite_eq_left hnlt]
      rw [hRadSucc]
      refine ⟨next, hNext₀, ?_, ?_⟩
      · intro word j hj test hs hc ht
        exact hNextW word j hj test ⟨hs, hc, ht⟩
      · intro word hword
        rw [hStep]
        have hGainNorm := hNextNorm word.length word.get hword
        rw [List.ofFn_get] at hGainNorm
        calc
          ‖next word‖ ≤ Ce i * (‖uG‖ + ‖fG‖ + mass (ball (mid n)) (n+1) source) := hGainNorm
          _ ≤ Ce i * (Real.sqrt energy + Real.sqrt energy +
                wordCount (n+1) * ((1 + diffScale i (bound n)) * Real.sqrt energy)) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add huNorm hfNorm) hSourceMass) (hCe i).le
          _ = _ := by dsimp only [stepScale, i]; ring

  obtain ⟨out, hout₀, houtW, houtNorm⟩ := stage (k-1) le_rfl
  have hOrder : k - 1 + 2 = k + 1 := by omega
  rw [hOrder] at houtW houtNorm
  refine ⟨out, hout₀, houtW, ?_⟩
  intro word hword
  have hSq := (sq_le_sq₀ (norm_nonneg (out word)) (mul_nonneg (hBound _).le (Real.sqrt_nonneg _))).mpr
    (houtNorm word hword)
  have hStageSq : ‖out word‖ ^ 2 ≤ D * energy := by
    simpa only [D, mul_pow, Real.sq_sqrt hEnergy] using hSq
  calc
    _ ≤ D * energy := hStageSq
    _ ≤ D * (Cenergy * (E₀ + yEnergy)) := mul_le_mul_of_nonneg_left hLift (sq_nonneg _)
    _ = (D * Cenergy) * (E₀ + yEnergy) := (mul_assoc _ _ _).symm



end KnotHolonomy.ProofExecution20261113.OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow
