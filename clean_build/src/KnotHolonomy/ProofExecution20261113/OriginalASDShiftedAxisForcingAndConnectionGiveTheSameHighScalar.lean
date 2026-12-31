import KnotHolonomy.ProofExecution20261113.OriginalASDSameSingularChartSuppliesItsActualDifferenceAtEveryNestedRadius
import KnotHolonomy.ProofExecution20261113.OriginalASDSingularEndSameNativeScalarGainsItsFullOrderedHighWindow
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDShiftedAxisForcingAndConnectionGiveTheSameHighScalar

universe u

private abbrev Coords := Model 4

private abbrev flatMeasure (W : Set Coords) : Measure Coords :=
  (volume : Measure Coords).restrict W

private abbrev direction (i : Fin 4) : Coords := EuclideanSpace.single i (1 : ℝ)

private abbrev Cover (ρ : Coords → ℝ) (Off W : Set Coords) : Measure Off :=
  (((volume : Measure Coords).comap (Subtype.val : Off → Coords)).withDensity
    (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W)

private abbrev OrderedWeak {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Set Coords) (k : ℕ) (jet : List (Fin 4) → Lp F 2 (flatMeasure W)) : Prop :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : Coords → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
      (∫ z : Coords, inner ℝ (jet (i :: word) z) (v z) ∂flatMeasure W) =
        -(∫ z : Coords, inner ℝ (jet word z) (fderiv ℝ v z (direction i)) ∂flatMeasure W)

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
    (L : A →L[ℝ] F) {W : Set Coords} {k : ℕ} (jet : List (Fin 4) → Lp A 2 (flatMeasure W))
    (hJet : OrderedWeak W k jet) :
    OrderedWeak W k (fun word => L.compLpL 2 (flatMeasure W) (jet word)) := by
  intro word i hword v hv hComp hSupp
  let test : Coords → A := L.adjoint ∘ v
  have hTest : ContDiff ℝ ∞ test := L.adjoint.contDiff.comp hv
  have hTestComp : HasCompactSupport test := hComp.comp_left L.adjoint.map_zero
  have hTestSupp : tsupport test ⊆ W := (tsupport_comp_subset L.adjoint.map_zero v).trans hSupp
  have hDeriv (z : Coords) : fderiv ℝ test z (direction i) = L.adjoint (fderiv ℝ v z (direction i)) :=
    DFunLike.congr_fun ((L.adjoint.hasFDerivAt.comp z
      (hv.differentiable (by simp) z).hasFDerivAt).fderiv) _
  have pair (j : List (Fin 4)) (q : Coords → F) :
      (∫ z : Coords, inner ℝ ((L.compLpL 2 (flatMeasure W) (jet j)) z) (q z) ∂flatMeasure W) =
        ∫ z : Coords, inner ℝ (jet j z) (L.adjoint (q z)) ∂flatMeasure W := by
    apply integral_congr_ae
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L (jet j)] with z hz
    rw [hz, L.adjoint_inner_right]
  rw [pair, pair]
  simp only [← hDeriv]
  exact hJet word i hword test hTest hTestComp hTestSupp

/-- AE reads in the actual punctured density agree with AE reads on the full flat ball. -/
private theorem same_axis_ae {ρ : Coords → ℝ} (hρ : Measurable ρ) (hρpos : ∀ x, 0 < ρ x)
    {Off W : Set Coords} (hOff : MeasurableSet Off) (hW : MeasurableSet W)
    (hConull : ∀ᵐ z ∂flatMeasure W, z ∈ Off) :
    Measure.QuasiMeasurePreserving (Subtype.val : Off → Coords) (Cover ρ Off W) (flatMeasure W) ∧
    ∀ p : Coords → Prop, (∀ᵐ z : Off ∂Cover ρ Off W, p z.val) ↔ ∀ᵐ z ∂flatMeasure W, p z := by
  let inc : Off → Coords := Subtype.val
  let ν := (flatMeasure W).comap inc
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff
  have hPush : MeasurePreserving inc ν (flatMeasure W) := by
    refine ⟨hEmb.measurable, ?_⟩
    change Measure.map (Subtype.val : Off → Coords) ((flatMeasure W).comap Subtype.val) = flatMeasure W
    rw [map_comap_subtype_coe hOff, Measure.restrict_eq_self_of_ae_mem hConull]
  have hDensity : Cover ρ Off W = ν.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    dsimp only [Cover, ν, flatMeasure]
    rw [restrict_withDensity (hW.preimage hEmb.measurable), ← hEmb.comap_restrict]
  have hToFlat : Cover ρ Off W ≪ ν := hDensity.symm ▸ withDensity_absolutelyContinuous _ _
  have hFromFlat : ν ≪ Cover ρ Off W := by
    rw [hDensity]
    apply withDensity_absolutelyContinuous' ((hρ.comp hEmb.measurable).ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρpos z.val)).ne'
  refine ⟨hPush.quasiMeasurePreserving.mono_left hToFlat, fun p => ?_⟩
  have hAE : (∀ᵐ z : Off ∂ν, p z.val) ↔ ∀ᵐ z ∂flatMeasure W, p z := by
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
          ∀ (x₀ : V) (R : ℝ), 0 < R → Metric.closedBall x₀ R ⊆ U ∩ openBox →
            let W := Metric.ball x₀ R;
            ∀ (q₀ : P) (O : Set P), IsOpen O →
              O ⊆ region e ∩ (originalComplementAdaptedChart G C.chart q₀).target →
              (∀ z : Off, z.val ∈ closure W → pc z ∈ O) →
            ∀ w : V → ℝ, ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
              (∀ z : Off, w z.val = S.weight (pc z)) →
              let flat := vol.restrict W;
              let phys := (vol.restrict U).withDensity (fun z => ENNReal.ofReal (ρ z));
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

                          ∀ (lower : Fin 4 → V → ad →L[ℝ] ad) (zero : V → ad →L[ℝ] ad),
                            (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
                            let Pstar := fun (v : V → ad) (z : V) =>
                              -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat Matrix.inv (gram z)) i j) •
                                fderiv ℝ (fun y => fderiv ℝ v y (d j)) z (d i)) +
                                (∑ i : Fin 4, lower i z (fderiv ℝ v z (d i))) + zero z (v z);
                            ∃ (rFinal D : ℝ), 0 < rFinal ∧ rFinal ≤ R ∧ 0 < D ∧
                              let small := Metric.ball x₀ rFinal;
                              ∀ (x : X) (y : Xh (k-1)), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                                let uG := G₀ (x.val.ofLp 0);
                                let fG := G₀ ((Nref x).val.ofLp 0);
                                (∀ v : V → ad, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
                                  (∫ z : V, inner ℝ (uG z) (Pstar v z) ∂phys) =
                                    ∫ z : V, inner ℝ (fG z) (v z) ∂phys) →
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
theorem the_actual_shifted_axis_equation_gives_the_same_high_scalar_and_local_energy :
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
    OriginalASDSameSingularChartSuppliesItsActualDifferenceAtEveryNestedRadius.the_same_original_singular_read_gives_the_nested_laplacian_difference_family
      S hGeom hWeight hk reducible hRegular region readTime hRegion hTime e s
  refine ⟨B, gc, hConn, hMetric, ?_⟩
  intro gram _Γ
  refine ⟨hFixed.1, ?_⟩
  intro x₀ R hR hClosed W q₀ O hO hOsub hPCO w hw hwPos hwRead flat phys mZ k Z Z1 T0 T1 JR Native Sob
    Core2 jet2 coeff a ha f tail hSource hTarget hSmoothF hSmoothInv hIso hForward push target hPush _κ _factor
    A aH DA model hAReal hASmooth XA hXA X Y hX hY Xh hXh hX2 hX0 L₀ Nref G₀ R₀ R₁ AX
    hR₀ hG₀ hNativeRead hG₀Core hCore lower zero hLower hZero Pstar
  subst X
  subst Y
  have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed.trans inter_subset_left
  have hCompactW : IsCompact (closure W) := (isCompact_closedBall x₀ R).closure_of_subset Metric.ball_subset_closedBall
  have hClWU : closure W ⊆ U := (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall).trans hClosedU
  have hWU : W ⊆ U := subset_closure.trans hClWU
  have hW : IsOpen W := Metric.isOpen_ball
  have hOff : MeasurableSet Off := C.offAxis_open.measurableSet
  have hOffEq : Off = U \ AX := original_off_axis_source_eq ν C.chart
  have hConull : ∀ᵐ z ∂flat, z ∈ Off := by
    filter_upwards [ae_restrict_mem hW.measurableSet, ae_restrict_of_ae (μ := vol) (s := W)
      original_normal_axis_ae_nonzero] with z hz hn
    rw [hOffEq]
    exact ⟨hWU hz, hn⟩
  have hρ : Measurable ρ :=
    (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable
  have hρpos : ∀ z, 0 < ρ z := original_cone_volume_density_pos hν (S.metricData.surfaceMetrics s)
  obtain ⟨hIncQ, hSameAxis⟩ := same_axis_ae hρ hρpos hOff hW.measurableSet hConull
  have hWz : ∀ᵐ z : Off ∂mZ, z.val ∈ W :=
    ae_restrict_mem (hW.measurableSet.preimage (MeasurableEmbedding.subtype_coe hOff).measurable)
  have hRegPC (z : Off) (hz : z.val ∈ W) : pc z ∈ region e :=
    (hOsub (hPCO z (subset_closure hz))).1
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
  let originalJets :=
    OriginalASDActualEndShiftReadsHigherForcingAndConnectionOnItsAxisCover.the_actual_end_shift_reads_the_same_higher_forcing_and_connection_in_the_fixed_axis_chart
      S hGeom reducible hRegular hFrames region readTime hRegionOpen hRegion hTime hν
      e s q₀ O W hO hOsub hW hCompactW hClWU hPCO
  obtain ⟨_, _, hConnectionRead⟩ := originalJets 1 k (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨changeA, hChangeA, hConnectionSlots⟩ :=
    hConnectionRead a ha f hSource hTarget hSmoothF hSmoothInv hIsoRegion hForward hPush
  obtain ⟨readA, hReadA, _, _, hWeakA, _⟩ := hConnectionSlots XA hXA
  obtain ⟨Dforce, hDforce, hScalarRead⟩ := originalJets 0 (k-1) (Or.inl ⟨rfl, rfl⟩)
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
  let projA (i : Fin 4) : EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 1) →L[ℝ] F :=
    directionRead (fun j => (fun _ => i, j))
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
  have hDifference := hFixed.2 x₀ R hR hClosed hRegPC w hw hwPos hwRead
    a ha f hSource hSmoothF hSmoothInv hIso hForward A aH DA model hAReal hASmooth
    (Xh 2) (Xh 0) hX hY L₀ Nref G₀ R₀ R₁ hR₀ hG₀ hNativeRead hG₀Core hCore ajet hAjetWeak hAjetRead
  have hx₀ : x₀ ∈ U := hClosedU (Metric.mem_closedBall_self hR.le)
  obtain ⟨rFinal, D, hrFinal, hrLe, hD, hRegularize⟩ :=
    OriginalASDSingularEndSameNativeScalarGainsItsFullOrderedHighWindow.the_same_actual_singular_end_low_solution_has_its_high_native_window_arrays
      S hν hGeom s x₀ hx₀ gram lower zero hFixed.1.1 hFixed.1.2 hLower hZero hk Xh hXh L₀ Nref G₀ R hR hClosedU
      (fun r hr hrR j hj hjk => by
        obtain ⟨_, _, hNested⟩ := hDifference r hr hrR
        obtain ⟨D, hD, hOrder⟩ := hNested j hj hjk
        exact ⟨D, hD, fun x jets hZero hWeak => hOrder x jets hWeak hZero⟩)
  let projF : EuclideanSpace ℝ (TensorHSReadout.Index 4 rank 0) →L[ℝ] F :=
    directionRead (fun j => (fun t : Fin 0 => Fin.elim0 t, j))
  let lpProj := projF.compLpL 2 flat
  let Dhi := ‖lpProj‖ ^ 2 * Dforce
  have hDhi : 0 ≤ Dhi := mul_nonneg (sq_nonneg _) hDforce.le
  let Cenergy := max 1 Dhi
  have hCenergy : 0 < Cenergy := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨rFinal, D * Cenergy, hrFinal, hrLe, mul_pos hD hCenergy, ?_⟩
  intro small x y hEquation uG fG hGreen J2 hJ2Zero hJ2Weak E₀ hE₀ hLow hJ2Energy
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
  have hEnergyLe : E₀ ≤ E₀ + Dhi * yEnergy := le_add_of_nonneg_right (mul_nonneg hDhi hYnonneg)
  obtain ⟨out, hOutZero, hOutWeak, hOutEnergy⟩ :=
    hRegularize x y hEquation hGreen J2 yJet hJ2Zero hJ2Weak hYZero hYWeak
      (E₀ + Dhi * yEnergy) (hE₀.trans hEnergyLe) (hLow.trans hEnergyLe)
      (fun word hword => (hJ2Energy word hword).trans hEnergyLe)
      (fun word hword => (hHigh word hword).trans (le_add_of_nonneg_left hE₀))
  refine ⟨out, hOutZero, hOutWeak, fun word hword => (hOutEnergy word hword).trans ?_⟩
  have hLift : E₀ + Dhi * yEnergy ≤ Cenergy * (E₀ + yEnergy) := by
    rw [mul_add]
    exact add_le_add (by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Dhi) hE₀))
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Dhi) hYnonneg)
  calc
    D * (E₀ + Dhi * yEnergy) ≤ D * (Cenergy * (E₀ + yEnergy)) := mul_le_mul_of_nonneg_left hLift hD.le
    _ = (D * Cenergy) * (E₀ + yEnergy) := (mul_assoc _ _ _).symm

end KnotHolonomy.ProofExecution20261113.OriginalASDShiftedAxisForcingAndConnectionGiveTheSameHighScalar
