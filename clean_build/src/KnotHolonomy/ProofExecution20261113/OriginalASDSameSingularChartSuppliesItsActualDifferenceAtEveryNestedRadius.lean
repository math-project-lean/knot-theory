import KnotHolonomy.ProofExecution20261113.OriginalASDAxisEndReferenceDifferenceAndNativeReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover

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
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameSingularChartSuppliesItsActualDifferenceAtEveryNestedRadius

universe u

private abbrev Coords := Model 4

private abbrev flatMeasure (O : Set Coords) : Measure Coords :=
  (volume : Measure Coords).restrict O

private abbrev weightedMeasure (ρ : Coords → ℝ) (O : Set Coords) : Measure Coords :=
  (flatMeasure O).withDensity fun z => ENNReal.ofReal (ρ z)

private abbrev coverMeasure (ρ : Coords → ℝ) (Off O : Set Coords) : Measure Off :=
  (((volume : Measure Coords).comap (Subtype.val : Off → Coords)).withDensity
    (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' O)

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
    simp only [weightedMeasure, flatMeasure, restrict_withDensity hO,
      Measure.restrict_restrict_of_subset hOP]
  rw [hEq]
  exact Measure.restrict_le_self

private theorem flat_absolutelyContinuous_weighted {ρ : Coords → ℝ} (hρ : Measurable ρ)
    (hρPos : ∀ z, 0 < ρ z) (O : Set Coords) : flatMeasure O ≪ weightedMeasure ρ O := by
  apply withDensity_absolutelyContinuous' hρ.ennreal_ofReal.aemeasurable
  exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρPos z)).ne'

/-- The original positive density and conull off-axis chart preserve exactly the flat AE reads. -/
private theorem off_axis_reads {ρ : Coords → ℝ} (hρ : Measurable ρ) (hρPos : ∀ z, 0 < ρ z)
    {Off O : Set Coords} (hOff : MeasurableSet Off) (hO : MeasurableSet O)
    (hCover : ∀ᵐ z ∂flatMeasure O, z ∈ Off) :
    Measure.QuasiMeasurePreserving (Subtype.val : Off → Coords) (coverMeasure ρ Off O) (flatMeasure O) ∧
    ∀ p : Coords → Prop, (∀ᵐ z : Off ∂coverMeasure ρ Off O, p z.val) ↔ ∀ᵐ z ∂flatMeasure O, p z := by
  let inc : Off → Coords := Subtype.val
  let ν := (flatMeasure O).comap inc
  have hEmb : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff
  have hν : MeasurePreserving inc ν (flatMeasure O) := by
    refine ⟨hEmb.measurable, ?_⟩
    change Measure.map (Subtype.val : Off → Coords) ((flatMeasure O).comap Subtype.val) = flatMeasure O
    rw [map_comap_subtype_coe hOff, Measure.restrict_eq_self_of_ae_mem hCover]
  have hDensity : coverMeasure ρ Off O = ν.withDensity (fun z => ENNReal.ofReal (ρ z.val)) := by
    dsimp only [coverMeasure, ν, flatMeasure]
    rw [restrict_withDensity (hO.preimage hEmb.measurable), ← hEmb.comap_restrict]
  have hWeighted : coverMeasure ρ Off O ≪ ν := hDensity.symm ▸ withDensity_absolutelyContinuous _ _
  have hUnweighted : ν ≪ coverMeasure ρ Off O := by
    rw [hDensity]
    apply withDensity_absolutelyContinuous' ((hρ.comp hEmb.measurable).ennreal_ofReal.aemeasurable)
    exact Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hρPos z.val)).ne'
  refine ⟨hν.quasiMeasurePreserving.mono_left hWeighted, fun p => ?_⟩
  have hMap : (∀ᵐ z : Off ∂ν, p z.val) ↔ ∀ᵐ z ∂flatMeasure O, p z := by
    rw [← hν.map_eq]
    exact hEmb.ae_map_iff.symm
  exact ⟨fun h => hMap.mp (hUnweighted.ae_le h), fun h => hWeighted.ae_le (hMap.mpr h)⟩

/-- A test supported in the smaller set pairs against the same integral in either flat measure. -/
private theorem restrict_pairing {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {O P : Set Coords} (hOP : O ⊆ P) {f g v : Coords → A}
    (hfg : f =ᵐ[flatMeasure O] g) (hv : tsupport v ⊆ O) :
    (∫ z : Coords, inner ℝ (f z) (v z) ∂flatMeasure O) =
      ∫ z : Coords, inner ℝ (g z) (v z) ∂flatMeasure P := by
  calc
    _ = ∫ z : Coords, inner ℝ (g z) (v z) ∂flatMeasure O := by
      exact integral_congr_ae (hfg.mono fun z hz => congrArg (fun w => inner ℝ w (v z)) hz)
    _ = _ := by
      have hEq := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := flatMeasure P)
        (s := O) (f := fun z => inner ℝ (g z) (v z)) fun z hz => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hv h)), inner_zero_right]
      rw [flatMeasure, Measure.restrict_restrict_of_subset hOP] at hEq
      exact hEq

/-- Both the original first derivative representative and its punctured integration by parts
survive restriction to the smaller ball, with the same first-read energy constant. -/
private theorem restrict_first_read {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {ρ : Coords → ℝ} {Off O P Axis : Set Coords} (hOP : O ⊆ P)
    (hInc : Measure.QuasiMeasurePreserving (Subtype.val : Off → Coords)
      (coverMeasure ρ Off O) (flatMeasure O))
    {μ ν : Measure Coords} (u : Lp A 2 μ) (uSmall : Lp A 2 ν)
    (hSame : (fun z => uSmall z) =ᵐ[flatMeasure O] fun z => u z)
    (hNorm : ‖uSmall‖ ≤ ‖u‖) (hMem : MemLp (fun z => u z) 2 (flatMeasure P))
    (du : Fin 4 → Lp A 2 (flatMeasure P))
    (dir : Fin 4 → Coords) (first : Fin 4 → Off → A) (connection : Fin 4 → Coords → A → A)
    (hRead : ∀ i, (fun z : Off => du i z.val) =ᵐ[coverMeasure ρ Off P]
      fun z => first i z - connection i z.val (u z.val))
    (hIBP : ∀ i (v : Coords → A), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ P \ Axis →
      (∫ z : Coords, inner ℝ (du i z) (v z) ∂flatMeasure P) =
        -(∫ z : Coords, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂flatMeasure P))
    {M : ℝ} (hEnergy : ‖u‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ M) :
    MemLp (fun z => uSmall z) 2 (flatMeasure O) ∧
    ∃ duSmall : Fin 4 → Lp A 2 (flatMeasure O),
      (∀ i, (fun z : Off => duSmall i z.val) =ᵐ[coverMeasure ρ Off O]
        fun z => first i z - connection i z.val (uSmall z.val)) ∧
      (∀ i (v : Coords → A), ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O \ Axis →
        (∫ z : Coords, inner ℝ (duSmall i z) (v z) ∂flatMeasure O) =
          -(∫ z : Coords, inner ℝ (uSmall z) (fderiv ℝ v z (dir i)) ∂flatMeasure O)) ∧
      ‖uSmall‖ ^ 2 + (∑ i : Fin 4, ‖duSmall i‖ ^ 2) ≤ M := by
  have hFlatLe : flatMeasure O ≤ flatMeasure P := Measure.restrict_mono hOP le_rfl
  have hCoverLe : coverMeasure ρ Off O ≤ coverMeasure ρ Off P :=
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
      _ = ∫ z : Coords, inner ℝ (du i z) (v z) ∂flatMeasure P := restrict_pairing hOP (hCut (du i)) hSuppO
      _ = -(∫ z : Coords, inner ℝ (u z) (fderiv ℝ v z (dir i)) ∂flatMeasure P) :=
        hIBP i v hSmooth hCompact hSuppP
      _ = _ := congrArg Neg.neg (restrict_pairing hOP hSame hDerivSupp).symm
  · exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hNorm 2)
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hCutNorm (du i)) 2)).trans hEnergy

set_option linter.unusedVariables false in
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
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → 4 ≤ S.order →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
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
            (∀ z : Off, z.val ∈ W → pc z ∈ region e) →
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
                      f.source = region e →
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
                      let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
                      let factor := Real.exp (κ * a);
                      ∀ (A : T1) (aH : Sob 1 k)
                        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref A))
                        (model : ASDAdjoint.ModelIdentification),
                        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 k S.weight aH A →
                        CovariantSobolev.SmoothTensor ad A →
                        ∀ (X : Submodule ℝ (JR 0 2)) (Y : Submodule ℝ (JR 0 0)),
                          (X : Set (JR 0 2)) = Native 0 2 → (Y : Set (JR 0 0)) = Native 0 0 →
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
                          ∀ (ajet : Fin 4 → List (Fin 4) → Lp F 2 flat),
                            (∀ i, Weak W k (ajet i)) →
                            (∀ i, (fun z : Off => ajet i [] z.val) =ᵐ[mZ] fun z =>
                              ((S.weight (f (pc z)))⁻¹) • lith (C.fiberIsometry z
                                (originalActualAdjointTensorPullback E J e f A (pc z)
                                  (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i))))) →
                            ∀ (radius : ℝ), 0 < radius → radius ≤ R →
                              let big := Metric.ball x₀ radius;
                              let half := Metric.ball x₀ (radius/2);
                              let bigFlat := vol.restrict big;
                              let halfFlat := vol.restrict half;
                              let bigPhys := bigFlat.withDensity (fun z => ENNReal.ofReal (ρ z));
                              let mass := fun (j : ℕ) (v : List (Fin 4) → Lp F 2 bigFlat) =>
                                ∑ l : Fin (j+1), ∑ t : Fin l.val → Fin 4, ‖v (List.ofFn t)‖;
                              ∃ Gsmall : Lp Z 2 μ →L[ℝ] Lp ad 2 bigPhys,
                                (∀ z : Lp Z 2 μ, (fun p : V => Gsmall z p) =ᵐ[bigPhys] fun p => G₀ z p) ∧
                                ∀ j : ℕ, 1 ≤ j → j+1 ≤ k →
                                  ∃ D > (0 : ℝ), ∀ (x : X) (u : List (Fin 4) → Lp F 2 bigFlat),
                                    Weak big (j+1) u →
                                    ((fun z : V => u [] z) =ᵐ[bigFlat] fun z => lith (G₀ (x.val.ofLp 0) z)) →
                                    ∃ out : List (Fin (4)) → Lp F 2 halfFlat,
                                      ((fun z : V => out [] z) =ᵐ[halfFlat] fun z =>
                                        lith (G₀ (((L₀ - Nref) x).val.ofLp 0) z)) ∧
                                      Weak half j out ∧
                                      (∀ word, word.length ≤ j → ‖out word‖ ≤ D * mass (j+1) u)

set_option linter.style.haveILetI false in
theorem the_same_original_singular_read_gives_the_nested_laplacian_difference_family :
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
  intro E J g Aref Dref μ ad endMap hGeom hWeight hk reducible hRegular region readTime hRegion hTime
    V rank F d vol lith Weak e s C U Off inc pc ρ openBox Mat _I
  obtain ⟨B, gc, hB, hMetric, hFixed⟩ :=
    OriginalASDAxisEndReferenceDifferenceAndNativeReturn.the_same_axis_weak_hessian_perturbation_is_the_actual_transported_closed_difference
      S hGeom hWeight hk reducible hRegular region readTime hRegion hTime e s
  refine ⟨B, gc, hB, hMetric, ?_⟩
  intro _gram _Γ
  refine ⟨hFixed.1, ?_⟩
  intro x₀ R hR hClosed W hSupport w hw hwPos hwRead flat phys mZ k Z Z1 T0 T1 JR Native Sob
    Core2 jet2 coeff a ha f hSource hSmoothF hSmoothInv hIso hForward _κ _factor
    A aH DA model hAReal hASmooth X Y hX hY L₀ Nref G₀ R₀ R₁ AX
    hR₀ hG₀ hNativeRead hG₀Core hCore ajet hAjetWeak hAjetRead
    radius hr hrR big half bigFlat halfFlat bigPhys mass
  have hW : IsOpen W := Metric.isOpen_ball
  have hBig : IsOpen big := Metric.isOpen_ball
  have hHalf : IsOpen half := Metric.isOpen_ball
  have hBigW : big ⊆ W := Metric.ball_subset_ball hrR
  have hHalfBig : half ⊆ big := Metric.ball_subset_ball (show radius / 2 ≤ radius by linarith)
  have hWU : W ⊆ U := (Metric.ball_subset_closedBall.trans hClosed).trans inter_subset_left
  have hBigU : big ⊆ U := hBigW.trans hWU
  have hOff : MeasurableSet Off := C.offAxis_open.measurableSet
  have hOffEq : Off = U \ AX := original_off_axis_source_eq ν C.chart
  have hρ : Measurable ρ :=
    (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable
  have hρPos : ∀ z, 0 < ρ z :=
    original_cone_volume_density_pos C.positive_order (S.metricData.surfaceMetrics s)
  have hConull {O : Set V} (hO : MeasurableSet O) (hOU : O ⊆ U) :
      ∀ᵐ z ∂flatMeasure O, z ∈ Off := by
    filter_upwards [ae_restrict_mem hO, ae_restrict_of_ae (μ := vol) (s := O)
      original_normal_axis_ae_nonzero] with z hz hza
    rw [hOffEq]
    exact ⟨hOU hz, hza⟩
  obtain ⟨hBigInc, hBigRead⟩ := off_axis_reads hρ hρPos hOff hBig.measurableSet
    (hConull hBig.measurableSet hBigU)
  obtain ⟨hHalfInc, hHalfRead⟩ := off_axis_reads hρ hρPos hOff hHalf.measurableSet
    (hConull hHalf.measurableSet (hHalfBig.trans hBigU))
  let bigCover := coverMeasure ρ Off big
  let halfCover := coverMeasure ρ Off half
  have hBigCoverLe : bigCover ≤ mZ := Measure.restrict_mono (preimage_mono hBigW) le_rfl
  have hHalfCoverEq : bigCover.restrict (inc ⁻¹' half) = halfCover :=
    Measure.restrict_restrict_of_subset (preimage_mono hHalfBig)
  have hPhysLe : bigPhys ≤ phys := weighted_measure_le (ρ := ρ) hBig.measurableSet hBigU
  have hPhysAC : bigFlat ≪ bigPhys := flat_absolutelyContinuous_weighted hρ hρPos big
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
  obtain ⟨cutJets, _, hCutJets, hRestrictWeak, _⟩ :=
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
  refine ⟨Gsmall, hGsmall, ?_⟩
  intro j _hj hjk
  have hRadiusHalf : 0 < radius / 2 := by linarith
  have hHalfMiddle : radius / 2 < 3 * radius / 4 := by linarith
  have hMiddleBig : 3 * radius / 4 < radius := by linarith
  have hClosedBig : Metric.closedBall x₀ radius ⊆ U ∩ openBox :=
    (Metric.closedBall_subset_closedBall hrR).trans hClosed
  obtain ⟨_, _, _, _, _, hAtOrder⟩ :=
    hFixed.2 x₀ radius (3 * radius / 4) (radius / 2) hRadiusHalf hHalfMiddle hMiddleBig hClosedBig
      (fun z hz => hSupport z (hBigW hz)) w hw hwPos hwRead
  obtain ⟨D, hD, hAtConnection⟩ := hAtOrder j hjk
  obtain ⟨actual, _, _, hAction⟩ :=
    hAtConnection a ha f hSource hSmoothF hSmoothInv hIso hForward A aH DA model hAReal hASmooth
      X Y hX hY L₀ Nref Gsmall R₀ R₁ (fun z hz => hR₀ z (hBigW hz)) hGsmallRead hFirstSmall
      hGsmallCore hCore ajetSmall hAjetSmallWeak hAjetSmallRead
  let massA : ℝ := ∑ i : Fin 4, ∑ l : Fin (k + 1), ∑ t : Fin l.val → Fin 4,
    ‖actual i (List.ofFn t)‖
  have hMassA : 0 ≤ massA :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hCoeff : 0 ≤ D * (massA + massA ^ 2) :=
    mul_nonneg hD.le (add_nonneg hMassA (sq_nonneg _))
  refine ⟨D * (massA + massA ^ 2) + 1, by linarith, ?_⟩
  intro x u hu hZero
  have hZeroBig : (fun z : Off => u [] z.val) =ᵐ[bigCover]
      fun z => lith (Gsmall (x.val.ofLp 0) z.val) := by
    filter_upwards [hBigInc.ae hZero, hReadBig (x.val.ofLp 0)] with z hUz hReadZ
    exact hUz.trans (congrArg lith hReadZ.symm)
  obtain ⟨out, hOutWeak, _, hOutZero, hOutBound⟩ := hAction x u hu hZeroBig
  let b := ((L₀ - Nref) x).val.ofLp 0
  have hSameHalf : (fun z : Off => Gsmall b z.val) =ᵐ[halfCover] fun z => G₀ b z.val :=
    hHalfInc.ae (ae_mono hHalfFlatLe (hReadFlat b))
  have hOutCover : (fun z : Off => out [] z.val) =ᵐ[halfCover] fun z => lith (G₀ b z.val) := by
    rw [← hHalfCoverEq]
    refine hOutZero.trans ?_
    rw [hHalfCoverEq]
    exact hSameHalf.mono fun z hz => congrArg lith hz
  refine ⟨out, (hHalfRead (fun z => out [] z = lith (G₀ b z))).mp hOutCover, hOutWeak, ?_⟩
  intro word hword
  have hWord : List.ofFn (fun i : Fin word.length => word.get i) = word := List.ofFn_getElem
  have hSlot := hOutBound word.length (fun i => word.get i) hword
  rw [hWord] at hSlot
  have hMass : 0 ≤ mass (j + 1) u :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact hSlot.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hMass)

end KnotHolonomy.ProofExecution20261113.OriginalASDSameSingularChartSuppliesItsActualDifferenceAtEveryNestedRadius
