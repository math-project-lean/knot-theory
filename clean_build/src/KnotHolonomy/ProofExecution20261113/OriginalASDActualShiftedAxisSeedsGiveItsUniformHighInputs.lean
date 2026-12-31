import KnotHolonomy.ProofExecution20261113.OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisMovedScalarReturnsItsSameSupportedNativePiece
import KnotHolonomy.ProofExecution20261113.OriginalASDAxisSeedRestrictsWithTheSamePhysicalOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs
universe u


open private original_zero_readout_surjective same_axis_ae shifted_ae from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow

private abbrev Coords := Model 4

private theorem closed_radius_le {z : Coords} {r R : ℝ} (hr : 0 ≤ r)
    (h : Metric.closedBall z r ⊆ Metric.ball z R) : r ≤ R := by
  let v : Coords := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hv : ‖v‖ = 1 := by
    change ‖PiLp.single (β := fun _ : Fin 4 => ℝ) 2 (0 : Fin 4) (1 : ℝ)‖ = 1
    simp
  let p := z + r • v
  have hDiff : p - z = r • v := by
    dsimp only [p]
    abel
  have hp : dist p z = r := by
    rw [dist_eq_norm, hDiff, norm_smul, Real.norm_of_nonneg hr, hv, mul_one]
  have hpBig := h (Metric.mem_closedBall.mpr hp.le)
  rw [← hp]
  exact (Metric.mem_ball.mp hpBig).le

private theorem slot_energy_mono {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    {μ : Measure P} {s t : Set P} (hst : s ⊆ t) (v : Lp F 2 μ) :
    (∫ q in s, ‖v q‖ ^ 2 ∂μ) ≤ ∫ q in t, ‖v q‖ ^ 2 ∂μ := by
  have hmem := Lp.memLp v
  have hInt : Integrable (fun q => ‖v q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact integral_mono_measure (Measure.restrict_mono hst le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) hInt.restrict

private theorem restricted_slot_le_jet_norm {P : Type*} [MeasurableSpace P]
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] {μ : Measure P} (s : Set P)
    (v : PiLp 2 (fun j => Lp (F j) 2 μ)) (i : ι) :
    (∫ q in s, ‖v.ofLp i q‖ ^ 2 ∂μ) ≤ ‖v‖ ^ 2 := by
  have hNorm : ‖v.ofLp i‖ ^ 2 = ∫ q, ‖v.ofLp i q‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  have hmem := Lp.memLp (v.ofLp i)
  have hInt : Integrable (fun q => ‖v.ofLp i q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  calc
    _ ≤ ∫ q, ‖v.ofLp i q‖ ^ 2 ∂μ :=
      integral_mono_measure Measure.restrict_le_self (Eventually.of_forall fun _ => sq_nonneg _) hInt
    _ = ‖v.ofLp i‖ ^ 2 := hNorm.symm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le v i) 2

private theorem pair_slot_bound (d a b : ℝ) :
    (d * (a + b)) ^ 2 ≤ (2 * d ^ 2) * (a ^ 2 + b ^ 2) := by
  rw [mul_pow, show 2 * d ^ 2 * (a ^ 2 + b ^ 2) = d ^ 2 * (2 * (a ^ 2 + b ^ 2)) by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-b)]) (sq_nonneg _)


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
      let M := Completion.Ambient disk;
      let k := S.order+1;
      let h := S.order-1;
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let b := ASDDomains.coefficientBasis;
      let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
      let lith : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
      let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (dir i);
      let vol := (volume : Measure V);
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let native0 := fun (T : Tensor) (q : P) =>
        CFCMetricReadout.originalTensorReadout (V := AdjV) (p := 0) ad g q b (T q);
      let Jet := ASDDomains.JetSpace μ 0;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0;
      let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
      let jet2 := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2;
      let Δref := scalarNativeDeltaCore E J g Aref Dref;
      let AdjTest := fun (v : Tensor) (q : P) => S.weight q • Δref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (K : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ K ∧ ∀ q : P, q ∉ Kc → v q = 0;
      let T₁ := ASDAdjoint.CovariantTensor E 1;
      let W₁ := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 S.order;
      ∀ (XA : Submodule ℝ (ASDDomains.JetSpace μ 1 S.order)),
        (XA : Set (ASDDomains.JetSpace μ 1 S.order)) =
          ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 1 S.order →
        ∀ (A : T₁) (aH : W₁)
          (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref A))
          (model : ASDAdjoint.ModelIdentification),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 S.order S.weight aH A →
          CovariantSobolev.SmoothTensor ad A →
      ∀ (Xs : (j : ℕ) → Submodule ℝ (Jet j)),
        (∀ j, (Xs j : Set (Jet j)) = Native j) →
        let X := Xs 2;
        ∀ (L₀ Nref : X →L[ℝ] Xs 0) (q₀ : P),
          (∀ (u : Core2) (x : X), x.val = jet2 u →
            let U := fun p => S.weight p • u.val.val p;
            let ℒ := scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref A) DA U;
            let ℛ := Δref U;
            (fun q : P => ((L₀ - Nref) x).val.ofLp 0 q) =ᵐ[μ]
              native0 (fun q => (S.weight q)⁻¹ • (ℒ q - ℛ q))) →
          (∀ (K : Set P), IsOpen K → ∀ (v : Tensor), Test K v →
            ∀ x : X,
              (∫ q : P, inner ℝ (x.val.ofLp 0 q) (native0 (AdjTest v) q) ∂(μ.restrict K)) =
              ∫ q : P, inner ℝ ((Nref x).val.ofLp 0 q) (native0 v q) ∂(μ.restrict K)) →
          ∀ Cref : ℝ, 0 < Cref →
            (∀ (K : Set P), MeasurableSet K → ∀ x : X,
              (∫ q in K, ‖(Nref x).val.ofLp 0 q‖^2 ∂μ) ≤
                Cref * ∑ i : Fin 3, ∫ q in K, ‖x.val.ofLp i q‖^2 ∂μ) →
            let cyl := UnitS3 × Completion.PositiveTime;
            let em := endMap;
            let off := fun e (z : cyl) => em e z ∉ Set.range (Completion.surfaceMap disk);
            let r := readTime;
            let Am := fun e m => em e '' {z : cyl | z.2.val ∈ Icc ((3/2 : ℝ)+m) (3+m)};
            let strip := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((5/4 : ℝ)+m) (13/4+m)};
            let small := fun e m => {q : P | q ∈ region e ∧ r e q ∈ Ioo ((23/16 : ℝ)+m) (49/16+m)};
            let tail := fun e m => {q : P | q ∈ region e ∧ 1+(m : ℝ) < r e q};
            let mode := fun m : ℕ => if m = 0 then (0 : Fin 3) else if m = 1 then 1 else 2;
            let Energy := fun (e : Bool) (m : ℕ) (x : X) (y : Xs h) =>
              (∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖^2 ∂μ) +
              (∑ j : Fin (h+1), ∫ q in small e m, ‖y.val.ofLp j q‖^2 ∂μ);
            let SmoothLift := fun (χ : M → ℝ) =>
              ∀ s : Completion.Surface disk,
                let C := S.atlas.charts s;
                let U := ASDGeometry.uniformizingSource S.completion ν C.chart;
                let Φ := ASDGeometry.uniformizingMap S.completion ν C.chart;
                ContDiffOn ℝ ∞ (χ ∘ Φ) U ∧
                  ∀ a : ℤ, Set.EqOn ((χ ∘ Φ) ∘ ASDAdjoint.deckCoordinates ν a) (χ ∘ Φ) U;
            let ShiftData := fun (f : Bool → ℕ → OpenPartialHomeomorph P P) =>
              ∀ e m, (f e m).source = region e ∧ (f e m).target = tail e m ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m) (f e m).source ∧
                ContMDiffOn (𝓡 4) (𝓡 4) ∞ (f e m).symm (f e m).target ∧
                (∀ q ∈ region e, r e (f e m q) = r e q + m) ∧
                (∀ q ∈ region e, ∀ v w : TangentSpace (𝓡 4) q,
                  g.tensor q v w = g.tensor (f e m q)
                    (mfderiv (𝓡 4) (𝓡 4) (f e m) q v) (mfderiv (𝓡 4) (𝓡 4) (f e m) q w)) ∧
                (∀ (z : cyl) (ht : 1 < z.2.val) (hz : off e z),
                  let hShift : 0 ≤ (m : ℝ) := Nat.cast_nonneg m;
                  f e m (ASDGeometry.endPoint S.completion e z hz) =
                    ASDGeometry.endPoint S.completion e (originalCylinderTimeShift (m : ℝ) hShift z)
                      (original_actual_end_time_shift_preserves_complement S.completion e z hz (m : ℝ) hShift)) ∧
                let push : P → P := by classical exact (region e).piecewise (f e m) id;
                MeasurePreserving push (μ.restrict (region e)) (μ.restrict (tail e m));
            ∀ Ω : Bool → Set M,
              (∀ e, IsOpen (Ω e)) →
              (∀ (e : Bool) (q : P), q.val ∈ Ω e → q ∈ region e ∧ r e q ∈ Ioo (23/16 : ℝ) (49/16)) →
              (∀ e, ∃ z : cyl, off e z) →
              ∃ rAxis : Bool → Completion.Surface disk → ℝ,
                (∀ e s, Completion.surfaceMap disk s ∈ Ω e → 0 < rAxis e s) ∧
                ∀ e s, Completion.surfaceMap disk s ∈ Ω e →
                  let C := S.atlas.charts s;
                  let U := ASDGeometry.uniformizingSource G ν C.chart;
                  let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
                  let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
                  let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
                  let R := rAxis e s;
                  let W := Metric.ball x₀ R;
                  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                  let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
                  let ec := originalComplementAdaptedChart G C.chart q₀;
                  let flat := vol.restrict W;
                  let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  let readCover := fun (z : Off) (v : ad) =>
                    I (originalActualAdjointEndCoefficient E e (pc z) ((C.fiberIsometry z).symm v));
                  0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
                  (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ region e ∩ ec.target) ∧
                  ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
                    let IsActual := fun (u : Gamma) (a : ℤ) =>
                      (∀ x : V, u.val.1 x = ASDAdjoint.deckCoordinates ν a x) ∧
                      (∀ w : ad, u.val.2 w = C.isotropy a w);
                    (∀ u : Gamma, ∃ a : ℤ, IsActual u a) ∧ (∀ a : ℤ, ∃ u : Gamma, IsActual u a) ∧
                    (∀ u : Gamma, u.val.1 x₀ = x₀) ∧
                    ∃ Cseed > (0 : ℝ),
                      ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f → ∀ m : ℕ,
                        ∃ (Read : P → Z →L[ℝ] H)
                          (Gbase Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                          (∀ q ∈ region e, Isometry (Read q)) ∧
                          (∀ q ∈ region e, ∀ T : Tensor,
                            Read q (native0 T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) ∧
                          (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gbase v z.val)) =ᵐ[mZ]
                            fun z => Read (pc z) (v (pc z))) ∧
                          (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gshift v z.val)) =ᵐ[mZ]
                            fun z => Read (f e m (pc z)) (v (f e m (pc z)))) ∧
                          ∀ (x : X) (y : Xs h), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
                            ∃ jets : List (Fin 4) → Lp F 2 flat,
                              ((fun z : V => jets [] z) =ᵐ[flat] fun z => lith (Gshift (x.val.ofLp 0) z)) ∧
                              (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                                ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                                  (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                                  -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) ∧
                              ∀ word, word.length ≤ k → ‖jets word‖^2 ≤ Cseed * Energy e m x y


set_option linter.style.haveILetI false in
/-- The same physical low solution and reference forcing give the native high-axis input. -/
theorem the_same_actual_weighted_axis_seed_supplies_uniform_high_inputs_to_the_native_return : expectedType.{u} := by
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
    region readTime hRegionOpen hRegion hTime V M k h Z b F lith dir δ vol H I Tensor
    native0 Jet Native Core2 jet2 Δref AdjTest Test T₁ W₁ XA hXA A aH DA model hAReal hASmooth
    Xs hXs X L₀ Nref q₀ hClosedDifference hGreen Cref hCref hRefEnergy cyl em off r Am strip small tail
    mode Energy SmoothLift ShiftData Ω hΩ hBand hEndpoint
  let axisCert := fun (e : Bool) (s : Completion.Surface disk) (R : ℝ) =>
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s);
    let W := Metric.ball x₀ R;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi};
    let ec := originalComplementAdaptedChart G C.chart q₀;
    let flat := vol.restrict W;
    let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
    let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
    let readCover := fun (z : Off) (v : ad) =>
      I (originalActualAdjointEndCoefficient E e (pc z) ((C.fiberIsometry z).symm v));
    0 < R ∧ Metric.closedBall x₀ R ⊆ U ∧ Metric.closedBall (0 : V) R ⊆ box ∧
    (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ region e ∩ ec.target) ∧
    ∃ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) (_ : Fintype Gamma),
      let IsActual := fun (u : Gamma) (a : ℤ) =>
        (∀ x : V, u.val.1 x = ASDAdjoint.deckCoordinates ν a x) ∧
        (∀ w : ad, u.val.2 w = C.isotropy a w);
      (∀ u : Gamma, ∃ a : ℤ, IsActual u a) ∧ (∀ a : ℤ, ∃ u : Gamma, IsActual u a) ∧
      (∀ u : Gamma, u.val.1 x₀ = x₀) ∧
      ∃ Cseed > (0 : ℝ),
        ∀ (f : Bool → ℕ → OpenPartialHomeomorph P P), ShiftData f → ∀ m : ℕ,
          ∃ (Read : P → Z →L[ℝ] H)
            (Gbase Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
            (∀ q ∈ region e, Isometry (Read q)) ∧
            (∀ q ∈ region e, ∀ T : Tensor,
              Read q (native0 T q) = I (originalActualAdjointEndCoefficient E e q (T q 0))) ∧
            (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gbase v z.val)) =ᵐ[mZ]
              fun z => Read (pc z) (v (pc z))) ∧
            (∀ v : Lp Z 2 μ, (fun z : Off => readCover z (Gshift v z.val)) =ᵐ[mZ]
              fun z => Read (f e m (pc z)) (v (f e m (pc z)))) ∧
            ∀ (x : X) (y : Xs h), (L₀ x).val.ofLp 0 = y.val.ofLp 0 →
              ∃ jets : List (Fin 4) → Lp F 2 flat,
                ((fun z : V => jets [] z) =ᵐ[flat] fun z => lith (Gshift (x.val.ofLp 0) z)) ∧
                (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                  ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
                    (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat) =
                    -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat)) ∧
                ∀ word, word.length ≤ k → ‖jets word‖^2 ≤ Cseed * Energy e m x y
  change ∃ rAxis : Bool → Completion.Surface disk → ℝ,
    (∀ e s, Completion.surfaceMap disk s ∈ Ω e → 0 < rAxis e s) ∧
      ∀ e s, Completion.surfaceMap disk s ∈ Ω e → axisCert e s (rAxis e s)

  have oneWindow (e : Bool) (s : Completion.Surface disk) (hs : Completion.surfaceMap disk s ∈ Ω e) :
      ∃ R : ℝ, axisCert e s R := by
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart
    let inc : Off → V := Subtype.val
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z
    let x₀ := C.chart.chart.symm (Completion.surfaceMap disk s)
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s)
    let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi}
    let ec := originalComplementAdaptedChart G C.chart q₀
    let O := ((Subtype.val : P → M) ⁻¹' Ω e) ∩ ec.target
    let axis : Set V := {z | ASDGeometry.normalProjection z = 0}
    let flat (W : Set V) := vol.restrict W
    let phys (W : Set V) := (flat W).withDensity (fun z => ENNReal.ofReal (ρ z))
    let mZ (W : Set V) := ((vol.comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' W)
    let Z₁ := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 1
    let CoverTest (W : Set V) (v : V → ad) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W
    let Weak (W : Set V) (n : ℕ) (jets : List (Fin 4) → Lp F 2 (flat W)) :=
      ∀ (word : List (Fin 4)) (i : Fin 4), word.length < n →
        ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ W →
          (∫ z : V, inner ℝ (jets (i :: word) z) (v z) ∂flat W) =
            -(∫ z : V, inner ℝ (jets word z) (δ i v z) ∂flat W)

    obtain ⟨w, gcSeed, Bseed, hw, hwPos, hwRead, hwDeck, _, hMetricSeed, hFields⟩ :=
      OriginalASDAxisSeedRestrictsWithTheSamePhysicalOperator.the_same_actual_axis_operator_and_seed_restrict_to_every_nested_physical_window
        S hν hGeom reducible hRegular s
    let gramSeed (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      gcSeed.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
    let Γ (i j l : Fin 4) (x : V) := (originalCoverChristoffelLinear gcSeed x (dir i) (dir j)).ofLp l
    let Id := ContinuousLinearMap.id ℝ ad
    let Bφ (i : Fin 4) (x : V) := Bseed x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • Id
    let ginv (x : V) := @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gramSeed x)
    let lower (l : Fin 4) (x : V) : ad →L[ℝ] ad :=
      -(∑ i : Fin 4, ∑ j : Fin 4, (ginv x i j) •
        (((if j = l then Bφ i x else 0) + (if i = l then Bφ j x else 0)) - Γ i j l x • Id))
    let zero (x : V) : ad →L[ℝ] ad :=
      -(∑ i : Fin 4, ∑ j : Fin 4, ginv x i j •
        (fderiv ℝ (Bφ j) x (dir i) + (Bφ i x).comp (Bφ j x) - ∑ l : Fin 4, Γ i j l x • Bφ l x))
    let Pcover (v : V → ad) (z : V) :=
      -(∑ i : Fin 4, ∑ j : Fin 4, ginv z i j • fderiv ℝ (fun x => fderiv ℝ v x (dir j)) z (dir i)) +
        (∑ i : Fin 4, lower i z (fderiv ℝ v z (dir i))) + zero z (v z)
    let physShift (W : Set V) := (flat W).withDensity (fun z => ENNReal.ofReal (ρ z * w z ^ 2))
    obtain ⟨hGramSeed, hPosSeed, hLower, hZero, hOperator, hx₀, _, _, Gamma, iGamma,
      hFromDeck, hToDeck, hDeck, hFree, _, hWindow⟩ := hFields
    letI : Fintype Gamma := iGamma
    obtain ⟨hO, hOsub, hOT, Rbig, hBig, hBigU, hBigBox, _, hNested⟩ :=
      hWindow e region r q₀ (Ω e) (hΩ e) hs (hBand e)
    let Wbig := Metric.ball x₀ Rbig
    have hWbig : IsOpen Wbig := Metric.isOpen_ball
    have hCompactBig : IsCompact (closure Wbig) :=
      (isCompact_closedBall x₀ Rbig).closure_of_subset Metric.ball_subset_closedBall
    have hClBig : closure Wbig ⊆ Metric.closedBall x₀ Rbig :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    obtain ⟨hPcBig, hMapBall, _⟩ := hNested Rbig Rbig Rbig hBig le_rfl le_rfl le_rfl

    obtain ⟨B, gc, hB, hMetric, hHighFields⟩ :=
      OriginalASDActualArbitraryAxisCenterHasItsUniformHighWindow.the_same_actual_axis_seed_has_uniform_high_jets_at_the_original_axis_center
        S hGeom hν hWeight hk reducible hRegular hFrames region r hRegionOpen hRegion hTime e s
    obtain ⟨_, hSameGram, hHighAt⟩ := hHighFields
    let gramHigh (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
      gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
    have hGramEq : Set.EqOn gramSeed gramHigh U := by
      refine hSameGram gramSeed hGramSeed.continuousOn fun z => ?_
      ext i j
      exact (hMetricSeed z (dir i) (dir j)).trans (hMetric z (dir i) (dir j)).symm

    have hwGamma (j : Gamma) (x : V) (hx : x ∈ U) : w (j.val.1 x) = w x := by
      obtain ⟨a, ha, _⟩ := hFromDeck j
      rw [ha x, hwDeck a x hx]
    have hGammaU (j : Gamma) : MapsTo (j.val.1 : V → V) U U := (hDeck j).2
    have hGammaBig (j : Gamma) : MapsTo (j.val.1 : V → V) Wbig Wbig := (hMapBall j).1
    have hClBigU : closure Wbig ⊆ U := hClBig.trans hBigU
    have lowAtS :=
      @OriginalASDSameAxisEndAnchorCarriesH2AndHigherNativeInputs.the_actual_transported_axis_anchor_has_its_same_h2_seed_and_high_native_readings
        K disk ν omega S hGeom reducible hRegular hFrames region r hRegionOpen hRegion hTime e s q₀
        Gamma iGamma hGammaU hFromDeck hToDeck hFree
    have lowAtCoeffs := lowAtS _ _ _ hGramSeed hPosSeed hLower hZero
    have lowAtOperator := lowAtCoeffs hOperator
    clear lowAtCoeffs
    clear lowAtS
    have lowAtWindow :=
      lowAtOperator O Wbig hO hOsub hWbig hCompactBig hClBigU hGammaBig hPcBig
    clear lowAtOperator
    have lowAt := lowAtWindow w hw hwPos hwRead hwGamma B hB
    clear lowAtWindow
    obtain ⟨Dlow, Rlow, η, Dseed, _, _, hDlow, hRlow, hη, hηlt, hDseed, _, _, hClosedLow, hLow⟩ :=
      lowAt x₀ (Metric.mem_ball_self hBig)
    let Rseed := η * Rlow
    let Rsmall := Rseed / 2
    let Wsmall := Metric.ball x₀ Rsmall
    let Hseed := Metric.ball x₀ Rseed
    have hRseed : 0 < Rseed := mul_pos hη hRlow
    have hRsmall : 0 < Rsmall := half_pos hRseed
    have hRsmallSeed : Rsmall ≤ Rseed := half_le_self hRseed.le
    have hRlowBig : Rlow ≤ Rbig := closed_radius_le hRlow.le hClosedLow
    have hRseedBig : Rseed ≤ Rbig :=
      (mul_le_of_le_one_left hRlow.le hηlt.le).trans hRlowBig
    have hRsmallBig : Rsmall < Rbig := (half_lt_self hRseed).trans_le hRseedBig
    have hSmallBig : Wsmall ⊆ Wbig := Metric.ball_subset_ball hRsmallBig.le
    have hSmallU : Metric.closedBall x₀ Rsmall ⊆ U :=
      (Metric.closedBall_subset_closedBall hRsmallBig.le).trans hBigU
    have hSmallBox : Metric.closedBall (0 : V) Rsmall ⊆ box :=
      (Metric.closedBall_subset_closedBall hRsmallBig.le).trans hBigBox
    have hPcSmall (z : Off) (hz : z.val ∈ closure Wsmall) : pc z ∈ O :=
      hPcBig z (closure_mono hSmallBig hz)
    obtain ⟨_, _, hPhysSmallAC, _, rf, rp, rs, rj, hRF, hRP, _, hRJ, hOffSmall, hSmallSeed⟩ :=
      hNested Rbig Rseed Rsmall hRsmall hRsmallSeed hRseedBig le_rfl
    have highGeometry := hHighAt x₀ Rsmall hRsmall hSmallU hSmallBox q₀ O hO hOsub hPcSmall
    have highWeight := highGeometry w hw hwPos hwRead
    clear highGeometry
    have highOperator := highWeight _ _ hLower hZero
    clear highWeight
    have hConnectionNorm : 0 ≤ ‖aH.val‖ := norm_nonneg _
    obtain ⟨Rfin, Dhigh, hFin, hFinSmall, hDhigh, hHigh⟩ := highOperator ‖aH.val‖ hConnectionNorm
    clear highOperator
    have hFinSeed : Rfin ≤ Rseed := hFinSmall.trans hRsmallSeed
    have hFinBig : Rfin < Rbig := hFinSmall.trans_lt hRsmallBig
    let Wfin := Metric.ball x₀ Rfin
    obtain ⟨_, _, hPhysFinAC, _, _, rpFin, _, _, _, hRPFin, _, _, hOffFin, _⟩ :=
      hNested Rbig Rseed Rfin hFin hFinSeed hRseedBig le_rfl
    let Mseed := max 1 (2 * Dseed ^ 2) * (Dlow * (1 + Cref))
    have hMseed : 0 < Mseed := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      (mul_pos hDlow (by linarith only [hCref]))
    let Cseed := Dhigh * (Mseed + 1)
    have hCseed : 0 < Cseed := mul_pos hDhigh (by linarith only [hMseed])
    refine ⟨Rfin, hFin, (Metric.closedBall_subset_closedBall hFinBig.le).trans hBigU,
      (Metric.closedBall_subset_closedBall hFinBig.le).trans hBigBox, ?_, Gamma, iGamma,
      hFromDeck, hToDeck, fun j => (hDeck j).1, Cseed, hCseed, ?_⟩
    · intro z hz
      exact hOsub (hPcBig z (subset_closure (Metric.closedBall_subset_ball hFinBig hz)))

    · intro f hF m
      obtain ⟨endpoint, hEndpointOff⟩ := hEndpoint e
      let fmAct := f e m
      have ha : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      obtain ⟨_, _, _, _, hActualTime, _, hActualForward, _⟩ := hF e m
      obtain ⟨fm, Read, R₀, R₁, Gbig, hFmSource, hFmTarget, hFmSmooth, hFmInv,
        hFmIso, hFmForward, hReadIso, hRead, hTargetOpen, hPush, hR₀, hR₀End, _, hGBig,
        _, _, _, _, _, hSeedAt⟩ :=
          hLow (m : ℝ) ha endpoint hEndpointOff
      obtain ⟨fbase, Read₀, R₀base, _, GbigBase, _, _, _, _, _, hBaseForward, _, hReadBase,
        _, _, _, hR₀BaseEnd, _, hGBigBase, _, _, _, _, _, _⟩ :=
          hLow 0 le_rfl endpoint hEndpointOff
      let target := {q : P | q ∈ tail e m ∧ fm.symm q ∈ O}
      let push : P → P := (region e).piecewise fm id
      have hSameShift (q : P) (hq : q ∈ region e) : fm q = fmAct q := by
        obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp hq
        exact (hFmForward z ht hz).trans (hActualForward z ht hz).symm
      have hBaseIdentity (q : P) (hq : q ∈ region e) : fbase q = q := by
        obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp hq
        have hZero : originalCylinderTimeShift (0 : ℝ) le_rfl z = z := by
          apply Prod.ext
          · rfl
          · change originalPositiveTimeShift 0 le_rfl z.2 = z.2
            apply Subtype.ext
            simp [originalPositiveTimeShift]
        let p₀ : {z : cyl // off e z} := ⟨z, hz⟩
        let p₁ : {z : cyl // off e z} :=
          ⟨originalCylinderTimeShift 0 le_rfl z,
            original_actual_end_time_shift_preserves_complement G e z hz 0 le_rfl⟩
        let point (t : {z : cyl // off e z}) := ASDGeometry.endPoint G e t.val t.property
        exact (hBaseForward z ht hz).trans
          (congrArg point (show p₁ = p₀ from Subtype.ext hZero))
      have hReadSame (q : P) (hq : q ∈ region e) : Read₀ q = Read q := by
        apply ContinuousLinearMap.ext
        intro y
        let witness (p : P) := original_zero_readout_surjective E J g p y
        let T : Tensor := fun p => (witness p).choose
        have hTy : native0 T q = y := (witness q).choose_spec
        rw [← hTy, hReadBase q hq T, hRead q hq T]
      have hPcReg (z : Off) (hz : z.val ∈ Wbig) : pc z ∈ region e :=
        (hOsub (hPcBig z (subset_closure hz))).1
      have hFmReg (q : P) (hq : q ∈ region e) : fm q ∈ region e := by
        have hq' : q ∈ fm.source := hFmSource.symm ▸ hq
        have hm : fm q ∈ fm.target := fm.map_source hq'
        rw [hFmTarget] at hm
        exact hm.1
      have hTargetSmall : target ⊆ small e m := by
        intro q hq
        let p := fm.symm q
        have hp : p ∈ O := hq.2
        have hpReg : p ∈ region e := (hOsub hp).1
        have hfm : fm p = q := fm.right_inv (hFmTarget.symm ▸ hq.1)
        have hTimeEq : r e q = r e p + m := by
          rw [← hfm, hSameShift p hpReg]
          exact hActualTime p hpReg
        have hpBand := hOT p hp
        refine ⟨hq.1.1, ?_⟩
        change (23/16 : ℝ) + m < r e q ∧ r e q < 49/16 + m
        rw [hTimeEq]
        exact ⟨by linarith only [hpBand.1], by linarith only [hpBand.2]⟩
      have hTargetStrip : target ⊆ strip e m := by
        intro q hq
        have hm := hTargetSmall hq
        exact ⟨hm.1, by
          change (5/4 : ℝ) + m < r e q ∧ r e q < 13/4 + m
          exact ⟨by linarith only [hm.2.1], by linarith only [hm.2.2]⟩⟩

      let Gsmall : Lp Z 2 μ →L[ℝ] Lp ad 2 (phys Wsmall) := rp.comp Gbig
      let Gbase : Lp Z 2 μ →L[ℝ] Lp ad 2 (phys Wfin) := rpFin.comp GbigBase
      let Gshift : Lp Z 2 μ →L[ℝ] Lp ad 2 (phys Wfin) := rpFin.comp Gbig
      let readCover (z : Off) (v : ad) :=
        I (originalActualAdjointEndCoefficient E e (pc z) ((C.fiberIsometry z).symm v))
      have hOffMeas : MeasurableSet Off := C.offAxis_open.measurableSet
      have hFinSubBig : Wfin ⊆ Wbig := Metric.ball_subset_ball hFinBig.le
      have hOffOn {W : Set V} (hW : IsOpen W) : ∀ᵐ z : Off ∂mZ W, z.val ∈ W :=
        ae_restrict_mem (hW.measurableSet.preimage (MeasurableEmbedding.subtype_coe hOffMeas).measurable)
      have hSmallRead (b₀ : Lp Z 2 μ) :
          (fun z : Off => Gsmall b₀ z.val) =ᵐ[mZ Wsmall] fun z => R₀ z (b₀ (fm (pc z))) :=
        hOffSmall (Gbig b₀) _ (hGBig b₀).1
      have hBaseRead (b₀ : Lp Z 2 μ) :
          (fun z : Off => readCover z (Gbase b₀ z.val)) =ᵐ[mZ Wfin] fun z => Read (pc z) (b₀ (pc z)) := by
        filter_upwards [hOffFin (GbigBase b₀) _ (hGBigBase b₀).1, hOffOn (W := Wfin) Metric.isOpen_ball]
          with z hz hIn
        have hInBig := hFinSubBig hIn
        have hReg := hPcReg z hInBig
        change readCover z (rpFin (GbigBase b₀) z.val) = _
        rw [hz, show readCover z (R₀base z (b₀ (fbase (pc z)))) = _ from hR₀BaseEnd z hInBig _,
          hBaseIdentity _ hReg, hReadSame _ hReg]
      have hShiftRead (b₀ : Lp Z 2 μ) :
          (fun z : Off => readCover z (Gshift b₀ z.val)) =ᵐ[mZ Wfin]
            fun z => Read (fmAct (pc z)) (b₀ (fmAct (pc z))) := by
        filter_upwards [hOffFin (Gbig b₀) _ (hGBig b₀).1, hOffOn (W := Wfin) Metric.isOpen_ball]
          with z hz hIn
        have hInBig := hFinSubBig hIn
        change readCover z (rpFin (Gbig b₀) z.val) = _
        rw [hz, show readCover z (R₀ z (b₀ (fm (pc z)))) = _ from hR₀End z hInBig _,
          hSameShift _ (hPcReg z hInBig)]
      refine ⟨Read, Gbase, Gshift, hReadIso, hRead, hBaseRead, hShiftRead, ?_⟩


      have hOffSmallBig : mZ Wsmall ≤ mZ Wbig :=
        Measure.restrict_mono (preimage_mono hSmallBig) le_rfl
      have hBigU' : Wbig ⊆ U := Metric.ball_subset_closedBall.trans hBigU
      have hConull : ∀ᵐ z ∂flat Wsmall, z ∈ Off := by
        filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet Wsmall),
          ae_restrict_of_ae (μ := vol) (s := Wsmall) original_normal_axis_ae_nonzero] with z hz hzAxis
        change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
        rw [original_off_axis_source_eq]
        exact ⟨hBigU' (hSmallBig hz), hzAxis⟩
      have hρMeas : Measurable ρ :=
        (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable
      have hρPos : ∀ z, 0 < ρ z := original_cone_volume_density_pos hν (S.metricData.surfaceMetrics s)
      have hIncQ := (same_axis_ae hρMeas hρPos hOffMeas
        (Metric.isOpen_ball.measurableSet : MeasurableSet Wsmall) hConull).1
      have hOpenSmall : IsOpen Wsmall := Metric.isOpen_ball
      let lowSeed (t : X) :=
        hSeedAt X (hXs 2) t ((Nref t).val.ofLp 0) (fun v hv => hGreen target hTargetOpen v hv t)
      have hFirstNative :
          ∃ Cread > (0 : ℝ), ∀ t : X,
            let uG := Gsmall (t.val.ofLp 0);
            MemLp (fun z : V => uG z) 2 (flat Wsmall) ∧
            ∃ dSmall : Fin 4 → Lp ad 2 (flat Wsmall),
              (∀ i, (fun z : Off => dSmall i z.val) =ᵐ[mZ Wsmall] fun z =>
                R₁ z i (t.val.ofLp 1 (fm (pc z))) - B z.val (dir i) (uG z.val)) ∧
              (∀ i (v : V → ad), ContDiff ℝ ∞ v → HasCompactSupport v →
                tsupport v ⊆ Wsmall \ axis →
                (∫ z : V, inner ℝ (dSmall i z) (v z) ∂flat Wsmall) =
                  -(∫ z : V, inner ℝ (uG z) (fderiv ℝ v z (dir i)) ∂flat Wsmall)) ∧
              ‖uG‖ ^ 2 + (∑ i : Fin 4, ‖dSmall i‖ ^ 2) ≤ Cread * ‖t‖ ^ 2 := by
        as_aux_lemma =>
        refine ⟨Dlow * 2, mul_pos hDlow (by norm_num), fun t => ?_⟩
        let u := Gbig (t.val.ofLp 0)
        let fSeed := Gbig ((Nref t).val.ofLp 0)
        obtain ⟨du, hDU, hDuWeak, hDuNorm, _, us, gs, hUs, hGs, _, _, hPrimal,
          _, _, _, J₂, hJWeak, hJZero, hJFirst, _⟩ := lowSeed t
        obtain ⟨hMem, _, _, _, hWeak, _, _, _, _⟩ :=
          hSmallSeed u fSeed us gs du J₂ (hGBig (t.val.ofLp 0)).2.1 hUs hGs hPrimal hDuWeak
            hJZero hJFirst (fun word i hi v hv => hJWeak word i hi v hv.1 hv.2.1 hv.2.2)
        have hReadU : (fun z : V => rp u z) =ᵐ[flat Wsmall] fun z => u z := hPhysSmallAC.ae_eq (hRP u).2
        refine ⟨hMem, fun i => rf (du i), ?_, fun i v hv hvC hvS => hWeak i v ⟨hv, hvC, hvS⟩, ?_⟩
        · intro i
          filter_upwards [hIncQ.ae (hRF (du i)).2, ae_mono hOffSmallBig (hDU i), hIncQ.ae hReadU]
            with z hCut hNative hSame
          exact hCut.trans (hNative.trans
            (congrArg (fun a => R₁ z i (t.val.ofLp 1 (fm (pc z))) - B z.val (dir i) a) hSame.symm))
        · have hOne := restricted_slot_le_jet_norm target t.val 0
          have hTwo := restricted_slot_le_jet_norm target t.val 1
          calc
            _ ≤ ‖u‖ ^ 2 + ∑ i : Fin 4, ‖du i‖ ^ 2 :=
              add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hRP u).1 2)
                (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hRF (du i)).1 2)
            _ ≤ _ := hDuNorm.trans ((mul_le_mul_of_nonneg_left (add_le_add hOne hTwo) hDlow.le).trans_eq
              (by change Dlow * (‖t‖ ^ 2 + ‖t‖ ^ 2) = (Dlow * 2) * ‖t‖ ^ 2; ring))

      let cone (C' : ASDGeometry.AdaptedNormalChart G) : Prop :=
        let Off' := ASDAdjoint.OffAxisSource (G := G) ν C'
        let inc' : Off' → V := Subtype.val
        MeasurePreserving (ASDAdjoint.coverPoint ν C')
          ((vol.comap inc').withDensity (fun z => ENNReal.ofReal (ρ z.val)))
          (μ.restrict (originalComplementAdaptedChart G C' q₀).target)
      have hMeasureCone : cone C.chart := by
        have hMeasureNormal : cone (S.metricData.normalCharts s) :=
          (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
            S hGeom s q₀).2.1
        exact (hGeom.atlasReduction.1 s).symm ▸ hMeasureNormal
      have hPushLocal : MeasurePreserving push ((μ.restrict ec.target).restrict O) (μ.restrict target) := by
        rw [Measure.restrict_restrict_of_subset (hOsub.trans inter_subset_right)]
        exact hPush
      have hTransfer (p : P → Prop) (hp : ∀ᵐ q ∂μ, p q) :
          ∀ᵐ z : Off ∂mZ Wbig, p (fm (pc z)) := by
        have hOMeas : @MeasurableSet P (borel P) O :=
          @IsOpen.measurableSet P O _ (borel P) ⟨le_rfl⟩ hO
        have hpTarget : ∀ᵐ q : P ∂μ.restrict target, p q :=
          ae_mono (Measure.restrict_le_self (μ := μ) (s := target)) hp
        exact @shifted_ae Off P _ (borel P)
          ((vol.comap inc).withDensity (fun z => ENNReal.ofReal (ρ z.val)))
          (μ.restrict ec.target) (μ.restrict target) pc push fm (inc ⁻¹' Wbig) O
          (hWbig.measurableSet.preimage (MeasurableEmbedding.subtype_coe hOffMeas).measurable)
          hOMeas hMeasureCone (fun z hz => hPcBig z (subset_closure hz)) hPushLocal
          (fun q hq => Set.piecewise_eq_of_mem (region e) (⇑fm) id ((hOsub hq).1)) p hpTarget
      have hReadPoint (T : Tensor) (z : Off) (hz : z.val ∈ Wbig) :
          R₀ z (native0 T (fm (pc z))) =
            C.fiberIsometry z (originalActualAdjointTensorPullback E J e fm T (pc z) 0) := by
        as_aux_lemma =>
        have hp := hPcReg z hz
        have hEndInv : (originalActualAdjointEndCoefficientLinear E e (pc z)).IsInvertible := by
          obtain ⟨w', hw', _, hq⟩ := (hRegion e (pc z)).mp hp
          exact hq ▸ original_actual_adjoint_end_coefficient_linear_isInvertible E e w' hw'
        have hEndInj : Function.Injective (originalActualAdjointEndCoefficient E e (pc z)) := by
          obtain ⟨w', hw', _, hq⟩ := (hRegion e (pc z)).mp hp
          rw [← hq]
          obtain ⟨L, hL⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e w' hw'
          intro a b hab
          exact L.injective ((hL a).symm.trans (hab.trans (hL b)))
        apply (C.fiberIsometry z).symm.injective
        apply hEndInj
        apply I.injective
        rw [hR₀End z hz, hRead _ (hFmReg _ hp) T, LinearIsometryEquiv.symm_apply_apply]
        exact congrArg I (original_actual_tensor_pullback_coefficient_at_vectors E J e fm
          (originalActualAdjointTensorPullback E J e fm T) T (pc z) hEndInv rfl 0 0
          (fun a : Fin 0 => Fin.elim0 a))
      have hSmallCore (T : Tensor) (b₀ : Lp Z 2 μ) (hb : (fun q => b₀ q) =ᵐ[μ] native0 T) :
          (fun z : Off => Gsmall b₀ z.val) =ᵐ[mZ Wsmall] fun z =>
            C.fiberIsometry z (originalActualAdjointTensorPullback E J e fm T (pc z) 0) := by
        filter_upwards [hSmallRead b₀, ae_mono hOffSmallBig (hTransfer (fun q => b₀ q = native0 T q) hb),
          hOffOn hOpenSmall] with z hG hBz hz
        exact hG.trans ((congrArg (R₀ z) hBz).trans (hReadPoint T z (hSmallBig hz)))
      have hIsoSrc : ∀ q ∈ fm.source, ∀ v v' : TangentSpace (𝓡 4) q,
          g.tensor q v v' = g.tensor (fm q) (mfderiv (𝓡 4) (𝓡 4) fm q v)
            (mfderiv (𝓡 4) (𝓡 4) fm q v') :=
        fun q hq => hFmIso q (hFmSource ▸ hq)
      intro x y hEq
      let u := Gbig (x.val.ofLp 0)
      let fSeed := Gbig ((Nref x).val.ofLp 0)
      obtain ⟨du, _, hFirst, _, _, uShift, fShift, hUs, hFs, _, _, hPrimal,
        _, _, _, J₂, hJWeak, hJZero, hJFirst, hJNorm⟩ := lowSeed x
      obtain ⟨_, hUsSmall, hFsSmall, hPrimalSmall, _, hJSmallZero, _, hJSmallWeak, _⟩ :=
        hSmallSeed u fSeed uShift fShift du J₂ (hGBig (x.val.ofLp 0)).2.1 hUs hFs hPrimal hFirst
          hJZero hJFirst (fun word i hi v hv => hJWeak word i hi v hv.1 hv.2.1 hv.2.2)
      let chartOperator {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
          (gram : Coords → Matrix (Fin 4) (Fin 4) ℝ)
          (lower : Fin 4 → Coords → A →L[ℝ] A) (zero : Coords → A →L[ℝ] A)
          (dir : Fin 4 → Coords) (v : Coords → A) (z : Coords) : A :=
        -(∑ i : Fin 4, ∑ j : Fin 4,
          (@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram z)) i j •
            fderiv ℝ (fun x => fderiv ℝ v x (dir j)) z (dir i)) +
          (∑ i : Fin 4, lower i z (fderiv ℝ v z (dir i))) + zero z (v z)

      have primal_integral_of_eqOn_gram {A : Type}
          [NormedAddCommGroup A] [InnerProductSpace ℝ A]
          {m m₀ : Measure Coords} {W : Set Coords}
          {gram gram' : Coords → Matrix (Fin 4) (Fin 4) ℝ}
          {lower : Fin 4 → Coords → A →L[ℝ] A} {zero : Coords → A →L[ℝ] A}
          {dir : Fin 4 → Coords} {u f v : Coords → A}
          (hPrimal : (∫ z, inner ℝ (u z) (chartOperator gram lower zero dir v z) ∂m) =
            ∫ z, inner ℝ (f z) (v z) ∂m)
          (hGram : EqOn gram gram' W) (hW : MeasurableSet W) (hm : m ≪ m₀.restrict W) :
          (∫ z, inner ℝ (u z) (chartOperator gram' lower zero dir v z) ∂m) =
            ∫ z, inner ℝ (f z) (v z) ∂m := by
        as_aux_lemma =>
          calc
            _ = ∫ z, inner ℝ (u z) (chartOperator gram lower zero dir v z) ∂m := by
              apply integral_congr_ae
              filter_upwards [hm.ae_le (ae_restrict_mem hW)] with z hz
              simp only [chartOperator, hGram hz]
            _ = _ := hPrimal

      have hGramOnSmall : EqOn gramSeed gramHigh Wsmall :=
        fun z hz => hGramEq (hBigU' (hSmallBig hz))
      have hShiftAC : physShift Wsmall ≪ flat Wsmall := withDensity_absolutelyContinuous _ _
      have hPrimalHigh (v : V → ad) (hv : ContDiff ℝ ∞ v) (hvC : HasCompactSupport v)
          (hvS : tsupport v ⊆ Wsmall) :=
        primal_integral_of_eqOn_gram (hPrimalSmall v ⟨hv, hvC, hvS⟩)
          hGramOnSmall hOpenSmall.measurableSet hShiftAC

      let xT := ∑ j : Fin 3, ∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ
      let xE := ∑ j : Fin 3, ∫ q in strip e m, ‖x.val.ofLp j q‖ ^ 2 ∂μ
      let yT := ∑ j : Fin (h+1), ∫ q in target, ‖y.val.ofLp j q‖ ^ 2 ∂μ
      let yE := ∑ j : Fin (h+1), ∫ q in small e m, ‖y.val.ofLp j q‖ ^ 2 ∂μ
      have hXNonneg : 0 ≤ xE := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hYNonneg : 0 ≤ yE := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      have hEnergy : 0 ≤ Energy e m x y := add_nonneg hXNonneg hYNonneg
      have hXTarget : xT ≤ Energy e m x y :=
        (Finset.sum_le_sum (fun i _ => slot_energy_mono hTargetStrip (x.val.ofLp i))).trans
          (show xE ≤ xE + yE from le_add_of_nonneg_right hYNonneg)
      have hYTarget : yT ≤ Energy e m x y :=
        (Finset.sum_le_sum (fun i _ => slot_energy_mono hTargetSmall (y.val.ofLp i))).trans
          (show yE ≤ xE + yE from le_add_of_nonneg_left hXNonneg)
      have hXZero : (∫ q in target, ‖x.val.ofLp 0 q‖ ^ 2 ∂μ) ≤ xT := by
        exact Finset.single_le_sum
          (f := fun j : Fin 3 => ∫ q in target, ‖x.val.ofLp j q‖ ^ 2 ∂μ)
          (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ 0)
      have hPairBig : ‖u‖ ^ 2 + ‖fSeed‖ ^ 2 ≤ (Dlow * (1 + Cref)) * Energy e m x y := by
        calc
          _ ≤ Dlow * xT + Dlow * (Cref * xT) :=
            add_le_add ((hGBig (x.val.ofLp 0)).2.2.trans (mul_le_mul_of_nonneg_left hXZero hDlow.le))
              ((hGBig ((Nref x).val.ofLp 0)).2.2.trans
                (mul_le_mul_of_nonneg_left (hRefEnergy target hTargetOpen.measurableSet x) hDlow.le))
          _ = (Dlow * (1 + Cref)) * xT := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hXTarget
            (mul_nonneg hDlow.le (by linarith only [hCref]))
      have hPairSmall :
          ‖Gsmall (x.val.ofLp 0)‖ ^ 2 + ‖Gsmall ((Nref x).val.ofLp 0)‖ ^ 2 ≤
            (Dlow * (1 + Cref)) * Energy e m x y :=
        (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hRP u).1 2)
          (pow_le_pow_left₀ (norm_nonneg _) (hRP fSeed).1 2)).trans hPairBig
      let e₀ := Mseed * Energy e m x y
      have hE₀ : 0 ≤ e₀ := mul_nonneg hMseed.le hEnergy
      have hCoeff (t : ℝ) (ht : t ≤ max 1 (2 * Dseed ^ 2)) :
          t * ((Dlow * (1 + Cref)) * Energy e m x y) ≤ e₀ := by
        have hS : 0 ≤ (Dlow * (1 + Cref)) * Energy e m x y := by
          exact mul_nonneg (mul_nonneg hDlow.le (by linarith only [hCref])) hEnergy
        exact (mul_le_mul_of_nonneg_right ht hS).trans_eq (by dsimp only [e₀, Mseed]; ring)
      have hSlot (word : List (Fin 4)) (hword : word.length ≤ 2) : ‖rj (J₂ word)‖ ^ 2 ≤ e₀ := by
        calc
          _ ≤ ‖J₂ word‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hRJ (J₂ word)).1 2
          _ ≤ (Dseed * (‖u‖ + ‖fSeed‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hJNorm word hword) 2
          _ ≤ (2 * Dseed ^ 2) * (‖u‖ ^ 2 + ‖fSeed‖ ^ 2) := pair_slot_bound _ _ _
          _ ≤ _ := (mul_le_mul_of_nonneg_left hPairBig (mul_nonneg (by norm_num) (sq_nonneg _))).trans
            (hCoeff _ (le_max_right _ _))
      have hApplyHigh :=
        hHigh (m : ℝ) ha fm hFmSource hFmTarget hFmSmooth hFmInv hIsoSrc hFmForward hPush
          A aH DA model le_rfl hAReal hASmooth XA hXA X (Xs 0) (hXs 2) (hXs 0)
          Xs hXs rfl rfl L₀ Nref Gsmall R₀ R₁ (fun z hz => hR₀ z (hSmallBig hz))
          hSmallRead hFirstNative hSmallCore hClosedDifference
      have highMeasuredPair :=
        hApplyHigh x y hEq (rs uShift) (rs fShift) hUsSmall hFsSmall
      have highPrimal := highMeasuredPair hPrimalHigh
      clear highMeasuredPair
      have highWithJets := highPrimal (fun word => rj (J₂ word)) hJSmallZero
        (fun word i hi v hv hvC hvS => hJSmallWeak word i hi v ⟨hv, hvC, hvS⟩)
      clear highPrimal
      have hPairSeed : ‖Gsmall (x.val.ofLp 0)‖ ^ 2 + ‖Gsmall ((Nref x).val.ofLp 0)‖ ^ 2 ≤ e₀ :=
        hPairSmall.trans (by simpa only [one_mul] using hCoeff 1 (le_max_left _ _))
      obtain ⟨out, hOutZero, hOutWeak, hOutBound⟩ := highWithJets e₀ hE₀ hPairSeed hSlot
      have hFinalFlat : flat Wfin ≤ flat Wsmall :=
        Measure.restrict_mono (Metric.ball_subset_ball hFinSmall) le_rfl
      have hSmallRep : (fun z : V => Gsmall (x.val.ofLp 0) z) =ᵐ[flat Wfin] fun z => u z :=
        ae_mono hFinalFlat (hPhysSmallAC.ae_eq (hRP u).2)
      have hFinRep : (fun z : V => Gshift (x.val.ofLp 0) z) =ᵐ[flat Wfin] fun z => u z :=
        hPhysFinAC.ae_eq (hRPFin u).2
      refine ⟨out, ?_, hOutWeak, ?_⟩
      · filter_upwards [hOutZero, hSmallRep, hFinRep] with z hZero hSm hFin'
        exact hZero.trans (congrArg lith (hSm.trans hFin'.symm))
      · intro word hword
        have hEnergyMax : e₀ + yT ≤ (Mseed + 1) * Energy e m x y := by
          rw [add_mul, one_mul]
          change e₀ + yT ≤ e₀ + Energy e m x y
          exact add_le_add le_rfl hYTarget
        exact (hOutBound word hword).trans ((mul_le_mul_of_nonneg_left hEnergyMax hDhigh.le).trans_eq
          (mul_assoc Dhigh (Mseed+1) (Energy e m x y)).symm)
  let rAxis (e : Bool) (s : Completion.Surface disk) :=
    if hs : Completion.surfaceMap disk s ∈ Ω e then (oneWindow e s hs).choose else 0
  have closedAt (e : Bool) (s : Completion.Surface disk) (hs : Completion.surfaceMap disk s ∈ Ω e) :
      axisCert e s (rAxis e s) := by
    simpa only [rAxis, dite_eq_left hs] using (oneWindow e s hs).choose_spec
  exact ⟨rAxis, fun e s hs => (closedAt e s hs).1, closedAt⟩


end KnotHolonomy.ProofExecution20261113.OriginalASDActualShiftedAxisSeedsGiveItsUniformHighInputs
