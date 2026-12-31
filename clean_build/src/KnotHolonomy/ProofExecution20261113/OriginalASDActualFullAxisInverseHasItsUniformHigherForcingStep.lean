import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedInverseSuppliesItsFullAxisReferencePair
import KnotHolonomy.ProofExecution20261113.OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherScalarTargetReadsTheSameLowForcingValue
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1465:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_28b4ccc490ed_B1465_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev E4 := Model 4

private theorem off_measure {O B : Set E4} (hO : MeasurableSet O) (hB : MeasurableSet B)
    (hFull : ∀ᵐ x ∂((volume : Measure E4).restrict B), x ∈ O)
    (ρ : E4 → ℝ) (hρ : Continuous ρ) (hPos : ∀ x, 0 < ρ x) :
    let inc : O → E4 := Subtype.val
    let flat := (volume : Measure E4).restrict B
    let flatOff := flat.comap inc
    let physOff := (((volume : Measure E4).comap inc).withDensity
      (fun z => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B)
    MeasurePreserving inc flatOff flat ∧ flatOff ≪ physOff := by
  intro inc flat flatOff physOff
  have hI := MeasurableEmbedding.subtype_coe hO
  refine ⟨⟨hI.measurable,?_⟩,?_⟩
  · change Measure.map inc (Measure.comap inc flat) = flat
    rw [map_comap_subtype_coe hO,Measure.restrict_eq_self_of_ae_mem hFull]
  · have hm : physOff = flatOff.withDensity (fun z : O => ENNReal.ofReal (ρ z.val)) := by
      change (((volume : Measure E4).comap inc).withDensity
        (fun z : O => ENNReal.ofReal (ρ z.val))).restrict (inc ⁻¹' B) =
          (((volume : Measure E4).restrict B).comap inc).withDensity
            (fun z : O => ENNReal.ofReal (ρ z.val))
      rw [restrict_withDensity (hB.preimage hI.measurable),hI.comap_restrict]
    rw [hm]
    exact withDensity_absolutelyContinuous'
      (hρ.measurable.comp hI.measurable).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hPos z.val)).ne')

private theorem off_axis_read_measure {O B W : Set E4} (hO : MeasurableSet O)
    (hB : MeasurableSet B) (hBO : ∀ᵐ z ∂((volume : Measure E4).restrict B), z ∈ O)
    (hBW : B ⊆ W) (rho : E4 → ℝ) (hRho : Continuous rho) (hPos : ∀ x, 0 < rho x) :
    let inc : O → E4 := Subtype.val
    let vol := (volume : Measure E4)
    let flatOff := (vol.comap inc).restrict (inc ⁻¹' B)
    let mZ := ((vol.comap inc).withDensity (fun z : O => ENNReal.ofReal (rho z.val))).restrict
      (inc ⁻¹' W)
    MeasurePreserving inc flatOff (vol.restrict B) ∧ flatOff ≪ mZ := by
  intro inc vol flatOff mZ
  have hI : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hO
  have hEq : flatOff = (vol.restrict B).comap inc := by
    change (vol.comap inc).restrict (inc ⁻¹' B) = (vol.restrict B).comap inc
    rw [hI.comap_restrict]
  obtain ⟨hMP,hAC⟩ := off_measure hO hB hBO rho hRho hPos
  have hMono : ((vol.comap inc).withDensity (fun z : O => ENNReal.ofReal (rho z.val))).restrict
      (inc ⁻¹' B) ≤ mZ := Measure.restrict_mono (preimage_mono hBW) le_rfl
  exact ⟨hEq ▸ hMP,(hEq ▸ hAC).trans hMono.absolutelyContinuous⟩

private theorem ae_of_conull_inclusion {A F : Type*} [MeasurableSpace A] {η : Measure A}
    {μ : Measure E4} {inc : A → E4} (hI : MeasurableEmbedding inc)
    (hMP : MeasurePreserving inc η μ) {f g : E4 → F}
    (hEq : ∀ᵐ z ∂η, f (inc z) = g (inc z)) : f =ᵐ[μ] g := by
  apply (congrArg (fun m : Measure E4 => f =ᵐ[m] g) hMP.map_eq).mp
  exact hI.ae_map_iff.mpr hEq

run_cmd recordBoundary "ACTUAL_CONULL_OFF_AXIS_MEASURE_AND_COMMON_CONE_DENSITY"

private theorem finite_word_norm_bound {A : Type*} [SeminormedAddCommGroup A]
    (k : ℕ) (v : List (Fin 4) → A) :
    ∃ K > (0 : ℝ), ∀ word, word.length ≤ k → ‖v word‖ ≤ K := by
  classical
  let bound : ℝ := ∑ j : Fin (k+1), ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖
  have hBound : 0 ≤ bound :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => norm_nonneg _
  refine ⟨bound + 1,add_pos_of_nonneg_of_pos hBound zero_lt_one,?_⟩
  intro word hw
  let j : Fin (k+1) := ⟨word.length,Nat.lt_succ_of_le hw⟩
  have hInner : ‖v (List.ofFn word.get)‖ ≤ ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖ :=
    Finset.single_le_sum (f := fun a : Fin j.val → Fin 4 => ‖v (List.ofFn a)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ word.get)
  have hOuter : (∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖) ≤ bound :=
    Finset.single_le_sum (f := fun j : Fin (k+1) => ∑ a : Fin j.val → Fin 4, ‖v (List.ofFn a)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  rw [List.ofFn_get] at hInner
  exact hInner.trans (hOuter.trans (le_add_of_nonneg_right zero_le_one))

private theorem norm_of_same_rhs {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (c : ℝ) (target cartRef cartDiff pert : A) :
    ‖target - c • (cartRef + cartDiff) - pert‖ ≤
      ‖target‖ + |c| * (‖cartRef‖ + ‖cartDiff‖) + ‖pert‖ := calc
  _ ≤ ‖target - c • (cartRef + cartDiff)‖ + ‖pert‖ := norm_sub_le _ _
  _ ≤ ‖target‖ + ‖c • (cartRef + cartDiff)‖ + ‖pert‖ :=
    add_le_add (norm_sub_le target (c • (cartRef + cartDiff))) (le_refl _)
  _ ≤ _ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact add_le_add (add_le_add (le_refl ‖target‖)
      (mul_le_mul_of_nonneg_left (norm_add_le cartRef cartDiff) (abs_nonneg c))) (le_refl ‖pert‖)

run_cmd recordBoundary "FINITE_ORDERED_WORDS_AND_UNIFORM_RHS_NORM"
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_full_axis_inverse_has_the_actual_base_and_one_higher_forcing_order :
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
  let μ := S.measure;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  S.EndWeightConditions (fun e : Bool => e = false) →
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
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let d := Module.finrank ℝ ad;
        let F := EuclideanSpace ℝ (Fin d);
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (k : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (R r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → r₁ < R →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ R ⊆ U ∩ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
          let outer := Metric.ball x₀ R;
          let inner := Metric.ball x₀ r₂;
          let outerFlat := vol.restrict outer;
          let innerFlat := vol.restrict inner;
          let Tensor := fun k => ASDAdjoint.CovariantTensor E k;
          let Sob := fun p k => ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k;
          let Native := fun p k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
          let Jet := fun p k => ASDDomains.JetSpace μ p k;
          let Phys := fun (p k : ℕ) (a : Sob p k) (T : Tensor p) =>
            ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight a T;
          let Core2 := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
          ∀ (A1 : Submodule ℝ (Jet 1 S.order)), (A1 : Set (Jet 1 S.order)) = Native 1 S.order →
          ∀ (aH : Sob 1 S.order) (aRef : Tensor 1), Phys 1 S.order aH aRef →
            let Ac := ASDAdjoint.addToConnection E Aref aRef;
            ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E), Aactual.val.val = Ac →
            ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
            let ΔA := scalarNativeDeltaCore E J g Ac DA;
            let Δref := scalarNativeDeltaCore E J g Aref Dref;
            ∀ (X : Submodule ℝ (Jet 0 2)) (Y : Submodule ℝ (Jet 0 0)),
              (X : Set (Jet 0 2)) = Native 0 2 → (Y : Set (Jet 0 0)) = Native 0 0 →
            ∀ (encX : X ≃ₜ Sob 0 2) (encY : Y ≃ₜ Sob 0 0)
              (L₀ Nref : X →L[ℝ] Y) (readX : X → Tensor 0) (readY : Y → Tensor 0),
              (∀ x, (encX x).val = x.val) → (∀ y, (encY y).val = y.val) →
              (∀ x, Phys 0 2 (encX x) (readX x)) →
              (∀ y, Phys 0 0 (encY y) (readY y)) →
              let coreIn := fun (a : Core2) => encX.symm (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 2 a);
              let physical := fun (a : Core2) (q : P) => S.weight q • a.val.val q;
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (L₀ (coreIn a)) q 0 = ΔA (physical a) q 0) →
              (∀ a : Core2, ∀ᵐ q ∂μ, readY (Nref (coreIn a)) q 0 = Δref (physical a) q 0) →
              ∀ (gR gRef : ℝ →L[ℝ] Y)
                (Rfull : WithLp 2 (X × ℝ) ≃L[ℝ] Y),
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gR c) q 0 = ΔA (c • cR) q 0) →
                (∀ c : ℝ, ∀ᵐ q ∂μ, readY (gRef c) q 0 = Δref (c • cR) q 0) →
                (∀ d : WithLp 2 (X × ℝ), Rfull d =
                  L₀ (WithLp.ofLp d).1 + gR (WithLp.ofLp d).2) →
                let h := S.order - 1;
                ∀ (Yh : Submodule ℝ (Jet 0 h)), (Yh : Set (Jet 0 h)) = Native 0 h →
                ∀ (toLow : Yh →L[ℝ] Y), (∀ y : Yh, (toLow y).val.ofLp 0 = y.val.ofLp 0) →
                ∀ W : Set V, IsOpen W → outer ⊆ W →
                  let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
                  let phys := (vol.restrict W).withDensity (fun z => ENNReal.ofReal (ρ z));
                  let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                    (fun z => ENNReal.ofReal (ρ z.val))).restrict ((Subtype.val : Off → V) ⁻¹' W);
                  ∀ m : ℕ, m + 1 ≤ S.order →
                    ∃ D > (0 : ℝ), ∀ y : Yh,
                      let low := toLow y;
                      let state := Rfull.symm low;
                      let x := (WithLp.ofLp state).1;
                      let c := (WithLp.ofLp state).2;
                      ∀ u f : Lp ad 2 phys,
                        (fun z : Off => u z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                          (((S.weight (pc z))⁻¹) • readX x (pc z) 0)) →
                        (fun z : Off => f z.val) =ᵐ[mZ] (fun z => C.fiberIsometry z
                          (((S.weight (pc z))⁻¹) • readY (Nref x) (pc z) 0)) →
                        (∃ base : List (Fin 4) → Lp F 2 outerFlat,
                          Weak outer 2 base ∧
                          (fun z : V => base [] z) =ᵐ[outerFlat] (e ∘ (fun z => u z)) ∧
                          (∀ word, word.length ≤ 2 → ‖base word‖ ≤ D * ‖x‖)) ∧
                        ∀ current : List (Fin 4) → Lp F 2 outerFlat,
                          Weak outer (m+1) current →
                          (fun z : V => current [] z) =ᵐ[outerFlat] (e ∘ (fun z => u z)) →
                          ∃ src : List (Fin 4) → Lp F 2 innerFlat,
                            Weak inner m src ∧
                            (fun z : V => src [] z) =ᵐ[innerFlat] (e ∘ (fun z => f z)) ∧
                            ∀ word, word.length ≤ m →
                              ‖src word‖ ≤ D * (‖y‖ + |c| +
                                ∑ j : Fin (m+2), ∑ a : Fin j.val → Fin 4, ‖current (List.ofFn a)‖)
:= by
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
  intro E J g Aref Dref ad μ hν hGeom hOrder hWeight hWeightPos hEndWeight
    Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    cyl em off region readTime hOpen hDisj hRegion hTime ζ hζ hζPar χ cR
    s C V U Off pc d F e dir δ vol openBox Test Weak
    w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hClosed hChart
    outer inner outerFlat innerFlat Tensor Sob Native Jet Phys Core2
    A1 hA1 aH aRef hPhysA Ac Aactual hAactual DA model ΔA Δref
    X Y hX hY encX encY L₀ Nref readX readY hEncX hEncY hPhysX hPhysY coreIn physical hLCore hNCore
    gR gRef Rfull hgR hgRef hRfull h Yh hYh toLow hTrunc W _hW hOuterW ρ phys mZ
  have hClosedU : Metric.closedBall x₀ R ⊆ U := hClosed.trans inter_subset_left
  have hr₂R : r₂ < R := hr₂₁.trans hr₁R
  have hR : 0 < R := hr₂.trans hr₂R
  have hSmall : Metric.closedBall x₀ r₂ ⊆ Metric.closedBall x₀ R :=
    Metric.closedBall_subset_closedBall hr₂R.le
  have hSmallU : Metric.closedBall x₀ r₂ ⊆ U := hSmall.trans hClosedU
  have hInnerOuter : inner ⊆ outer := Metric.ball_subset_ball hr₂R.le
  have hInnerW : inner ⊆ W := hInnerOuter.trans hOuterW
  have hOuterU : outer ⊆ U := Metric.ball_subset_closedBall.trans hClosedU
  have hInnerU : inner ⊆ U := hInnerOuter.trans hOuterU
  let inc : Off → V := Subtype.val
  let outerOff := (vol.comap inc).restrict (inc ⁻¹' outer)
  let innerOff := (vol.comap inc).restrict (inc ⁻¹' inner)
  have hOff : IsOpen Off := C.offAxis_open
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOff.measurableSet
  have hConull (B : Set V) (hB : MeasurableSet B) (hBU : B ⊆ U) :
      ∀ᵐ z ∂(vol.restrict B), z ∈ Off := by
    filter_upwards [ae_restrict_mem (μ := vol) hB,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hn
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hBU hz,hn⟩
  have hOuterOpen : IsOpen outer := Metric.isOpen_ball
  have hInnerOpen : IsOpen inner := Metric.isOpen_ball
  obtain ⟨hRho,hPos,_,_⟩ :=
    OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure.the_same_original_cone_density_controls_full_cover_and_punctured_tests
      ν hν (S.metricData.surfaceMetrics s)
  have hACOuter : outerOff ≪ mZ :=
    (off_axis_read_measure hOff.measurableSet hOuterOpen.measurableSet
      (hConull outer hOuterOpen.measurableSet hOuterU) hOuterW ρ hRho.continuous hPos).2
  obtain ⟨hMPInner,hACInner⟩ := off_axis_read_measure hOff.measurableSet hInnerOpen.measurableSet
    (hConull inner hInnerOpen.measurableSet hInnerU) hInnerW ρ hRho.continuous hPos
  run_tac liftM (recordBoundary "SAME_ORIGINAL_OFF_AXIS_DENSITY_ON_BOTH_NESTED_BALLS")

  obtain ⟨RX,RY,hRXWeak,hRXCore,hRY,hFamily⟩ :=
    OriginalASDSameInverseRightHandSideHasItsActualHigherWeakJets.the_same_reference_right_hand_side_uses_the_original_cartan_and_closed_perturbation_jets
      S hν hGeom hOrder hWeight hWeightPos hEndWeight hFrames region readTime hOpen hDisj hRegion hTime ζ hζ hζPar
      s w hw hwPos hwRead q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R hClosed hChart A1 hA1 aH aRef hPhysA Aactual hAactual DA model
      X Y hX hY encX encY L₀ Nref readY hEncX hEncY hPhysY hLCore hNCore gR gRef Rfull hgR hgRef hRfull
  obtain ⟨_,hBase⟩ :=
    OriginalASDClosedLowSolutionReadMatchesItsSamePhysicalCoverValue.the_same_native_two_order_solution_has_its_actual_normalized_zero_slot_on_every_ball
      S hν hGeom hWeightPos s w hwRead q₀ x₀ R hR hClosedU hChart X hX encX readX hEncX hPhysX (RX [])
      (fun a θ hθ hRead => hRXCore a θ hθ hRead [] (by simp))
  obtain ⟨Dtarget,hDtarget,high,hHighWeak,hHighZero,hHighBound,_⟩ :=
    OriginalASDHigherScalarTargetReadsTheSameLowForcingValue.the_same_high_scalar_target_has_its_original_cover_jets_and_the_low_zero_slot
      S hν hGeom hWeightPos s w hw hwPos hwRead q₀ x₀ r₂ hr₂ hSmallU
      (fun z hz => hChart z (hSmall hz)) h Y Yh hY hYh toLow hTrunc encY readY hEncY hPhysY RY hRY
  obtain ⟨Kbase,hKbase,hBaseBound⟩ := finite_word_norm_bound 2 RX
  run_tac liftM (recordBoundary "SAME_RX_RY_HIGH_TARGET_AND_ACTUAL_LOW_SOLUTION_ZERO")

  intro m hm
  have hmHigh : m ≤ h := by
    change m ≤ S.order - 1
    omega
  obtain ⟨Dcart,Dpert,cartRef,cartDiff,hDcart,hDpert,_,_,_,_,hCartBound,hStep⟩ := hFamily m hm
  obtain ⟨Kref,hKref,hRefBound⟩ := finite_word_norm_bound m cartRef
  let massA : ℝ := ‖aH.val‖ + ‖aH.val‖^2
  have hMassA : 0 ≤ massA := add_nonneg (norm_nonneg _) (sq_nonneg _)
  let Kcart := Kref + Dcart * massA
  let Kpert := Dpert * massA
  have hKcart : 0 ≤ Kcart := add_nonneg hKref.le (mul_nonneg hDcart.le hMassA)
  have hKpert : 0 ≤ Kpert := mul_nonneg hDpert.le hMassA
  let D := Kbase + Dtarget + Kcart + Kpert
  have hD : 0 < D := by dsimp only [D]; linarith
  have hBaseD : Kbase ≤ D := by dsimp only [D]; linarith
  have hTargetD : Dtarget ≤ D := by dsimp only [D]; linarith
  have hCartD : Kcart ≤ D := by dsimp only [D]; linarith
  have hPertD : Kpert ≤ D := by dsimp only [D]; linarith
  refine ⟨D,hD,?_⟩
  intro y low state x c u f hu hf
  have huPhys : (fun z : Off => u z.val) =ᵐ[mZ]
      fun z => (w z.val)⁻¹ • C.fiberIsometry z (readX x (pc z) 0) := by
    filter_upwards [hu] with z hz
    rw [hz,hwRead z,map_smul]
  have hBaseZero : (fun z : V => RX [] x z) =ᵐ[outerFlat] e ∘ (fun z => u z) :=
    (hBase x).2 mZ (fun z => u z) hACOuter huPhys
  refine ⟨⟨fun word => RX word x,hRXWeak x,hBaseZero,?_⟩,?_⟩
  · intro word hw
    exact ((RX word).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hBaseBound word hw).trans hBaseD) (norm_nonneg x))
  intro current hCurrent hCurrentRead
  have hCurrentZero : current [] = RX [] x := Lp.ext (hCurrentRead.trans hBaseZero.symm)
  let target := fun word => high word y
  have hTargetWeak : Weak inner m target := by
    intro word i hword v hv
    exact hHighWeak y word i (hword.trans_le hmHigh) v hv
  obtain ⟨pert,src,_,_,hPertBound,hSrcWeak,hSrcExpr,_,hSrcZero⟩ :=
    hStep low target hTargetWeak (hHighZero y) current hCurrent hCurrentZero
  have hSrcRead : (fun z : V => src [] z) =ᵐ[innerFlat] e ∘ (fun z => f z) := by
    apply ae_of_conull_inclusion hInc hMPInner
    filter_upwards [hRY (Nref x),hACInner.ae_eq hf] with z hz hF
    change src [] z.val = e (f z.val)
    rw [hSrcZero]
    refine hz.trans (congrArg e ?_)
    calc
      (w z.val)⁻¹ • C.fiberIsometry z (readY (Nref x) (pc z) 0) =
        (S.weight (pc z))⁻¹ • C.fiberIsometry z (readY (Nref x) (pc z) 0) := by rw [hwRead z]
      _ = _ := ((C.fiberIsometry z).map_smul _ _).symm.trans hF.symm
  run_tac liftM (recordBoundary "SAME_AGY57_PHYSICAL_SOLUTION_AND_CORRECTED_FORCING_ZERO_SLOTS")
  refine ⟨src,hSrcWeak,hSrcRead,?_⟩
  intro word hw
  let budget : ℝ := ∑ j : Fin (m+2), ∑ a : Fin j.val → Fin 4, ‖current (List.ofFn a)‖
  have hBudget : 0 ≤ budget := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hDiffNorm : ‖cartDiff word‖ ≤ Dcart * massA := by
    have hh := hCartBound word.length word.get hw
    rw [List.ofFn_get] at hh
    exact hh
  have hPertNorm : ‖pert word‖ ≤ Kpert * budget := by
    have hh := hPertBound word.length word.get hw
    rw [List.ofFn_get] at hh
    exact hh
  change ‖src word‖ ≤ D * (‖y‖ + |c| + budget)
  calc
    ‖src word‖ ≤ ‖target word‖ + |c| * (‖cartRef word‖ + ‖cartDiff word‖) + ‖pert word‖ := by
      rw [hSrcExpr word]
      exact norm_of_same_rhs c (target word) (cartRef word) (cartDiff word) (pert word)
    _ ≤ Dtarget * ‖y‖ + |c| * Kcart + Kpert * budget :=
      add_le_add (add_le_add (hHighBound word (hw.trans hmHigh) y)
        (mul_le_mul_of_nonneg_left (add_le_add (hRefBound word hw) hDiffNorm) (abs_nonneg c))) hPertNorm
    _ ≤ D * ‖y‖ + D * |c| + D * budget :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hTargetD (norm_nonneg y))
        ((mul_comm (|c|) Kcart).le.trans (mul_le_mul_of_nonneg_right hCartD (abs_nonneg c))))
        (mul_le_mul_of_nonneg_right hPertD hBudget)
    _ = D * (‖y‖ + |c| + budget) := by simp only [mul_add]

run_cmd recordBoundary "SAME_FULL_AXIS_INVERSE_HAS_ITS_ORDER_TWO_BASE_AND_UNIFORM_FORCING_STEP"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualFullAxisInverseHasItsUniformHigherForcingStep
