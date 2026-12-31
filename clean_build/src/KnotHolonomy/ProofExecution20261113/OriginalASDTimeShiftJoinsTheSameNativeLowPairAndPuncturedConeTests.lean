import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedLocalGreenPairingGivesItsPuncturedConeEquation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualEndShiftPreservesEveryCompletedNativeScalarJetNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

open KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Matrix.Norms.Elementwise InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftJoinsTheSameNativeLowPairAndPuncturedConeTests

universe u

set_option linter.style.haveILetI false in
theorem the_same_actual_low_solution_and_corrected_source_give_their_transported_cone_first_jets_and_green_tests :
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
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  S.GeometryConditions →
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
      let Z := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0;
      let H := SU2HilbertTrace.HilbertSU2;
      let I := AdjointModelIdentification.modelIdentification.val;
      let Tensor := ASDAdjoint.CovariantTensor E 0;
      let val := fun (v : Tensor) (q : P) =>
        (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q ASDDomains.coefficientBasis (v q) : Z);
      let dref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
      let T := fun (v : Tensor) (q : P) =>
        S.weight q • dref (fun p => (S.weight p)⁻¹ • v p) q;
      let Test := fun (U : Set P) (v : Tensor) =>
        CovariantSobolev.SmoothTensor ad v ∧
        ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ U ∧ ∀ q : P, q ∉ Kc → v q = 0;
      let V := Model 4;
      let Mat := Matrix (Fin 4) (Fin 4) ℝ;
      let End := ad →L[ℝ] ad;
      let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let vol := (volume : Measure V);
      let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
      let CoverTest := fun (O : Set V) (v : V → ad) =>
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
      let Z₁ := CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1;
      let first := fun (v : Tensor) (q : P) =>
        (CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) v 1 q : Z₁);
      let Jet := ASDDomains.JetSpace μ 0 2;
      let Native := ASDDomains.SobolevJetSet E J S.atlas g μ S.reference.val.val Dref 0 2;
      ∀ (e : Bool) (s : Completion.Surface disk) (q₀ : P),
        let C := S.atlas.charts s;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let ec := originalComplementAdaptedChart G C.chart q₀;
        let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
        let Nnative := fun (v : Tensor) (q : P) =>
          ((S.weight q)⁻¹) • dref (fun r => S.weight r • v r) q 0;
          ∀ (Gamma : Subgroup ((V ≃ₗᵢ[ℝ] V) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
            (∀ h : Gamma, MapsTo (h.val.1 : V → V) U U) →
            let IsActual := fun (h : Gamma) (j : ℤ) =>
              (∀ x : V, h.val.1 x = ASDAdjoint.deckCoordinates ν j x) ∧
              (∀ a : ad, h.val.2 a = C.isotropy j a);
            (∀ h : Gamma, ∃ j : ℤ, IsActual h j) → (∀ j : ℤ, ∃ h : Gamma, IsActual h j) →
            (∀ (z : Off) (h : Gamma), h.val.1 z.val = z.val → h = 1) →
            ∀ (gram : V → Mat) (lower : Fin 4 → V → End) (zero : V → End),
              ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, Matrix.PosDef (gram x)) →
              (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
              let Pcover := fun (theta : V → ad) (x : V) =>
                -(∑ i : Fin 4, ∑ j : Fin 4,
                  ((@Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (gram x)) i j) •
                    fderiv ℝ (fun y => fderiv ℝ theta y (d j)) x (d i)) +
                (∑ i : Fin 4, lower i x (fderiv ℝ theta x (d i))) + zero x (theta x);
              (∀ (T : ASDAdjoint.CovariantTensor S.bundle 0) (theta : V → ad),
                CovariantSobolev.SmoothTensor ad T → ContDiffOn ℝ ∞ theta U →
                (∀ z : Off, theta z.val = C.fiberIsometry z (T (pc z) 0)) →
                ∀ z : Off, Pcover theta z.val = C.fiberIsometry z (Nnative T (pc z))) →
              ∀ (O : Set P) (W : Set V),
                IsOpen O → O ⊆ region e ∩ ec.target →
                IsOpen W → IsCompact (closure W) → closure W ⊆ U →
                (∀ h : Gamma, MapsTo (h.val.1 : V → V) W W) →
                (∀ z : Off, z.val ∈ closure W → pc z ∈ O) →
                ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ z ∈ U, 0 < w z) →
                  (∀ z : Off, w z.val = S.weight (pc z)) →
                  (∀ (h : Gamma) z, z ∈ U → w (h.val.1 z) = w z) →
                ∀ (B : V → V →L[ℝ] ad →L[ℝ] ad),
                  ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val Dref B →
                let flat := vol.restrict W;
                let phys := flat.withDensity (fun z => ENNReal.ofReal (ρ z));
                let mZ := ((vol.comap (Subtype.val : Off → V)).withDensity
                  (fun z => ENNReal.ofReal (ρ z.val))).restrict (Subtype.val ⁻¹' W);
                let Qstar := fun (v : V → ad) (z : V) =>
                  (w z)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) z;
                ∃ D > (0 : ℝ),
                  ∀ (a : ℝ) (ha : 0 ≤ a)
                    (p0 : UnitS3 × Completion.PositiveTime)
                    (hp0 : endMap e p0 ∉ Set.range (Completion.surfaceMap disk)),
                    let tail := {q : P | q ∈ region e ∧ 1 + a < readTime e q};
                    ∃ (f : OpenPartialHomeomorph P P) (Read : P → Z →L[ℝ] H)
                      (R₀ : Off → Z →L[ℝ] ad) (R₁ : Off → Fin 4 → Z₁ →L[ℝ] ad)
                      (G₀ : Lp Z 2 μ →L[ℝ] Lp ad 2 phys),
                      f.source = region e ∧ f.target = tail ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source ∧
                      ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target ∧
                      (∀ q ∈ region e, ∀ v v' : TangentSpace (𝓡 4) q,
                        g.tensor q v v' = g.tensor (f q)
                          (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v')) ∧
                      (∀ (z : UnitS3 × Completion.PositiveTime) (ht : 1 < z.2.val)
                        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
                        f (ASDGeometry.endPoint G e z hz) =
                          ASDGeometry.endPoint G e (originalCylinderTimeShift a ha z)
                            (original_actual_end_time_shift_preserves_complement G e z hz a ha)) ∧
                      (∀ q ∈ region e, Isometry (Read q)) ∧
                      (∀ q ∈ region e, ∀ v : Tensor,
                        Read q (val v q) = I (originalActualAdjointEndCoefficient E e q (v q 0))) ∧
                      let push : P → P := by classical exact (region e).piecewise f id;
                      let target := {q : P | q ∈ tail ∧ f.symm q ∈ O};
                      IsOpen target ∧ MeasurePreserving push (μ.restrict O) (μ.restrict target) ∧
                      (∀ z : Off, z.val ∈ W → Isometry (R₀ z)) ∧
                      (∀ z : Off, z.val ∈ W → ∀ v : Z,
                        I (originalActualAdjointEndCoefficient E e (pc z)
                          ((C.fiberIsometry z).symm (R₀ z v))) = Read (f (pc z)) v) ∧
                      (∀ (v v₀ : Tensor), CovariantSobolev.SmoothTensor ad v →
                        CovariantSobolev.SmoothTensor ad v₀ →
                        ∀ z : Off, z.val ∈ W →
                          (∀ᶠ q in 𝓝 (pc z), v₀ q = originalActualAdjointTensorPullback E J e f v q) →
                          R₀ z (val v (f (pc z))) = C.fiberIsometry z (v₀ (pc z) 0) ∧
                          ∀ i : Fin 4,
                            R₁ z i (first v (f (pc z))) = C.fiberIsometry z
                              (CovariantSobolev.jetAt ad g Dref.val v₀ 1 (pc z)
                                (fun _ => ASDAdjoint.coverTangent ν C.chart z (d i)))) ∧
                      (∀ b : Lp Z 2 μ,
                        ((fun z : Off => G₀ b z.val) =ᵐ[mZ] fun z => R₀ z (b (f (pc z)))) ∧
                        MemLp (fun z : V => G₀ b z) 2 flat ∧
                        ‖G₀ b‖ ^ 2 ≤ D * (∫ q in target, ‖b q‖ ^ 2 ∂μ)) ∧
                      ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
                        ∀ (x : X) (b : Lp Z 2 μ),
                          (∀ v : Tensor, Test target v →
                            (∫ q : P, inner ℝ (x.val.ofLp 0 q) (val (T v) q) ∂(μ.restrict target)) =
                              ∫ q : P, inner ℝ (b q) (val v q) ∂(μ.restrict target)) →
                          let uG := G₀ (x.val.ofLp 0);
                          let fG := G₀ b;
                          ∃ du : Fin 4 → Lp ad 2 flat,
                            (∀ i, (fun z : Off => du i z.val) =ᵐ[mZ] fun z =>
                              R₁ z i (x.val.ofLp 1 (f (pc z))) - B z.val (d i) (uG z.val)) ∧
                            (∀ (i : Fin 4) (v : V → ad), CoverTest (W \ AX) v →
                              (∫ z : V, inner ℝ (du i z) (v z) ∂flat) =
                                -(∫ z : V, inner ℝ (uG z) (fderiv ℝ v z (d i)) ∂flat)) ∧
                            ‖uG‖ ^ 2 + (∑ i : Fin 4, ‖du i‖ ^ 2) ≤ D *
                              ((∫ q in target, ‖x.val.ofLp 0 q‖ ^ 2 ∂μ) +
                                (∫ q in target, ‖x.val.ofLp 1 q‖ ^ 2 ∂μ)) ∧
                            ∀ v : V → ad, CoverTest (W \ AX) v →
                              Integrable (fun z : V => inner ℝ (uG z) (Qstar v z)) phys ∧
                              Integrable (fun z : V => inner ℝ (fG z) (v z)) phys ∧
                              (∫ z : V, inner ℝ (uG z) (Qstar v z) ∂phys) =
                                ∫ z : V, inner ℝ (fG z) (v z) ∂phys := by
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

  intro E J g Dref μ ad endMap hGeom reducible hRegular Adj AdjV Tan AdjMap TanMap
    preferredAdj fixedAdj preferredTan fixedTan hFrames region readTime hOpen hRegion hTime
    Z H I Tensor val dref T Test V Mat End d vol AX CoverTest Z₁ first Jet Native
    e s q₀ C U Off pc ec ρ Nnative Gamma iGamma hGamma IsActual hFromDeck hToDeck hFree
    gram lower zero hGram hPos hLower hZero Pcover hOperator
    O W hO hOsub hW hWcompact hWU hMaps hSupport w hw hwPos hwRead hwDeck B hB
    flat phys mZ Qstar
  letI : Fintype Gamma := iGamma
  have hOreg : O ⊆ region e := fun _ hq => (hOsub hq).1
  have hOtarget : O ⊆ ec.target := fun _ hq => (hOsub hq).2
  obtain ⟨_, hWeightSmooth, hWeightPos, _⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  obtain ⟨D, hD, hCover⟩ :=
    OriginalASDActualEndShiftReadsTheSameLowValueAndFirstJetOnTheAxisCover.the_same_translated_original_low_scalar_and_its_first_jet_give_the_actual_punctured_cover_pair
      S hGeom reducible hRegular hFrames region readTime hOpen hRegion hTime
      e s q₀ O W hO hOsub hW hWcompact hWU hSupport B hB
  let inc : Off → V := Subtype.val
  let density : V → ℝ≥0∞ := fun z => ENNReal.ofReal (ρ z)
  let fullZ : Measure Off := (vol.comap inc).withDensity (density ∘ inc)
  let HasPush (EChart : ASDGeometry.AdaptedNormalChart G) : Prop :=
    let OffChart := ASDAdjoint.OffAxisSource (G := G) ν EChart
    let incl : OffChart → V := Subtype.val
    MeasurePreserving (ASDAdjoint.coverPoint ν EChart)
      ((vol.comap incl).withDensity (density ∘ incl))
      (μ.restrict (originalComplementAdaptedChart G EChart q₀).target)
  have hC : C.chart = S.metricData.normalCharts s := hGeom.atlasReduction.1 s
  have hOld : HasPush (S.metricData.normalCharts s) :=
    (OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values.actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2.{u,0}
      S hGeom s q₀).2.1
  have hFull : HasPush C.chart := hC.symm ▸ hOld
  have hPhi : MeasurePreserving pc fullZ (μ.restrict ec.target) := hFull
  have hPcO : MeasurePreserving pc (fullZ.restrict (pc ⁻¹' O)) (μ.restrict O) := by
    have h := hPhi.restrict_preimage hO.measurableSet
    rw [Measure.restrict_restrict hO.measurableSet, inter_eq_left.mpr hOtarget] at h
    exact h
  have hSub : inc ⁻¹' W ⊆ pc ⁻¹' O :=
    fun z hz => hSupport z (subset_closure hz)
  have hLe : mZ ≤ fullZ.restrict (pc ⁻¹' O) :=
    Measure.restrict_mono hSub le_rfl
  have hPcQ : Measure.QuasiMeasurePreserving pc mZ (μ.restrict O) :=
    hPcO.quasiMeasurePreserving.mono_left hLe.absolutelyContinuous
  have hOffOpen : IsOpen Off := original_off_axis_source_isOpen G ν C.chart
  have hInc : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hOffOpen.measurableSet
  have hAEW : ∀ᵐ z ∂mZ, z.val ∈ W :=
    ae_restrict_mem (hInc.measurable hW.measurableSet)
  have hEnd (q : P) (hq : q ∈ O) :
      ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q :=
    (hRegion e q).mp (hOreg hq)
  refine ⟨D, hD, ?_⟩
  intro a ha p0 hp0 tail
  obtain ⟨f, Read, hSource, hTarget, hForward, hReadIso, hRead, hTransport⟩ :=
    OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart.the_same_original_reference_weak_pair_pulls_back_to_each_actual_end_chart
      S hGeom reducible hRegular hFrames region readTime hOpen hRegion hTime e a ha p0 hp0
  obtain ⟨fIso, hIsoSource, _, hfs, hfis, hgm, hIsoForward, _⟩ :=
    original_actual_whole_end_has_smooth_partial_time_isometry G ν S.metricData hGeom.metric
      e (region e) (hOpen e) (hRegion e) p0 hp0 a ha
  have hEq : EqOn f fIso (region e) := by
    intro q hq
    obtain ⟨z, hz, ht, rfl⟩ := (hRegion e q).mp hq
    rw [hForward z ht hz, hIsoForward z ht hz]
  have hIsoTarget : fIso.target = f.target := by
    ext q
    constructor
    · intro hq
      have hSourceQ : fIso.symm q ∈ region e := hIsoSource ▸ fIso.map_target hq
      have h := hEq hSourceQ
      rw [fIso.right_inv hq] at h
      rw [← h]
      exact f.map_source (hSource.symm ▸ hSourceQ)
    · intro hq
      have hSourceQ : f.symm q ∈ region e := hSource ▸ f.map_target hq
      have h := hEq hSourceQ
      rw [f.right_inv hq] at h
      rw [h]
      exact fIso.map_source (hIsoSource.symm ▸ hSourceQ)
  have hf : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f f.source := by
    rw [hSource] at ⊢
    rw [hIsoSource] at hfs
    exact hfs.congr hEq
  have hfi : ContMDiffOn (𝓡 4) (𝓡 4) ∞ f.symm f.target := by
    rw [hIsoTarget] at hfis
    apply hfis.congr
    intro q hq
    have hSourceQ : f.symm q ∈ region e := hSource ▸ f.map_target hq
    have h := hEq hSourceQ
    rw [f.right_inv hq] at h
    exact ((congrArg (fun y : P => fIso.symm y) h).trans
      (fIso.left_inv (hIsoSource.symm ▸ hSourceQ))).symm
  have hMetric (q : P) (hq : q ∈ region e) (v v' : TangentSpace (𝓡 4) q) :
      g.tensor q v v' = g.tensor (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q v) (mfderiv (𝓡 4) (𝓡 4) f q v') := by
    have hEvent : (f : P → P) =ᶠ[𝓝 q] fIso :=
      Filter.Eventually.mono
        (show ∀ᶠ y in 𝓝 q, y ∈ region e from (hOpen e).mem_nhds hq)
        (fun _ hr => hEq hr)
    rw [hEvent.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4), hEq hq]
    exact hgm q hq v v'
  let push : P → P := (region e).piecewise f id
  let target := {q : P | q ∈ tail ∧ f.symm q ∈ O}
  have hTailEq : {q : P | q ∈ tail ∧ f.symm q ∈ region e} = tail := by
    ext q
    constructor
    · exact fun h => h.1
    · intro hq
      exact ⟨hq, hSource ▸ f.map_target (hTarget.symm ▸ hq)⟩
  have hPush : MeasurePreserving push (μ.restrict (region e)) (μ.restrict tail) := by
    have h := (hTransport (region e) (hOpen e) Subset.rfl).1
    rw [hTailEq] at h
    exact h
  obtain ⟨R₀, R₁, G₀, hTargetOpen, hPushO, hR₀, hFiber, hNative, hAll, hFirst⟩ :=
    hCover a ha f Read hSource hTarget hf hfi hMetric hForward hReadIso hRead hPush
  refine ⟨f, Read, R₀, R₁, G₀, hSource, hTarget, hf, hfi, hMetric, hForward, hReadIso,
    hRead, hTargetOpen, hPushO, hR₀, hFiber, hNative, hAll, ?_⟩
  intro X hX x b hWeak
  let uG := G₀ (x.val.ofLp 0)
  let fG := G₀ b
  obtain ⟨du, hDu, hDerivative, hEnergy⟩ := hFirst X hX x
  refine ⟨du, hDu, hDerivative, hEnergy, ?_⟩
  obtain ⟨uH, fH, huH, hfH, _, _, hGreen⟩ :=
    (hTransport O hO hOreg).2.2.2 (x.val.ofLp 0) b hWeak
  have hPair (v : Lp Z 2 μ) (vH : Lp H 2 (μ.restrict O))
      (hV : (fun q : P => vH q) =ᵐ[μ.restrict O] fun q => Read (f q) (v (f q))) :
      (fun z : Off => I (originalActualAdjointEndCoefficient E e (pc z)
          ((C.fiberIsometry z).symm (G₀ v z.val)))) =ᵐ[mZ] fun z => vH (pc z) := by
    have hOn := hPcQ.ae_eq_comp hV
    filter_upwards [hAEW, (hAll v).1, hOn] with z hz hReadG hReadH
    rw [hReadG, hFiber z hz]
    exact hReadH.symm
  have hPunctured :=
    OriginalASDTransportedLocalGreenPairingGivesItsPuncturedConeEquation.the_same_transported_local_green_pair_gives_the_punctured_reference_equation_on_the_original_cover
      S hGeom s (fun q => (hFrames q).1) (fun q => (hFrames q).2.2.2)
      hWeightSmooth (fun q => (hWeightPos q).1) Gamma hGamma hFromDeck hToDeck hFree
      gram lower zero hGram hPos hLower hZero hOperator e q₀ O W hO hOtarget hEnd
      hW hWcompact hWU hMaps hSupport w hw hwPos hwRead hwDeck Read
      (fun q hq => hRead q (hOreg hq)) uH fH uG fG
      (hPair (x.val.ofLp 0) uH huH) (hPair b fH hfH) hGreen
  intro v hv
  exact hPunctured v hv.1 hv.2.1 hv.2.2

end KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftJoinsTheSameNativeLowPairAndPuncturedConeTests
