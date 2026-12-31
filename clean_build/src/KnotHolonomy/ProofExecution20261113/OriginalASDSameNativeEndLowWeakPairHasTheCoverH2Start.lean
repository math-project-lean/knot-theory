import KnotHolonomy.ProofExecution20261113.OriginalASDTimeShiftJoinsTheSameNativeLowPairAndPuncturedConeTests
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedFullAxisReferencePairGivesItsSameH2OnTheAnchor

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


namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndLowWeakPairHasTheCoverH2Start

universe u

set_option linter.style.haveILetI false in
theorem the_actual_native_end_low_pair_has_its_same_measured_cover_h2_start :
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
                let τ := fun x : V => ρ x * (w x)^2;
                let physShift := flat.withDensity (fun x => ENNReal.ofReal (τ x));
                let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
                let lith := (stdOrthonormalBasis ℝ ad).repr;
                let δ := fun (v : V → F) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
                let Weak := fun (B : Set V) (k : ℕ) (jet : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
                  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
                    ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                      (∫ x : V, inner ℝ (jet (i :: word) x) (v x) ∂(vol.restrict B)) =
                        -(∫ x : V, inner ℝ (jet word x) (δ v i x) ∂(vol.restrict B));
                ∀ x₀ ∈ W,
                  ∃ D R η Dseed : ℝ,
                    0 < D ∧ 0 < R ∧ 0 < η ∧ η < 1 ∧ 0 < Dseed ∧ Metric.closedBall x₀ R ⊆ W ∧
                    let outer := Metric.ball x₀ R;
                    let innerBall := Metric.ball x₀ (η * R);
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
                              (∀ v : V → ad, CoverTest (W \ AX) v →
                                Integrable (fun z : V => inner ℝ (uG z) (Qstar v z)) phys ∧
                                Integrable (fun z : V => inner ℝ (fG z) (v z)) phys ∧
                                (∫ z : V, inner ℝ (uG z) (Qstar v z) ∂phys) =
                                  ∫ z : V, inner ℝ (fG z) (v z) ∂phys) ∧
                              ∃ uShift fShift : Lp ad 2 physShift,
                                ((fun x : V => uShift x) =ᵐ[flat] fun x => uG x) ∧
                                ((fun x : V => fShift x) =ᵐ[flat] fun x => fG x) ∧
                                ‖uShift‖ ≤ Dseed * ‖uG‖ ∧ ‖fShift‖ ≤ Dseed * ‖fG‖ ∧
                                (∀ v : V → ad, CoverTest W v →
                                  (∫ x : V, inner ℝ (uShift x) (Pcover v x) ∂physShift) =
                                    ∫ x : V, inner ℝ (fShift x) (v x) ∂physShift) ∧
                                ∃ f₀ : Lp F 2 (vol.restrict outer),
                                  ((fun x : V => f₀ x) =ᵐ[vol.restrict outer] fun x => lith (fG x)) ∧
                                  ‖f₀‖ ≤ Dseed * ‖fG‖ ∧
                                  ∃ jets : List (Fin 4) → Lp F 2 (vol.restrict innerBall),
                                    Weak innerBall 2 jets ∧
                                    ((fun x : V => jets [] x) =ᵐ[vol.restrict innerBall] fun x => lith (uG x)) ∧
                                    (∀ i : Fin 4, (fun x : V => jets [i] x) =ᵐ[vol.restrict innerBall]
                                      fun x => lith (du i x)) ∧
                                    ∀ word : List (Fin 4), word.length ≤ 2 →
                                      ‖jets word‖ ≤ Dseed * (‖uG‖ + ‖fG‖) := by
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
    flat phys mZ Qstar τ physShift F lith δ Weak x₀ hx₀
  letI : Fintype Gamma := iGamma
  obtain ⟨D, hD, hCover⟩ :=
    OriginalASDTimeShiftJoinsTheSameNativeLowPairAndPuncturedConeTests.the_same_actual_low_solution_and_corrected_source_give_their_transported_cone_first_jets_and_green_tests
      S hGeom reducible hRegular hFrames region readTime hOpen hRegion hTime
      e s q₀ Gamma hGamma hFromDeck hToDeck hFree gram lower zero hGram hPos hLower hZero hOperator
      O W hO hOsub hW hWcompact hWU hMaps hSupport w hw hwPos hwRead hwDeck B hB
  obtain ⟨R, η, Dseed, hR, hη, hηone, hDseed, hClosed, hSeed⟩ :=
    OriginalASDTransportedFullAxisReferencePairGivesItsSameH2OnTheAnchor.the_actual_transported_full_axis_pair_supplies_the_same_two_order_anchor_seed
      S hGeom C.positive_order s W hW hWcompact hWU w hw hwPos hwRead gram lower zero hGram hPos
      hLower hZero hOperator x₀ hx₀
  refine ⟨D, R, η, Dseed, hD, hR, hη, hηone, hDseed, hClosed, ?_⟩
  intro outer innerBall a ha p0 hp0 tail
  obtain ⟨f, Read, R₀, R₁, G₀, hSource, hTarget, hf, hfi, hMetric, hForward, hReadIso,
    hRead, hTargetOpen, hPushO, hR₀, hFiber, hNative, hAll, hLow⟩ := hCover a ha p0 hp0
  refine ⟨f, Read, R₀, R₁, G₀, hSource, hTarget, hf, hfi, hMetric, hForward, hReadIso,
    hRead, hTargetOpen, hPushO, hR₀, hFiber, hNative, hAll, ?_⟩
  intro X hX x b hWeak
  let uG := G₀ (x.val.ofLp 0)
  let fG := G₀ b
  obtain ⟨du, hDu, hDerivative, hEnergy, hGreen⟩ := hLow X hX x b hWeak
  exact ⟨du, hDu, hDerivative, hEnergy, hGreen,
    hSeed uG fG du hDerivative (fun v hv => (hGreen v hv).2.2)⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDSameNativeEndLowWeakPairHasTheCoverH2Start
