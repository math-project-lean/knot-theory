import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualLocalGraphRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholmPRO002LocalOrdinaryRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
open OriginalASDRegularSourcePRO002HigherActualLocalGraphRows
open OriginalASDRegularSourcePRO002HigherPhysicalRowRepresentatives
open OriginalASDRegularSourcePRO002HigherOriginalBracketRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDDataToCoulombQuotient
open ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace Pointwise Matrix.Norms.Elementwise
open private measurable_chart_piecewise from
  KnotHolonomy.ProofExecution20261113.OriginalASDTranslatedRegularEndHasTheSameFullReadAndOrderedWeakJets
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualOrdinaryCompletedRows
universe u

/-- The actual ordinary rough-connection coefficient calculation on the original
core extends to the very same realized low Pa and literal twelve coordinates.
The native return/admission problem is not an input or a conclusion here. -/
theorem same_original_Pa_has_its_actual_completed_ordinary_physical_rows :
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ q : P, 0 < S.weight q) →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (hcolor : Module.finrank ℝ ad = 3),
  let colorIdx := fun i : Fin 3 => Fin.cast hcolor.symm i;
  let κ := fun (i j l : Fin 3) =>
    b.repr (originalModelCommutatorBilinear (b (colorIdx j)) (b (colorIdx l))) (colorIdx i);
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →

    let T1 := ASDAdjoint.CovariantTensor E 1;
    let read1 := fun (T : T1) (i : Fin 4) (x : V) =>
      b.repr (fiber x (T (qMap x) ![dir x i]));
    let frameMat : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V => (fun i j : Fin 4 =>
      ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i : Matrix (Fin 4) (Fin 4) ℝ);
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      Real.sqrt (Matrix.det (gram x))) →
    let I := Fin 3 × Fin 4;
    let C := EuclideanSpace ℝ I;
    let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let loPair := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = loPair q then 1 else 0) + Hodge g (loPair q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let Aphys := fun (j : Fin 4) (x : V) => a (gram x) j;
    let φ := fun x : V => S.weight (qMap x);
    let read := fun (T : T1) (x : V) =>
      (WithLp.toLp 2 (fun r : I => read1 T r.2 x (colorIdx r.1)) : C);
    let target := fun (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E) (x : V) =>
      (WithLp.toLp 2 (fun r : I =>
        Fin.cases (read0 r₀ x (colorIdx r.1))
          (fun j : Fin 3 => 2 * b.repr (fiber x ((ASDClosedGraph.selfDualPart E g r₂)
            (qMap x) ![dir x (ASDGeometry.pairFirst (loPair j)),dir x (ASDGeometry.pairSecond (loPair j))]))
            (colorIdx r.1)) r.2) : C);
    ∃ (gV : SmoothMetric (n := 4) V) (A₀ : V → Fin 3 → Fin 4 → ℝ),
      ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ Uhat, ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      ContDiffOn ℝ ∞ φ Uhat ∧ (∀ x ∈ Uhat, 0 < φ x) ∧
      ContDiffOn ℝ ∞ A₀ Uhat ∧
      (∀ x ∈ Uhat, ∀ (j : Fin 4) (i l : Fin 3),
        AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
          (colorIdx i) (colorIdx l) (qMap x) (dir x j) =
          ∑ c : Fin 3, κ i c l * A₀ x c j) ∧
      let Γ := fun (x : V) (i j k : Fin 4) =>
        (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k;
      ContDiffOn ℝ ∞ Γ Uhat ∧
      ∀ (aPhys : T1) (freeze : P → ℝ),
        let frozen : T1 := fun q => freeze q • aPhys q;
        let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
          A₀ x c j + freeze (qMap x) * read1 aPhys j x (colorIdx c);
        let cov := fun (j : Fin 4) (x : V) =>
          Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
            (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
            (if r.1 = s.1 then Γ x j r.2 s.2 else 0));
        let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
          (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C);
        (∀ j, ContDiffOn ℝ ∞ (Aphys j) Uhat) ∧
        ∀ (O : Set V), IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
        let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
        let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
        let ΩO := c.source ∩ c ⁻¹' (coord '' O);
        let flat := (volume : Measure V).restrict O;
        let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
        ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →
        Measure.map qMap phys = μ.restrict ΩO →
        let lit := fun (p : ℕ) (T : ASDAdjoint.CovariantTensor E p) (z : V) =>
          (WithLp.toLp 2 (fun i : TensorHSReadout.Index 4 (Module.finrank ℝ ad) p =>
            b.repr (fiber z (T (qMap z) (fun j => dir z (i.1 j)))) i.2) : FullRead p);
        ∀ (SX : Submodule ℝ (ASDLinearization.SourceSpace μ 1))
          (TY : Submodule ℝ (ASDLinearization.TargetSpace μ 1))
          (hSX : (SX : Set _) = ASDLinearization.SourceSet E J S.atlas g μ S.reference Dref 1)
          (hTY : (TY : Set _) = ASDLinearization.TargetSet E J S.atlas g μ S.reference Dref 1)
          (Pa : SX →L[ℝ] TY),
          ASDLinearization.Realizes E J S.atlas g μ S.reference Dref 1 S.weight frozen SX TY Pa →
          ∃ (J0 : SX →L[ℝ] Lp C 2 flat) (JD : Fin 4 → SX →L[ℝ] Lp C 2 flat)
            (R : TY →L[ℝ] Lp C 2 flat),
            (∀ (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref 1) (x : SX),
              x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 1 1 b0 →
              ContDiffOn ℝ ∞ (read b0.val.val) O ∧
              ((fun z => J0 x z) =ᵐ[flat] read b0.val.val) ∧
              ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
                fun z => fderiv ℝ (read b0.val.val) z (d i)) ∧
            (∀ (x : SX) (i : Fin 4) (v : V → C), ContDiff ℝ ∞ v →
              HasCompactSupport v → tsupport v ⊆ O →
              (∫ z : V, inner ℝ (JD i x z) (v z) ∂flat) =
                -(∫ z : V, inner ℝ (J0 x z) (fderiv ℝ v z (d i)) ∂flat)) ∧
            (∀ (y : TY)
              (u0 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 0 0)
              (u2 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 2 0),
              y.val = WithLp.toLp 2 (u0.val,u2.val) →
              ∀ (T0 : ASDAdjoint.CovariantTensor E 0) (T2 : ASDAdjoint.CovariantTensor E 2),
              ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 0 0
                (fun _ => 1) u0 T0 →
              ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 2 0
                (fun _ => 1) u2 T2 →
              (fun z => R y z) =ᵐ[flat] fun z =>
                scalarReadTwelve hcolor (lit 0 T0 z) + twoReadTwelve hcolor (lit 2 T2 z)) ∧
            ∀ x : SX, ∀ᵐ z ∂flat,
              R (Pa x) z = (∑ i : Fin 4, Aphys i z (JD i x z)) + lower z (J0 x z) := by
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
  intro E J g Dref μ ad hGeo hWeight hWeightPos V F b d T0 hcolor colorIdx κ
    a₀ L Uhat c coord qMap U fiber read0 dir gram hOpen hCompact hClosure T1 read1
    frameMat hOriented I C G4 Hodge loPair raw a Aphys φ read target
  obtain ⟨gV,A0,hGram,hPos,hMetric,hPhi,hPhiPos,hA0,hA0Value,hGamma,hRows⟩ :=
    OriginalASDLinearizationToNativeFredholmPRO002LocalOrdinaryRows.the_same_actual_ordinary_body_rows_hold_for_the_original_rough_connection
      S hGeo hWeight hWeightPos hcolor a₀ L Uhat hOpen hCompact hClosure hOriented
  refine ⟨gV,A0,hGram,hPos,hMetric,hPhi,hPhiPos,hA0,hA0Value,hGamma,?_⟩
  intro aPhys freeze frozen Aref cov lower
  obtain ⟨hPrincipal,hCanonical⟩ := hRows aPhys freeze
  refine ⟨hPrincipal,?_⟩
  intro O hO hCO hOUc jac ρ ΩO flat phys hρ hρpos hMeasured lit SX TY hSX hTY Pa hPa
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI : BorelSpace P := ⟨rfl⟩
  have hOU : O ⊆ Uhat := subset_closure.trans hOUc
  have hChart : Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain E J a₀ :=
    subset_closure.trans hClosure
  let X0 := originalNativeSobolevSubmodule S 0 0
  let X2 := originalNativeSobolevSubmodule S 2 0
  have hX0 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 0
  have hX2 := originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 2 0
  let Y0 : TY →L[ℝ] X0 :=
    ((actualOriginalTargetScalarJetProjection S 1).comp TY.subtypeL).codRestrict X0 (fun y => by
      change (WithLp.ofLp y.val).1 ∈ (X0 : Set _)
      rw [hX0]
      apply actual_original_target_scalar_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  let Y2 : TY →L[ℝ] X2 :=
    ((actualOriginalTargetTwoFormJetProjection S 1).comp TY.subtypeL).codRestrict X2 (fun y => by
      change (WithLp.ofLp y.val).2 ∈ (X2 : Set _)
      rw [hX2]
      apply actual_original_target_two_form_jet_mem_sobolev_set S 1 y.val
      rw [←hTY]
      exact y.property)
  obtain ⟨C1,ch1,r1,hC1,hch1,hz1,hb1,hc1,hw1,hp1⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeo hWeight hWeightPos a₀ L Uhat O hOpen hO hCO hOUc hChart hρ hρpos hMeasured
        1 1 SX hSX
  obtain ⟨C0,ch0,r0,hC0,hch0,hz0,hb0,hc0,hw0,hp0⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeo hWeight hWeightPos a₀ L Uhat O hOpen hO hCO hOUc hChart hρ hρpos hMeasured
        0 0 X0 hX0
  obtain ⟨C2,ch2,r2,hC2,hch2,hz2,hb2,hc2,hw2,hp2⟩ :=
    OriginalASDRegularSourcePRO002HigherOrdinaryNativeWeakReads.the_same_actual_ordinary_body_chart_reads_every_native_order_and_tensor_rank
      S hGeo hWeight hWeightPos a₀ L Uhat O hOpen hO hCO hOUc hChart hρ hρpos hMeasured
        2 0 X2 hX2
  let e := oneReadTwelve hcolor
  let sig := e.toContinuousLinearEquiv.toContinuousLinearMap
  let tau0 := scalarReadTwelve hcolor
  let tau2 := twoReadTwelve hcolor
  let J0 : SX →L[ℝ] Lp C 2 flat := (sig.compLpL 2 flat).comp (r1 [])
  let JD (i : Fin 4) : SX →L[ℝ] Lp C 2 flat := (sig.compLpL 2 flat).comp (r1 [i])
  let R : TY →L[ℝ] Lp C 2 flat :=
    (tau0.compLpL 2 flat).comp ((r0 []).comp Y0) +
      (tau2.compLpL 2 flat).comp ((r2 []).comp Y2)
  have hOne (T : T1) (z : V) : sig (lit 1 T z) = read T z := by
    apply PiLp.ext
    rintro ⟨c,i⟩
    change oneReadTwelve hcolor (lit 1 T z) (c,i) = _
    rw [oneReadTwelve_value]
    have hv : (fun _ : Fin 1 => dir z i) = ![dir z i] := by
      funext j
      fin_cases j
      rfl
    change b.repr (fiber z (T (qMap z) (fun _ : Fin 1 => dir z i))) (colorIdx c) =
      b.repr (fiber z (T (qMap z) ![dir z i])) (colorIdx c)
    rw [hv]
  have hCore (b0 : ASDLinearization.InputCore E J S.atlas g μ S.reference Dref 1)
      (x : SX) (hx : x.val = ASDDomains.jetMap E J S.atlas g μ S.reference.val.val Dref 1 1 b0) :
      ContDiffOn ℝ ∞ (read b0.val.val) O ∧
      ((fun z => J0 x z) =ᵐ[flat] read b0.val.val) ∧
      ∀ i : Fin 4, (fun z => JD i x z) =ᵐ[flat]
        fun z => fderiv ℝ (read b0.val.val) z (d i) := by
    obtain ⟨hSmooth,hCore⟩ := hc1 b0 x hx
    have heq : (fun z => sig (lit 1 b0.val.val z)) = read b0.val.val := funext (hOne b0.val.val)
    have hs : ContDiffOn ℝ ∞ (read b0.val.val) O := by
      rw [←heq]
      exact sig.contDiff.comp_contDiffOn hSmooth
    refine ⟨hs,?_,?_⟩
    · filter_upwards [sig.coeFn_compLpL (r1 [] x),hCore [] (by simp)] with z hz hr
      change sig.compLpL 2 flat (r1 [] x) z = _
      rw [hz,hr]
      exact hOne b0.val.val z
    · intro i
      filter_upwards [sig.coeFn_compLpL (r1 [i] x),hCore [i] (by simp),
        ae_restrict_mem hO.measurableSet] with z hz hr hzo
      change sig.compLpL 2 flat (r1 [i] x) z = _
      rw [hz,hr]
      change sig (fderiv ℝ (lit 1 b0.val.val) z (d i)) = _
      rw [←heq]
      exact (congrArg (fun M => M (d i))
        ((sig.hasFDerivAt.comp z ((hSmooth.contDiffAt (hO.mem_nhds hzo)).differentiableAt
          (by simp)).hasFDerivAt).fderiv)).symm
  have hWeak (x : SX) (i : Fin 4) (v : V → C) (hv : ContDiff ℝ ∞ v)
      (hvC : HasCompactSupport v) (hvO : tsupport v ⊆ O) :
      (∫ z : V, inner ℝ (JD i x z) (v z) ∂flat) =
        -(∫ z : V, inner ℝ (J0 x z) (fderiv ℝ v z (d i)) ∂flat) := by
    exact same_fixed_isometry_preserves_the_actual_four_weak_derivatives e O (r1 [] x)
      (fun i => r1 [i] x) (fun i v hv hc hs => hw1 x [] i (by simp) v hv hc hs)
      i v hv hvC hvO
  have hAEFlat : ∀ᵐ z ∂flat, z ∈ O := ae_restrict_mem hO.measurableSet
  have hPhysAC : phys ≪ flat := withDensity_absolutelyContinuous _ _
  have hAEPhys : ∀ᵐ z ∂phys, z ∈ O := hPhysAC.ae_le hAEFlat
  let rhoLocal := O.piecewise ρ (fun _ => 0)
  have hRhoLocal : Measurable rhoLocal :=
    measurable_chart_piecewise hO (hρ.continuousOn.mono hOU) 0
  have hRhoEq : (fun z => ENNReal.ofReal (rhoLocal z)) =ᵐ[flat]
      fun z => ENNReal.ofReal (ρ z) := hAEFlat.mono fun z hz =>
    congrArg ENNReal.ofReal (Set.piecewise_eq_of_mem _ _ _ hz)
  have hRhoAE : AEMeasurable (fun z => ENNReal.ofReal (ρ z)) flat :=
    (hRhoLocal.ennreal_ofReal.aemeasurable).congr hRhoEq
  have hFlatAC : flat ≪ phys := withDensity_absolutelyContinuous' hRhoAE
    (hAEFlat.mono fun z hz => (ENNReal.ofReal_pos.mpr (hρpos z (hOU hz))).ne')
  have hCoord : ContDiff ℝ ∞ coord := contDiff_const.add L.contDiff
  have hTarget (z : V) (hz : z ∈ Uhat) : coord z ∈ c.target := (hChart hz).1
  have hqCont : ContinuousOn qMap Uhat :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a₀).comp hCoord.continuous.continuousOn hTarget
  let qLocal := O.piecewise qMap (fun _ => a₀)
  have hqLocal : Measurable qLocal := measurable_chart_piecewise hO (hqCont.mono hOU) a₀
  have hqEq : qLocal =ᵐ[phys] qMap := hAEPhys.mono fun z hz => Set.piecewise_eq_of_mem _ _ _ hz
  have hqMP : MeasurePreserving qLocal phys (μ.restrict ΩO) :=
    ⟨hqLocal,(Measure.map_congr hqEq).trans hMeasured⟩
  have hqQMP : Measure.QuasiMeasurePreserving qLocal phys μ :=
    ⟨hqLocal,hqMP.map_eq ▸ Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  have hOut (y : TY)
      (u0 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 0 0)
      (u2 : ASDDomains.Sobolev E J S.atlas g μ S.reference.val.val Dref 2 0)
      (hy : y.val = WithLp.toLp 2 (u0.val,u2.val))
      (T0 : ASDAdjoint.CovariantTensor E 0) (T2 : ASDAdjoint.CovariantTensor E 2)
      (hP0 : ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 0 0
        (fun _ => 1) u0 T0)
      (hP2 : ASDDomains.PhysicalRealization E J S.atlas g μ S.reference.val.val Dref 2 0
        (fun _ => 1) u2 T2) :
      (fun z => R y z) =ᵐ[flat] fun z => tau0 (lit 0 T0 z) + tau2 (lit 2 T2 z) := by
    have hn0 : (fun q => (Y0 y).val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T0 q) := by
      change (fun q => (WithLp.ofLp y.val).1 0 q) =ᵐ[μ] _
      rw [hy]
      exact same_original_unweighted_physical_realization_has_its_actual_zero_read S 0 0 u0 T0 hP0
    have hn2 : (fun q => (Y2 y).val 0 q) =ᵐ[μ] fun q =>
        CFCMetricReadout.originalTensorReadout ad g q ASDDomains.coefficientBasis (T2 q) := by
      change (fun q => (WithLp.ofLp y.val).2 0 q) =ᵐ[μ] _
      rw [hy]
      exact same_original_unweighted_physical_realization_has_its_actual_zero_read S 2 0 u2 T2 hP2
    have hr0 : (fun z => r0 [] (Y0 y) z) =ᵐ[phys] lit 0 T0 := by
      filter_upwards [hz0 (Y0 y),hqQMP.ae hn0,hqEq,hAEPhys] with z hz hn hq ho
      change (Y0 y).val 0 (qLocal z) =
        CFCMetricReadout.originalTensorReadout ad g (qLocal z) ASDDomains.coefficientBasis (T0 (qLocal z)) at hn
      rw [hq] at hn
      exact hz.trans ((congrArg (ch0 z) hn).trans (hch0 z ho T0))
    have hr2 : (fun z => r2 [] (Y2 y) z) =ᵐ[phys] lit 2 T2 := by
      filter_upwards [hz2 (Y2 y),hqQMP.ae hn2,hqEq,hAEPhys] with z hz hn hq ho
      change (Y2 y).val 0 (qLocal z) =
        CFCMetricReadout.originalTensorReadout ad g (qLocal z) ASDDomains.coefficientBasis (T2 (qLocal z)) at hn
      rw [hq] at hn
      exact hz.trans ((congrArg (ch2 z) hn).trans (hch2 z ho T2))
    filter_upwards [Lp.coeFn_add (tau0.compLpL 2 flat (r0 [] (Y0 y)))
      (tau2.compLpL 2 flat (r2 [] (Y2 y))),tau0.coeFn_compLpL (r0 [] (Y0 y)),
      tau2.coeFn_compLpL (r2 [] (Y2 y)),hFlatAC.ae_le hr0,hFlatAC.ae_le hr2]
      with z hadd h0 h2 hr0 hr2
    change (tau0.compLpL 2 flat (r0 [] (Y0 y)) + tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _
    change (tau0.compLpL 2 flat (r0 [] (Y0 y)) + tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _ at hadd
    change (tau0.compLpL 2 flat (r0 [] (Y0 y))) z = tau0 (r0 [] (Y0 y) z) at h0
    change (tau2.compLpL 2 flat (r2 [] (Y2 y))) z = tau2 (r2 [] (Y2 y) z) at h2
    rw [hadd]
    change (tau0.compLpL 2 flat (r0 [] (Y0 y))) z +
      (tau2.compLpL 2 flat (r2 [] (Y2 y))) z = _
    rw [h0,h2,hr0,hr2]
  have hTargetNormalize (T0 : T0) (F2 : ASDClosedGraph.TwoForm E) (z : V) :
      tau0 (lit 0 (fun q => (S.weight q)⁻¹ • T0 q) z) +
        tau2 (lit 2 (fun q => (S.weight q)⁻¹ •
          (ASDClosedGraph.selfDualPart E g F2 q).toContinuousMultilinearMap) z) =
      (φ z)⁻¹ • target T0 F2 z := by
    have hEmpty : (fun j : Fin 0 => dir z (Fin.elim0 j)) =
        (0 : Fin 0 → TangentSpace (𝓡 4) (qMap z)) := Subsingleton.elim _ _
    have hPair (i j : Fin 4) : (fun t : Fin 2 => dir z (![i,j] t)) =
        ![dir z i,dir z j] := by
      funext t
      fin_cases t <;> rfl
    apply PiLp.ext
    rintro ⟨c,i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tau0,tau2,scalarReadTwelve,twoReadTwelve,twoReadTwelveValues,lit,target,read0,φ,colorIdx,hEmpty,hPair]
    · simp [tau0,tau2,scalarReadTwelve,twoReadTwelve,twoReadTwelveValues,lit,target,φ,colorIdx,loPair,hEmpty,hPair,
        map_smul,smul_eq_mul,mul_left_comm]
  refine ⟨J0,JD,R,hCore,hWeak,hOut,?_⟩
  apply same_original_realized_graph_retains_its_actual_fixed_local_rows S 1 S.weight frozen
    SX TY hSX hTY Pa hPa flat J0 JD R Aphys lower
  intro z hz x y hx hy
  obtain ⟨b0,u0,u2,hIn,hOut0,hRepresent⟩ :=
    same_original_core_graph_has_its_canonical_normalized_physical_outputs S 1 S.weight
      (fun q => (hWeightPos q).ne') frozen z hz
  obtain ⟨T0,F2,hExt,hDiv,hActual⟩ := hCanonical 1 b0
  have hPhysical := hRepresent T0 F2 hExt (by
    intro q t
    have hEmpty : (0 : Fin 0 → TangentSpace (𝓡 4) q) = Fin.elim0 := Subsingleton.elim _ _
    rw [←hEmpty]
    exact hDiv q t)
  have hReturn := hOut y u0 u2 (hy.trans hOut0)
    (fun q => (S.weight q)⁻¹ • T0 q)
    (fun q => (S.weight q)⁻¹ • (ASDClosedGraph.selfDualPart E g F2 q).toContinuousMultilinearMap)
    hPhysical.1 hPhysical.2
  have hCoreRead := hCore b0 x (hx.trans hIn)
  filter_upwards [hReturn,hCoreRead.2.1,ae_all_iff.2 hCoreRead.2.2,hAEFlat]
    with q hr hj hd hq
  rw [hTargetNormalize,hActual q (hOU hq)] at hr
  rw [hr,hj]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hd i]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualOrdinaryCompletedRows
