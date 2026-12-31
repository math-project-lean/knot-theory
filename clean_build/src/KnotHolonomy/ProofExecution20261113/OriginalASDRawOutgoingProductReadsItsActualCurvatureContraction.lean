import KnotHolonomy.ProofExecution20261113.OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction
import KnotHolonomy.ProofExecution20261113.OriginalASDProductReferenceHasItsActualZeroTimeCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDEndProductHasItsActualContinuousSignedTangentSections

noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRawOutgoingProductReadsItsActualCurvatureContraction

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2515 : Prop :=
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Time := ↥(Set.Ioi (1 : ℝ))
  let Boundary := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)
  let Cyl := fun e : Bool => Boundary e × Time
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ)
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ)
  let cylVol := fun e : Bool => (baseVol e).prod timeVol
  let parameter : (e : Bool) → Cyl e → UnitS3 × Completion.PositiveTime := fun e z =>
    (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e
  S.GeometryConditions →
  OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
      (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let m := S.order;
    let A := X 1 (m-1);
    let Y := X 2 (m-2);
    let qForm (a : Tensor 1) (da : (q : P) → (Fin 2 → Tan q) → ASDAdjoint.Fiber E q)
        (q : P) (v w : Tan q) :=
      da q ![v,w] - da q ![w,v] +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w]);
    ∃ (cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P))
      (offAxis : ∀ e (z : Cyl e), endMap e (parameter e z) ∉ Set.range (Completion.surfaceMap disk))
      (frame : ∀ e (q : region e), Fin 4 → Tan q.val)
      (coeff : P → Fin 4 → Fin 4 → ℝ)
      (Fref : ASDClosedGraph.TwoForm E),
      (∀ e (z : Cyl e), ASDGeometry.endPoint G e (parameter e z) (offAxis e z) = (cyl e z).val) ∧
      (∀ e (z : Cyl e), readTime e (cyl e z).val = z.2.val) ∧
      (∀ e, Measure.map (fun z : Cyl e => (cyl e z).val) (cylVol e) = μ.restrict (region e)) ∧
      (∀ e (z : Cyl e) i,
        let p := parameter e z
        let hp := offAxis e z
        let Kb := ASDGeometry.endKnot (K := K) e
        let b := ASDGeometry.endBoundaryPoint G e p hp
        let spatial := fun j : Fin 3 =>
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
            (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b j)
        let input : Fin 4 → TangentSpace Completion.ambientEndModel p :=
          Fin.cons (0, ASDGeometry.endTimeSign e) (fun j => (spatial j, 0))
        HEq (frame e (cyl e z) i) (ASDGeometry.endVector G e p hp (input i))) ∧
      (∀ e i, Continuous (fun q : region e => (⟨q.val, frame e q i⟩ : TangentBundle (𝓡 4) P))) ∧
      (∀ e (q : region e) i j, g.tensor q.val (frame e q i) (frame e q j) = if i = j then 1 else 0) ∧
      (∀ e (q : region e), 0 < ASDGeometry.orientationForm G q.val (frame e q)) ∧
      (∀ i j, Measurable (fun q => coeff q i j)) ∧
      (∀ q i j, |coeff q i j| ≤ 1) ∧
      (∀ (q : region true) i j, coeff q.val i j =
        g.tensor q.val (frame true q i) (CovariantSobolev.metricFrame g q.val j)) ∧
      (∀ (q : region true) i, frame true q i =
        ∑ j : Fin 4, coeff q.val i j • CovariantSobolev.metricFrame g q.val j) ∧
      ASDClosedGraph.CurvatureRepresents E Aref Fref ∧
      (∀ F' : ASDClosedGraph.TwoForm E, ASDClosedGraph.CurvatureRepresents E Aref F' → F' = Fref) ∧
      (∀ (q : region true) (j : Fin 3), Fref q.val ![frame true q 0, frame true q j.succ] = 0) ∧
      let nC := ASDDomains.coefficientDimension
      let W := EuclideanSpace ℝ (Fin 3 × Fin nC)
      ∃ (D : A →L[ℝ] Y) (Alt : Y →L[ℝ] Y) (B : A →L[ℝ] A →L[ℝ] Y) (CB : ℝ),
      let inc : A → Y := fun x => Alt (D x) + B x x;
      ‖D‖ ≤ 1 ∧ ‖Alt‖ ≤ 2 ∧ 0 ≤ CB ∧
      (∀ x y : A, ‖B x y‖ ≤ CB * ‖x‖ * ‖y‖) ∧ Continuous inc ∧
      (∀ x y : A, ‖inc x - inc y‖ ≤
        (2 + CB * (‖x‖ + ‖y‖)) * ‖x - y‖) ∧
      (∀ (x y : A) (a b : Tensor 1), Phys 1 (m-1) x a → Phys 1 (m-1) y b →
        ∃ c : Tensor 2, Phys 2 (m-2) (B x y) c ∧
          ∀ᵐ q ∂μ, ∀ v w : Tan q,
            c q ![v,w] = originalAdjointCommutator (E.Fiber q) (a q ![v]) (b q ![w])) ∧
      (∀ (a : Core 1 (m-1)) (x : A), x.val = coreJet 1 (m-1) a →
        ∃ c : Core 2 (m-2), (inc x).val = coreJet 2 (m-2) c ∧
          ∀ (q : P) (v w : Tan q),
            c.val.val q ![v,w] = qForm a.val.val
              (CovariantSobolev.jetAt ad g Dref.val a.val.val 1) q v w) ∧
      (∀ x : A, ∃ (a : Tensor 1) (da c : Tensor 2),
        Phys 1 (m-1) x a ∧ Phys 2 (m-2) (D x) da ∧
        CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis a da ∧
        Phys 2 (m-2) (inc x) c ∧
        (∀ (q : P) (v : Tan q), c q ![v,v] = 0) ∧
        ∀ᵐ q ∂μ, ∀ v w : Tan q, c q ![v,w] = qForm a (fun z directions => da z directions) q v w) ∧
      ∀ (T : Set ℝ), MeasurableSet T → T ⊆ Set.Ioi 1 →
        let C := {q : P | q ∈ region true ∧ readTime true q ∈ T}
        let μC := μ.restrict C
        let target := ((volume : Measure ℝ).restrict T).prod (baseVol true)
        let readProduct := fun z : Cyl true => (z.2.val,z.1)
        let j := fun z : Cyl true => (cyl true z).val
        let fiberCut := (fun z : Cyl true => z.2.val) ⁻¹' T
        let time := fun q => ∑ i : Fin 4, coeff q 0 i • CovariantSobolev.metricFrame g q i
        let space := fun q (l : Fin 3) => ∑ i : Fin 4, coeff q l.succ i • CovariantSobolev.metricFrame g q i
        MeasurableSet C ∧ MeasurableEmbedding readProduct ∧ MeasurableEmbedding j ∧
        Measure.map readProduct ((cylVol true).restrict fiberCut) = target ∧
        Measure.map j ((cylVol true).restrict fiberCut) = μC ∧
        (∀ (f : P → W) (fprod : ℝ × Boundary true → W),
          (∀ z ∈ fiberCut, fprod (readProduct z) = f (j z)) →
          (MemLp f 2 μC ↔ MemLp fprod 2 target) ∧ eLpNorm f 2 μC = eLpNorm fprod 2 target) ∧
          ∃ (L : Y →L[ℝ] Lp W 2 μC) (C₁ : ℝ),
            0 ≤ C₁ ∧ ‖L‖ ≤ C₁ ∧
            (∀ y : Y, ∀ᵐ q ∂μC, ∀ j : Fin 3, ∀ α : Fin nC,
              L y q (j,α) =
                ∑ i : Fin 4, ∑ k : Fin 4, coeff q 0 i * coeff q j.succ k * (y.val.ofLp 0) q (![i,k],α)) ∧
            (∀ (y : Y) (c : Tensor 2), Phys 2 (m-2) y c →
              ∀ᵐ q ∂μC, ∀ j : Fin 3, ∀ α : Fin nC,
                L y q (j,α) =
                  CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
                    (c q ![time q,space q j]) α) ∧
            (∀ (y : Y) (c : Tensor 2), Phys 2 (m-2) y c →
              ∀ᵐ q ∂μC, ∀ (hq : q ∈ region true) (j : Fin 3) (α : Fin nC),
                L y q (j,α) =
                  CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
                    ((((fun z : P => (Fref z).toContinuousMultilinearMap) : Tensor 2) + c) q
                      ![frame true ⟨q,hq⟩ 0, frame true ⟨q,hq⟩ j.succ]) α) ∧
            Continuous (fun x : A => L (inc x)) ∧
            (∀ x y : A, ‖L (inc x) - L (inc y)‖ ≤
               (C₁ * (2 + CB * (‖x‖ + ‖y‖))) * ‖x - y‖)

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- Read the original curvature increment through the signed sections of the same outgoing cylinder. -/
theorem the_same_original_raw_outgoing_product_reads_its_actual_curvature_contraction :
    ExpectedWholeB2515.{u} := by
  classical
  unfold ExpectedWholeB2515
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
  intro E J g Aref Dref μ ad Tan Time Boundary Cyl baseVol timeVol cylVol parameter endMap
    hGeom hFrames region readTime hOpen hRegion hReadTime Tensor Jet Native Core coreJet X hX enc Phys
    m A Y qForm
  obtain ⟨cyl, _, hCylTime, hCylMeasure, hCut, _, _, hSections⟩ :=
    OriginalASDEndProductHasItsActualContinuousSignedTangentSections.the_same_original_end_product_has_its_actual_continuous_signed_tangent_sections.{u, 0}
      S hGeom region readTime hOpen hRegion hReadTime
  obtain ⟨offAxis, frame, hPoint, hFrame, hContinuous, hMetric, hOrientation⟩ := hSections
  let U : TopologicalSpace.Opens P := ⟨region true, hOpen true⟩
  obtain ⟨coeff, hCoeffMeasurable, _, hCoeffMetric, hExpand, _, hCoeffBound⟩ :=
    OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates.the_same_original_physical_tangent_fields_have_their_actual_measurable_metric_coordinates.{u}
      S hFrames U 4 (fun i q => frame true q i) (hContinuous true)
  have hBound : ∀ q i j, |coeff q i j| ≤ 1 :=
    hCoeffBound (fun q i => le_of_eq (by simpa using hMetric true q i i))
  obtain ⟨Fref, hRepresents, hUnique, _, hReferenceEnd⟩ :=
    OriginalASDProductReferenceHasItsActualZeroTimeCurvature.the_same_original_product_reference_has_its_actual_zero_time_curvature.{u}
      S hGeom
  have hZeroOnCylinder (z : Cyl true) (l : Fin 3) :
      Fref (cyl true z).val ![frame true (cyl true z) 0, frame true (cyl true z) l.succ] = 0 := by
    let p := parameter true z
    let hp := offAxis true z
    let Kb := ASDGeometry.endKnot (K := K) true
    let b := ASDGeometry.endBoundaryPoint G true p hp
    let spatial := fun i : Fin 3 =>
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b
        (KnotHolonomy.Dots.Development.SphereIntegration.patchedConeFrame Kb (ν : ℝ) 1 b i)
    let input : Fin 4 → TangentSpace Completion.ambientEndModel p :=
      Fin.cons (0, ASDGeometry.endTimeSign true) (fun i => (spatial i, 0))
    let v := ASDGeometry.endVector G true p hp (input 0)
    let w := ASDGeometry.endVector G true p hp (input l.succ)
    have hv : frame true (cyl true z) 0 = v := eq_of_heq (hFrame true z 0)
    have hw : frame true (cyl true z) l.succ = w := eq_of_heq (hFrame true z l.succ)
    have hReference : Fref (ASDGeometry.endPoint G true p hp) ![v,w] = 0 :=
      ((hReferenceEnd true p z.2.property hp).2.2.1 (input 0) (input l.succ) rfl).1
    rw [hv, hw]
    exact (hPoint true z) ▸ hReference
  have hZero (q : region true) (l : Fin 3) :
      Fref q.val ![frame true q 0, frame true q l.succ] = 0 := by
    let vanishes (x : region true) : Prop :=
      Fref x.val ![frame true x 0, frame true x l.succ] = 0
    exact (congrArg vanishes ((cyl true).apply_symm_apply q)).mp
      (hZeroOnCylinder ((cyl true).symm q) l)
  obtain ⟨D, Alt, B, CB, hD, hAlt, hCB, hB, hIncContinuous, hIncDiff, hBracket, hCore, hWeak,
    hContraction⟩ :=
    OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction.the_same_original_raw_curvature_supplies_its_actual_restricted_time_contraction.{u}
      S hGeom X hX
  refine ⟨cyl, offAxis, frame, coeff, Fref, hPoint, hCylTime, hCylMeasure, hFrame, hContinuous,
    hMetric, hOrientation, hCoeffMeasurable, hBound, hCoeffMetric, hExpand, hRepresents, hUnique,
    hZero, ?_⟩
  intro nC W
  refine ⟨D, Alt, B, CB, hD, hAlt, hCB, hB, hIncContinuous, hIncDiff, hBracket, hCore, hWeak, ?_⟩
  intro T hT hSubset C μC target readProduct toPhysical fiberCut time space
  obtain ⟨hReadProduct, hToPhysical, hC, hMapProduct, hMapPhysical, hLp⟩ := hCut true T hT hSubset
  refine ⟨hC, hReadProduct, hToPhysical, hMapProduct, hMapPhysical, hLp W 2, ?_⟩
  obtain ⟨L, C₁, hC₁, hNorm, hEntries, hPhysical, hContinuousInc, hLipschitzInc⟩ :=
    hContraction C hC (fun q i => coeff q 0 i) (fun q l i => coeff q l.succ i)
      (hCoeffMeasurable 0) (fun l => hCoeffMeasurable l.succ) (fun q => hBound q 0)
      (fun q l => hBound q l.succ)
  refine ⟨L, C₁, hC₁, hNorm, hEntries, hPhysical, ?_, hContinuousInc, hLipschitzInc⟩
  intro y c hRealizes
  filter_upwards [hPhysical y c hRealizes] with q hRead
  intro hq l α
  have hTime : time q = frame true ⟨q,hq⟩ 0 := (hExpand ⟨q,hq⟩ 0).symm
  have hSpace : space q l = frame true ⟨q,hq⟩ l.succ := (hExpand ⟨q,hq⟩ l.succ).symm
  have hReadAt : L y q (l,α) =
      CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis q
        (c q ![time q,space q l]) α := hRead l α
  rw [hTime, hSpace] at hReadAt
  have hFull : (((fun z : P => (Fref z).toContinuousMultilinearMap) : Tensor 2) + c) q
      ![frame true ⟨q,hq⟩ 0, frame true ⟨q,hq⟩ l.succ] =
      c q ![frame true ⟨q,hq⟩ 0, frame true ⟨q,hq⟩ l.succ] := by
    change Fref q ![frame true ⟨q,hq⟩ 0, frame true ⟨q,hq⟩ l.succ] +
      c q ![frame true ⟨q,hq⟩ 0, frame true ⟨q,hq⟩ l.succ] = _
    rw [hZero ⟨q,hq⟩ l, zero_add]
  rw [hFull]
  exact hReadAt

end KnotHolonomy.ProofExecution20261113.OriginalASDRawOutgoingProductReadsItsActualCurvatureContraction
