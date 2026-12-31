import KnotHolonomy.ProofExecution20261113.OriginalTheRealizedReferenceHasThoseRowsOnItsActualDenseCore
import KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationHigherWeightCore
open scoped Topology ContDiff Manifold ENNReal NNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 90000000

open private antisymmetricPart from
  KnotHolonomy.ProofExecution20261113.OriginalASDFrozenNativeCutoffHasItsActualTwoCompactCommutatorRows
open OriginalTheRealizedReferenceHasThoseRowsOnItsActualDenseCore
open OriginalTheActualGaugeTraceIsTheNegativeSumOfTheTwoNormalizedRows

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeOnSmoothVariationsDeterminesTheWholeScalarRow

universe u

private theorem scalar_sum_of_readings
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (p c r : Lp (NativeCoordinate 0) 2 μ)
    (h : ∀ᵐ q ∂μ, p q + c q = -r q) :
    p + c = -r := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add p c, Lp.coeFn_neg r, h] with q hp hr hq
  exact hp.trans (hq.trans hr.symm)

theorem the_actual_gauge_on_smooth_variations_determines_the_whole_scalar_row :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let φ := S.weight;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        g q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart E g (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    let Tr := originalScalarMetricTrace E g;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let m := S.order;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let enc := fun p k (x : X p k) =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
        (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
    ∀ Pm : X 1 m →L[ℝ] Y,
    ∀ C : X 1 m → X 1 m → ASDLinearization.TargetSpace S.measure (m+1),
    ∀ M : X 1 m →L[ℝ] X 1 m,
      ASDLinearization.Realizes E J S.atlas g S.measure
        S.reference Dref m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph E J S.atlas g S.measure
          S.reference Dref m φ 0} →
      (∀ (x y : X 1 m) (a b : Tensor 1),
        Phys 1 m x a → Phys 1 m y b →
        ∃ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (E.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * φ q) • originalAdjointCommutator (E.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d = 0 ∧
          ∀ᵐ q ∂μ,
            (WithLp.ofLp (C x y)).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y)).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y)).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y)).2 0 q = val 2 (sd d) q) →
      (∀ u : X 1 m, Continuous (C u)) →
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
      ∀ (β : X 1 m) (a : Tensor 1), Phys 1 m β a →
      ∀ (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
        (γ : X 1 m →L[ℝ] X 0 (m-1)),
        (∀ (x : X 1 m) (v : Tensor 1)
            (hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x) v →
          (fun q : P => (show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) q) =ᵐ[μ]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
              ASDDomains.coefficientBasis (fun _ => 1)
              (fun q => (φ q)⁻¹ • Tr
                (AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv) q) 0) →
        ∀ x : X 1 m,
          (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x)).1 0) =
            -(show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) := by
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : MeasurableSpace P := borel P
  intro E J g μ Aref Dref φ Tensor val sd Tr hφ hpos m X enc Phys
    Y Pm C M hPm hdense hCM hClin
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro β a ha DA γ hGauge z
  have hproj (k : ℕ) : Continuous (fun v : ASDDomains.JetSpace S.measure 0 k =>
      (show Lp (NativeCoordinate 0) 2 S.measure from v 0)) :=
    PiLp.continuous_apply 2 _ (0 : Fin (k+1))
  have hsc (k : ℕ) : Continuous (fun v : ASDLinearization.TargetSpace S.measure k =>
      (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp v).1 0)) :=
    (hproj (k-1)).comp (WithLp.continuous_fst 2 _ _)
  have hclosed : IsClosed {x : X 1 m |
      (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x)).1 0) =
            -(show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0)} :=
    isClosed_eq (((hsc m).comp (continuous_subtype_val.comp Pm.continuous)).add
      ((hsc (m+1)).comp (hClin β)))
      ((hproj (m-1)).comp (continuous_subtype_val.comp γ.continuous)).neg
  refine closure_minimal ?_ hclosed (hdense z)
  intro x hx
  obtain ⟨b, _, hvdata⟩ :=
    the_realized_reference_has_those_rows_on_its_actual_dense_core
      S hφ hpos Y Pm hPm x hx
  let v : Tensor 1 := fun q => φ q • b.val.val q
  obtain ⟨_, hv, hb, hvphys, T, _, hT, hp⟩ := hvdata
  obtain ⟨c, _, hc, _, _, _, hcorr⟩ := hCM β x a b.val.val ha hb
  have htrace :=
    (the_actual_gauge_trace_is_the_negative_sum_of_the_two_normalized_rows
      S hpos a b.val.val DA hv T c hT hc).2
  have hg := hGauge x v hv hvphys
  refine scalar_sum_of_readings
    (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0)
    (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x)).1 0)
    (show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) ?_
  filter_upwards [hp, hcorr, hg] with q hpq hcq hgq
  exact (congrArg₂ (fun s t : NativeCoordinate 0 => s + t) hpq.1 hcq.1).trans
    ((htrace q).trans (congrArg Neg.neg hgq.symm))

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := G.ambientT2;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace P := borel P;
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let φ := S.weight;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let val (p : ℕ) (T : Tensor p) (q : P) : NativeCoordinate p :=
      CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        g q ASDDomains.coefficientBasis (T q);
    let sd := fun (T : Tensor 2) (q : P) =>
      (ASDClosedGraph.selfDualPart E g (fun z => antisymmetricPart (T z)) q).toContinuousMultilinearMap;
    let Tr := originalScalarMetricTrace E g;
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ q, 0 < φ q) →
    let m := S.order;
    let X := fun p k => originalNativeSobolevSubmodule S p k;
    let enc := fun p k (x : X p k) =>
      (⟨x.val, by
        rw [← originalNativeSobolevSubmodule_has_exactly_the_original_carrier S p k]
        exact x.property⟩ : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k);
    let Phys := fun p k (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k
        (fun _ => 1) (enc p k x) a;
    ∀ Y : Submodule ℝ (ASDLinearization.TargetSpace S.measure m),
    ∀ Pm : X 1 m →L[ℝ] Y,
    ∀ C : X 1 m → X 1 m → ASDLinearization.TargetSpace S.measure (m+1),
    ∀ M : X 1 m →L[ℝ] X 1 m,
      ASDLinearization.Realizes E J S.atlas g S.measure
        S.reference Dref m φ 0 (X 1 m) Y Pm →
      Dense {z : X 1 m | ∃ y : Y, (z.val, y.val) ∈
        ASDLinearization.CoreGraph E J S.atlas g S.measure
          S.reference Dref m φ 0} →
      (∀ (x y : X 1 m) (a b : Tensor 1),
        Phys 1 m x a → Phys 1 m y b →
        ∃ c d : Tensor 2,
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
            c q ![v,w] = originalAdjointCommutator (E.Fiber q)
              (a q ![v]) (b q ![w])) ∧
          (∀ (q : P) (v : TangentSpace (𝓡 4) q), d q ![v,v] = 0) ∧
          (∀ (q : P) (v w : TangentSpace (𝓡 4) q),
              d q ![v,w] - d q ![w,v] =
                (2 * φ q) • originalAdjointCommutator (E.Fiber q)
                  (b q ![v]) (b q ![w])) ∧
          Tr d = 0 ∧
          ∀ᵐ q ∂μ,
            (WithLp.ofLp (C x y)).1 0 q = val 0 (-Tr c) q ∧
            (WithLp.ofLp (C x y)).2 0 q = val 2 (sd c) q ∧
            (WithLp.ofLp (C (M y) y)).1 0 q = 0 ∧
            (WithLp.ofLp (C (M y) y)).2 0 q = val 2 (sd d) q) →
      (∀ u : X 1 m, Continuous (C u)) →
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
      ∀ (β : X 1 m) (a : Tensor 1), Phys 1 m β a →
      ∀ (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
        (γ : X 1 m →L[ℝ] X 0 (m-1)),
        (∀ (x : X 1 m) (v : Tensor 1)
            (hv : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel v),
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 m φ (enc 1 m x) v →
          (fun q : P => (show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) q) =ᵐ[μ]
            CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
              ASDDomains.coefficientBasis (fun _ => 1)
              (fun q => (φ q)⁻¹ • Tr
                (AdjointFirstCovariantTensor.firstTensor E J g DA.val v hv) q) 0) →
        ∀ x : X 1 m,
          (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (Pm x).val).1 0) +
            (show Lp (NativeCoordinate 0) 2 S.measure from (WithLp.ofLp (C β x)).1 0) =
            -(show Lp (NativeCoordinate 0) 2 S.measure from (γ x).val 0) := the_actual_gauge_on_smooth_variations_determines_the_whole_scalar_row.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualGaugeOnSmoothVariationsDeterminesTheWholeScalarRow
