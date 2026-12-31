import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedReferenceEndHasTheSamePhysicalFourierCutoffGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarReadHasItsActualFirstWeakTimeJet
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeEndEntranceHasItsExactBufferedNormalGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1335:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6073625f1ee8_B1335_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open scoped InnerProductSpace

private abbrev endTimeSet : Set ℝ := Ioi 1
private abbrev tailVolume := (volume : Measure ℝ).restrict endTimeSet
private abbrev temporalTest (ψ : ℝ → ℝ) :=
  ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ endTimeSet

section ModalTime
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private abbrev TimeLp := Lp V 2 tailVolume

private theorem modal_memLp (b : HilbertBasis ℕ ℂ V) (j : ℕ) (f : TimeLp (V := V)) :
    MemLp (fun t : ℝ => b.repr (f t) j) 2 tailVolume := by
  have hEq : (fun t : ℝ => b.repr (f t) j) =
      (innerSL ℂ (b j)) ∘ (fun t : ℝ => f t) := by
    funext t
    exact b.repr_apply_apply (f t) j
  rw [hEq]
  exact (innerSL ℂ (b j)).comp_memLp f

private theorem complex_test_memLp {ψ : ℝ → ℝ} (hs : Continuous ψ) (hc : HasCompactSupport ψ) :
    MemLp (fun t => (ψ t : ℂ)) 2 tailVolume :=
  (Complex.continuous_ofReal.comp hs).memLp_of_hasCompactSupport (hc.comp_left (by simp))

private theorem modal_time_unique (b : HilbertBasis ℕ ℂ V) (f g : TimeLp (V := V))
    (h : ∀ (j : ℕ) (ψ : ℝ → ℝ), temporalTest ψ →
      (∫ t : ℝ, b.repr (f t) j * (ψ t : ℂ) ∂tailVolume) =
        ∫ t : ℝ, b.repr (g t) j * (ψ t : ℂ) ∂tailVolume) : f = g := by
  have hmode (j : ℕ) : ∀ᵐ t ∂tailVolume, b.repr (f t) j = b.repr (g t) j := by
    let d (t : ℝ) := b.repr (f t) j - b.repr (g t) j
    have hd : MemLp d 2 tailVolume := (modal_memLp b j f).sub (modal_memLp b j g)
    have hZero := (isOpen_Ioi (a := (1 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hd.locallyIntegrable (by norm_num)).locallyIntegrableOn endTimeSet)
      (fun ψ hψ hK hS => by
        have hφ := complex_test_memLp hψ.continuous hK
        have hl : Integrable (fun t : ℝ => b.repr (f t) j * (ψ t : ℂ)) tailVolume :=
          (modal_memLp b j f).integrable_mul hφ
        have hr : Integrable (fun t : ℝ => b.repr (g t) j * (ψ t : ℂ)) tailVolume :=
          (modal_memLp b j g).integrable_mul hφ
        have hpt (t : ℝ) : ψ t • d t =
            b.repr (f t) j * (ψ t : ℂ) - b.repr (g t) j * (ψ t : ℂ) := by
          rw [Complex.real_smul]
          dsimp [d]
          ring
        rw [integral_congr_ae (.of_forall hpt), integral_sub hl hr,
          h j ψ ⟨hψ.of_le (by simp), hK, hS⟩, sub_self])
    filter_upwards [hZero, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht hI
    exact sub_eq_zero.mp (ht hI)
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hmode] with t ht
  apply b.repr.injective
  exact lp.ext (funext ht)

variable [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

private def modalTest (b : HilbertBasis ℕ ℂ V) (j : ℕ) (η : ℝ → ℂ)
    (hη : MemLp η 2 tailVolume) : TimeLp (V := V) →ₗ[ℝ] ℂ where
  toFun f := ∫ t : ℝ, b.repr (f t) j * η t ∂tailVolume
  map_add' f g := by
    change (∫ t : ℝ, b.repr ((f + g) t) j * η t ∂tailVolume) =
      (∫ t : ℝ, b.repr (f t) j * η t ∂tailVolume) +
        ∫ t : ℝ, b.repr (g t) j * η t ∂tailVolume
    have hf : Integrable (fun t : ℝ => b.repr (f t) j * η t) tailVolume :=
      (modal_memLp b j f).integrable_mul hη
    have hg : Integrable (fun t : ℝ => b.repr (g t) j * η t) tailVolume :=
      (modal_memLp b j g).integrable_mul hη
    rw [← integral_add hf hg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with t ht
    change (f + g) t = f t + g t at ht
    rw [ht]
    simp only [HilbertBasis.repr_apply_apply, inner_add_right, add_mul]
  map_smul' r f := by
    change (∫ t : ℝ, b.repr ((r • f) t) j * η t ∂tailVolume) =
      r • ∫ t : ℝ, b.repr (f t) j * η t ∂tailVolume
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r f] with t ht
    change (r • f) t = r • f t at ht
    have hs : r • f t = (r : ℂ) • f t := (IsScalarTower.algebraMap_smul ℂ r (f t)).symm
    rw [ht, hs]
    simp only [HilbertBasis.repr_apply_apply, inner_smul_right, Complex.real_smul, mul_assoc]

private theorem bounded_weak_time_derivative {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (b : HilbertBasis ℕ ℂ V)
    (Read : X →L[ℝ] TimeLp (V := V)) (B : X → ℝ) (hB : ∀ x, B x ≤ ‖x‖)
    (hExists : ∀ x : X, ∃ d : TimeLp (V := V), ‖d‖ ≤ B x ∧
      ∀ (j : ℕ) (ψ : ℝ → ℝ), temporalTest ψ →
        (∫ t : ℝ, b.repr (d t) j * (ψ t : ℂ) ∂tailVolume) =
          -(∫ t : ℝ, b.repr (Read x t) j * ((deriv ψ t : ℝ) : ℂ) ∂tailVolume)) :
    ∃ D : X →L[ℝ] TimeLp (V := V), (∀ x : X, ‖D x‖ ≤ B x) ∧
      ∀ (x : X) (j : ℕ) (ψ : ℝ → ℝ), temporalTest ψ →
        (∫ t : ℝ, b.repr (D x t) j * (ψ t : ℂ) ∂tailVolume) =
          -(∫ t : ℝ, b.repr (Read x t) j * ((deriv ψ t : ℝ) : ℂ) ∂tailVolume) := by
  choose d hn hw using hExists
  have hPair (x : X) (j : ℕ) (ψ : ℝ → ℝ) (hψ : temporalTest ψ)
      (h0 : MemLp (fun t => (ψ t : ℂ)) 2 tailVolume)
      (h1 : MemLp (fun t => ((deriv ψ t : ℝ) : ℂ)) 2 tailVolume) :
      modalTest b j _ h0 (d x) = -modalTest b j _ h1 (Read x) := hw x j ψ hψ
  have coefficients {ψ : ℝ → ℝ} (hψ : temporalTest ψ) :
      MemLp (fun t => (ψ t : ℂ)) 2 tailVolume ∧
        MemLp (fun t => ((deriv ψ t : ℝ) : ℂ)) 2 tailVolume :=
    ⟨complex_test_memLp hψ.1.continuous hψ.2.1,
      complex_test_memLp (hψ.1.continuous_deriv (by norm_num)) hψ.2.1.deriv⟩
  let dL : X →ₗ[ℝ] TimeLp (V := V) :=
    { toFun := d
      map_add' := fun x y => modal_time_unique b (d (x + y)) (d x + d y) (by
        intro j ψ hψ
        obtain ⟨h0,h1⟩ := coefficients hψ
        let φ := modalTest b j _ h0
        let η := modalTest b j _ h1
        change φ (d (x + y)) = φ (d x + d y)
        have hX : φ (d x) = -η (Read x) := hPair x j ψ hψ h0 h1
        have hY : φ (d y) = -η (Read y) := hPair y j ψ hψ h0 h1
        have hXY : φ (d (x + y)) = -η (Read (x + y)) := hPair (x + y) j ψ hψ h0 h1
        rw [hXY, Read.map_add, η.map_add, φ.map_add, hX, hY, neg_add])
      map_smul' := fun r x => modal_time_unique b (d (r • x)) (r • d x) (by
        intro j ψ hψ
        obtain ⟨h0,h1⟩ := coefficients hψ
        let φ := modalTest b j _ h0
        let η := modalTest b j _ h1
        change φ (d (r • x)) = φ (r • d x)
        have hX : φ (d x) = -η (Read x) := hPair x j ψ hψ h0 h1
        have hRX : φ (d (r • x)) = -η (Read (r • x)) := hPair (r • x) j ψ hψ h0 h1
        rw [hRX, Read.map_smul, η.map_smul, φ.map_smul, hX, smul_neg]) }
  refine ⟨dL.mkContinuous 1 ?_, hn, hw⟩
  intro x
  change ‖d x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact (hn x).trans (hB x)

omit [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem padded_modal_integral (b : HilbertBasis ℕ ℂ V)
    (extend : TimeLp (V := V) →ₗᵢ[ℂ] Lp V 2 volume)
    (hExtend : ∀ g, (fun t : ℝ => extend g t) =ᵐ[volume]
      endTimeSet.indicator (fun t => g t))
    (g : TimeLp (V := V)) (j : ℕ) (η : ℝ → ℂ) :
    (∫ t : ℝ, b.repr (extend g t) j * η t) =
      ∫ t : ℝ, b.repr (g t) j * η t ∂tailVolume := by
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [hExtend g] with t ht
  by_cases hti : t ∈ endTimeSet <;> simp [ht, hti]

end ModalTime

run_cmd recordBoundary "UNIQUE_LINEAR_WEAK_TIME_JET"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option synthInstance.maxHeartbeats 700000 in
set_option maxHeartbeats 28000000 in
theorem the_same_completed_native_scalar_has_its_three_bounded_physical_end_reads :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let EndR := fun e : Bool => Lp Color 2 (baseVol e);
  let dt := (volume : Measure ℝ);
  let dtTail := dt.restrict timeSet;
  S.GeometryConditions → S.BoundaryIsFlat → S.EndWeightConditions (fun e : Bool => e = false) →
  (∀ a : P,
    @Measurable P (Model 4 →L[ℝ] Model 4) (borel P) (borel _)
      (fun q => ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ q))) →
  (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
    ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
    (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
      f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
    (∀ (k : ℤ) (z : Model 4),
      z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart →
      f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
    (∀ z ∈ ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart, 0 < f z)) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      let physVol := fun e : Bool => Measure.comap
        (fun q : ↥(region e) => (q.val : P)) (S.measure : Measure P);
      let Input := fun e : Bool => WithLp 2 (Lp Color 2 (physVol e) × Lp Color 2 (physVol e));
      let g := S.metricData.metric;
      let μ := S.measure;
      let Tensor := ASDAdjoint.CovariantTensor S.bundle 0;
      let Sob := fun k : ℕ => ASDDomains.Sobolev S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k;
      let ofCore := fun (k : ℕ) (a : Core k) => ASDDomains.ofCore S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 k a;
      let Phys := fun (k : ℕ) (a : Sob k) (T : Tensor) =>
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas
          g μ S.reference.val.val S.nativeAdjoint 0 k S.weight a T;
      let normalize := fun (T : Tensor) (p : P) => (S.weight p)⁻¹ • T p;
      let delta := OriginalASDDataToCoulombQuotient.scalarNativeDeltaCore S.bundle S.adjoint
        g S.reference.val.val S.nativeAdjoint;
      let phiDelta := fun (T : Tensor) (p : P) =>
        (S.weight p)⁻¹ • delta (fun q => S.weight q • T q) p;
       let Adj := ASDAdjoint.Fiber S.bundle;
       let ad := ASDAdjoint.AdjointModel;
       (∀ a : P, @Measurable P (ad →L[ℝ] ad) (borel P) (borel _)
         (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
           ((trivializationAt ad Adj a).symmL ℝ q))) →
       let NSet := fun k => ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas
         g μ S.reference.val.val S.nativeAdjoint 0 k;
       let Jt := fun k => ASDDomains.JetSpace μ 0 k;
       let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
       let H0 := Lp Z 2 μ;
       let EndColor := fun e : Bool => Lp Color 2 (physVol e);
       ∀ (X : Submodule ℝ (Jt 2)) (Y : Submodule ℝ (Jt 0)),
         (X : Set (Jt 2)) = NSet 2 → (Y : Set (Jt 0)) = NSet 0 →
       ∀ (encX : X ≃ₜ Sob 2) (encY : Y ≃ₜ Sob 0),
         (∀ x : X, (encX x).val = x.val) →
         (∀ y : Y, (encY y).val = y.val) →
      let represents := fun (N0 : X →L[ℝ] Y) (a : Core 2) (b : Core 0) =>
        b.val.val = phiDelta a.val.val ∧
        N0 (encX.symm (ofCore 2 a)) = encY.symm (ofCore 0 b);
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      ∀ (readScalar : ∀ e : Bool, V ≃ₗᵢ[ℝ] WithLp 2 (EndR e × EndR e)),
        (∀ e u, let xy := WithLp.ofLp (readScalar e u);
          readScalar e ((Complex.I : ℂ) • u) = WithLp.toLp 2 (-xy.2,xy.1)) →
      ∀ (eb : HilbertBasis ℕ ℂ V) (freq : Bool → ℕ → ℝ),
      ∃ N0 : X →L[ℝ] Y,
        (∀ a : Core 2, ∃ b : Core 0, represents N0 a b) ∧
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        ∃ (U : ∀ e, Input e ≃ₗᵢ[ℝ] Lp V 2 dtTail)
          (zeroExtend : Lp V 2 dtTail →ₗᵢ[ℂ] Lp V 2 dt),
          (∀ e (a : Input e),
            U e (WithLp.toLp 2 (-a.snd,a.fst)) = (Complex.I : ℂ) • U e a) ∧
          (∀ e (a : Input e), ∀ᵐ (t : Time) ∂timeVol, ∀ᵐ (y : E e) ∂baseVol e,
             let xy := WithLp.ofLp (readScalar e ((U e a) t.val));
             xy.1 y = a.fst (cyl e (y,t)) ∧ xy.2 y = a.snd (cyl e (y,t))) ∧
          (∀ (g : Lp V 2 dtTail), (fun t => zeroExtend g t) =ᵐ[dt]
            timeSet.indicator (fun t => g t)) ∧
           (∀ N : X →L[ℝ] Y, (∀ a : Core 2, ∃ b : Core 0, represents N a b) → N = N0) ∧
           let idColor := AdjointModelIdentification.modelIdentification.val;
           let read0 := fun (q : P) (a : Tensor) =>
             CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q
               ASDDomains.coefficientBasis (a q);
           ∃ Frame : ∀ (e : Bool) (q : region e), Z ≃ₗᵢ[ℝ] Color,
             (∀ e (q : region e) (a : Tensor),
               Frame e q (read0 q.val a) =
                 idColor (originalActualAdjointEndCoefficient S.bundle e q.val (a q.val 0))) ∧
             ∃ ReadColor : ∀ e, H0 →L[ℝ] EndColor e,
               (∀ e, ‖ReadColor e‖ ≤ 1) ∧
               (∀ e (h : H0), (fun q : region e => ReadColor e h q) =ᵐ[physVol e]
                 fun q => Frame e q (h q.val)) ∧
               letI : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V;
               let Tail := Lp V 2 dtTail;
               ∀ e : Bool,
               let κ : ℝ := normalShift (S.delta false) e;
               let Test := fun ψ : ℝ → ℝ =>
                 ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ timeSet;
               let rhs := fun (j : ℕ) (ψ : ℝ → ℝ) (t : ℝ) =>
                 ((freq e j : ℂ)^2 - (κ : ℂ)^2) * (ψ t : ℂ) -
                   ((deriv (deriv ψ) t : ℝ) : ℂ) + (2 * (κ : ℂ)) * ((deriv ψ t : ℝ) : ℂ);
                ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (fallback : Completion.PositiveTime), 1 < fallback.val →
                  let Kb := ASDGeometry.endKnot (K := K) e;
                  let A := (S.boundary e).val;
                  let hA := (S.boundary e).property.1;
                  let hreg := (S.boundary e).property.2;
                  let EndH := FixedCone.H Kb (ν : ℝ);
                  let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
                  H.adjoint = H →
                  ∀ (ι : EndR e →ₗᵢ[ℝ] EndH),
                    (∀ (f : EndR e), (fun p => ι f p) =ᵐ[baseVol e]
                      fun p => FixedCone.zeroFormInclusion (f p)) →
                    let squared := fun (x y : EndR e) =>
                      ∃ h : EndH, (ι x,h) ∈ H.graph ∧ (h,ι y) ∈ H.graph;
                    ∀ (TB : V →ₗ.[ℂ] V),
                      (∀ x y : V, (x,y) ∈ TB.graph ↔
                        squared (WithLp.ofLp (readScalar e x)).1 (WithLp.ofLp (readScalar e y)).1 ∧
                        squared (WithLp.ofLp (readScalar e x)).2 (WithLp.ofLp (readScalar e y)).2) →
                      (∀ j, (eb j, ((freq e j : ℂ)^2) • eb j) ∈ TB.graph) →
                     ∃ (Read ReadTime Load : X →L[ℝ] Tail),
                       (∀ x : X, Read x = U e (WithLp.toLp 2 (ReadColor e (x.val.ofLp 0),0))) ∧
                       (∀ x : X, Load x = U e (WithLp.toLp 2 (ReadColor e ((N0 x).val.ofLp 0),0))) ∧
                       (∀ x : X, ‖ReadTime x‖ ≤ ‖(encX x).val (1 : Fin 3)‖) ∧
                       (∀ (x : X) (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                         (∫ t : ℝ, eb.repr (ReadTime x t) j * (ψ t : ℂ) ∂dtTail) =
                           -(∫ t : ℝ, eb.repr (Read x t) j * ((deriv ψ t : ℝ) : ℂ) ∂dtTail)) ∧
                       ∀ (x : X) (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
                         (∫ t : ℝ, eb.repr (Load x t) j * (ψ t : ℂ) ∂dtTail) =
                           ∫ t : ℝ, eb.repr (Read x t) j * rhs j ψ t ∂dtTail := by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap Color EndR dt dtTail
    hGeom hFlat hWeight hTan hLift region readTime hOpen hRegion hTime hTimeMeas
    physVol Input g μ Tensor Sob Core ofCore Phys normalize delta phiDelta Adj ad hAdj
    NSet Jt Z H0 EndColor X Y hX hY encX encY hEncX hEncY represents V _ _ _ readScalar hI eb freq
  let : IsClosed (Y : Set (Jt 0)) := by
    rw [hY]
    exact isClosed_closure
  let : CompleteSpace Y := inferInstance
  obtain ⟨Rep, Φ, hRep, hΦLinear, hΦValue, hΦPhys⟩ :=
    OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph.the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice S
  let zX (x : X) : H0 := x.val.ofLp 0
  let zY (y : Y) : H0 := y.val.ofLp 0
  let readX (x : X) : Tensor := Φ (zX x)
  let readY (y : Y) : Tensor := Φ (zY y)
  have hPhysX (x : X) : Phys 2 (encX x) (readX x) := by
    have hZero : ASDDomains.zeroJet S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 2 (encX x) = zX x := by
      change (encX x).val.ofLp 0 = x.val.ofLp 0
      rw [hEncX]
    have hP := hΦPhys 2 (encX x)
    change Phys 2 (encX x) (Φ (ASDDomains.zeroJet S.bundle S.adjoint S.atlas
      g μ S.reference.val.val S.nativeAdjoint 0 2 (encX x))) at hP
    rw [hZero] at hP
    exact hP
  have hPhysY (y : Y) : Phys 0 (encY y) (readY y) := by
    have hZero : ASDDomains.zeroJet S.bundle S.adjoint S.atlas
        g μ S.reference.val.val S.nativeAdjoint 0 0 (encY y) = zY y := by
      change (encY y).val.ofLp 0 = y.val.ofLp 0
      rw [hEncY]
    have hP := hΦPhys 0 (encY y)
    change Phys 0 (encY y) (Φ (ASDDomains.zeroJet S.bundle S.adjoint S.atlas
      g μ S.reference.val.val S.nativeAdjoint 0 0 (encY y))) at hP
    rw [hZero] at hP
    exact hP
  have hLinearX (x y : X) (r : ℝ) : readX (x + r • y) = readX x + r • readX y :=
    hΦLinear (zX x) (zX y) r
  have hLinearY (x y : Y) (r : ℝ) : readY (x + r • y) = readY x + r • readY y :=
    hΦLinear (zY x) (zY y) r
  obtain ⟨N0, hCore, cyl, hCyl, hReadTime, hMeasure, U, zeroExtend,
      hComplex, hSlice, hZero, pair, hPair, hGraph⟩ :=
    OriginalASDCompletedReferenceEndHasTheSamePhysicalFourierCutoffGraph.the_same_original_completed_reference_graph_has_the_exact_cutoff_fourier_graph
      S hGeom hFlat hWeight hTan hLift region readTime hOpen hRegion hTime hTimeMeas
      X Y encX encY readX readY hPhysX hPhysY hLinearX hLinearY V readScalar hI eb freq
  refine ⟨N0, hCore, cyl, hCyl, hReadTime, hMeasure, U, zeroExtend, hComplex, hSlice, hZero, ?_, ?_⟩
  · have hDenseCore : DenseRange (ofCore 2) := by
      intro x
      rw [closure_subtype]
      let j := ASDDomains.jetMap S.bundle S.adjoint S.atlas g μ S.reference.val.val S.nativeAdjoint 0 2
      have hImage : Subtype.val '' range (ofCore 2) = range j := by
        ext p
        constructor
        · rintro ⟨y, ⟨a, rfl⟩, hp⟩
          exact ⟨a, hp⟩
        · rintro ⟨a, rfl⟩
          exact ⟨ofCore 2 a, ⟨a, rfl⟩, rfl⟩
      rw [hImage]
      exact x.property
    have hDense : DenseRange (fun a => encX.symm (ofCore 2 a)) :=
      encX.symm.surjective.denseRange.comp hDenseCore encX.symm.continuous
    intro N hN
    apply ContinuousLinearMap.ext
    apply congrFun (hDense.equalizer N.continuous N0.continuous ?_)
    funext a
    obtain ⟨b, hb⟩ := hN a
    obtain ⟨b₀, hb₀⟩ := hCore a
    have hEq : b = b₀ := Subtype.ext (Subtype.ext (hb.1.trans hb₀.1.symm))
    change N (encX.symm (ofCore 2 a)) = N0 (encX.symm (ofCore 2 a))
    rw [hb.2, hEq, ← hb₀.2]
  intro idColor read0
  obtain ⟨Frame, hFrameRead, ReadColor, _, hReadNorm, hReadAe, _⟩ :=
    OriginalASDNativeScalarTargetReadsAndExtendsItsActualEndColors.the_same_original_order_zero_target_has_exact_physical_end_color_restriction_and_return
      S hGeom hAdj hTan region hOpen hRegion
  refine ⟨Frame, hFrameRead, ReadColor, hReadNorm, hReadAe, ?_⟩
  have hWeightedRead (T : Tensor) (p : P) :
      CovariantWeakSobolev.weightedTensor (V := Adj) ad g
        ASDDomains.coefficientBasis (fun _ => 1) T p = read0 p T := by
    apply PiLp.ext
    intro i
    change 1 * CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p
      (T p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2 =
        CovariantSobolev.metricFiberCoefficient ad ASDDomains.coefficientBasis p
          (T p (fun j => CovariantSobolev.metricFrame g p (i.1 j))) i.2
    exact one_mul _
  have hNormalized (f : H0) (p : P) : read0 p (normalize (Φ f)) = Rep f p := by
    change CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p
      ASDDomains.coefficientBasis ((S.weight p)⁻¹ • Φ f p) = _
    rw [map_smul]
    have hExact : (read0 p (Φ f) : Z) = S.weight p • Rep f p :=
      (hWeightedRead (Φ f) p).symm.trans (hΦValue f p)
    change (S.weight p)⁻¹ • (read0 p (Φ f) : Z) = _
    rw [hExact, smul_smul, inv_mul_cancel₀ (hWeight.1.2.1 p).1.ne', one_smul]
  have hColor (e : Bool) (f : H0) :
      ∀ᵐ p : region e ∂physVol e, ReadColor e f p =
        idColor (originalActualAdjointEndCoefficient S.bundle e p.val (normalize (Φ f) p.val 0)) := by
    have hLocal := (ae_restrict_iff_subtype (hOpen e).measurableSet).mp
      (ae_mono Measure.restrict_le_self (hRep f).2)
    filter_upwards [hReadAe e f, hLocal] with p hp he
    rw [hp, ← he, ← hNormalized, hFrameRead]
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_CORE_UNIQUENESS_AND_EXACT_COLOR_READ")
  let := NormedSpace.restrictScalars ℝ ℂ V
  intro Tail e κ Test rhs
  intro hν z₀ fallback hFallback Kb A hA hreg EndH H hSelf ι hι squared TB hReduction hBasis
  let P0 : EndColor e →L[ℝ] Input e :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EndColor e) (EndColor e)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (EndColor e)).prod (0 : EndColor e →L[ℝ] EndColor e))
  let U0 : Input e →L[ℝ] Tail := (U e).toLinearIsometry.toContinuousLinearMap
  let zXL : X →L[ℝ] H0 := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 3)).comp X.subtypeL
  let zYL : Y →L[ℝ] H0 := (PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 1)).comp Y.subtypeL
  let R : X →L[ℝ] Tail := U0.comp (P0.comp ((ReadColor e).comp zXL))
  let L : X →L[ℝ] Tail := U0.comp (P0.comp ((ReadColor e).comp (zYL.comp N0)))
  have hR (x : X) : R x = U e (WithLp.toLp 2 (ReadColor e (zX x), 0)) := rfl
  have hL (x : X) : L x = U e (WithLp.toLp 2 (ReadColor e (zY (N0 x)), 0)) := rfl
  obtain ⟨W, hW, _, _, _, _, hGraphRead⟩ := hGraph e
  let JetBound (x : X) : ℝ := ‖(encX x).val (1 : Fin 3)‖
  have hn (x : X) : JetBound x ≤ ‖x‖ := by
    change ‖(encX x).val (1 : Fin 3)‖ ≤ ‖x.val‖
    rw [hEncX]
    exact PiLp.norm_apply_le _ _
  have hActual (x : X) :
      ∃ d : Tail, ‖d‖ ≤ JetBound x ∧
        (∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
          (∫ t : ℝ, eb.repr (d t) j * (ψ t : ℂ) ∂dtTail) =
            -(∫ t : ℝ, eb.repr (R x t) j * ((deriv ψ t : ℝ) : ℂ) ∂dtTail)) ∧
        ∀ (j : ℕ) (ψ : ℝ → ℝ), Test ψ →
          (∫ t : ℝ, eb.repr (L x t) j * (ψ t : ℂ) ∂dtTail) =
            ∫ t : ℝ, eb.repr (R x t) j * rhs j ψ t ∂dtTail := by
    obtain ⟨a, hPhysical, ha, D, hD₁, hD₂, hJet, _⟩ :=
      hGraphRead hν z₀ fallback hFallback hSelf ι hι TB hReduction hBasis x 0
    have hFirst : a.1.fst = ReadColor e (zX x) := by
      apply Lp.ext
      filter_upwards [hPhysical, hColor e (zX x)] with p hp hf
      exact hp.1.trans hf.symm
    have hSecond : a.1.snd = 0 := by
      have h : a.1.snd = ReadColor e (zX (0 : X)) := by
        apply Lp.ext
        filter_upwards [hPhysical, hColor e (zX (0 : X))] with p hp hf
        exact hp.2.1.trans hf.symm
      have hz : zX (0 : X) = 0 := rfl
      rw [h, hz, map_zero]
    have hThird : a.2.fst = ReadColor e (zY (N0 x)) := by
      apply Lp.ext
      filter_upwards [hPhysical, hColor e (zY (N0 x))] with p hp hf
      exact hp.2.2.1.trans hf.symm
    have hFourth : a.2.snd = 0 := by
      have h : a.2.snd = ReadColor e (zY (N0 (0 : X))) := by
        apply Lp.ext
        filter_upwards [hPhysical, hColor e (zY (N0 (0 : X)))] with p hp hf
        exact hp.2.2.2.trans hf.symm
      have hz : zY (0 : Y) = 0 := rfl
      rw [h, map_zero, hz, map_zero]
    have hIn : U e a.1 = R x := by
      rw [hR]
      apply congrArg (U e)
      exact WithLp.ofLp_injective 2 (Prod.ext hFirst hSecond)
    have hOut : U e a.2 = L x := by
      rw [hL]
      apply congrArg (U e)
      exact WithLp.ofLp_injective 2 (Prod.ext hThird hFourth)
    have hNormZero : ‖(encX (0 : X)).val (1 : Fin 3)‖ = 0 := by
      rw [hEncX]
      change ‖(0 : Jt 2) (1 : Fin 3)‖ = 0
      simp
    have hDZero : D.snd = 0 := by
      rw [hNormZero] at hD₂
      exact norm_eq_zero.mp (le_antisymm hD₂ (norm_nonneg _))
    have hDNorm : ‖U e D‖ = ‖D.fst‖ := by
      rw [LinearIsometryEquiv.norm_map]
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2, hDZero]
      norm_num
    refine ⟨U e D, hDNorm.trans_le hD₁, ?_, ?_⟩
    · intro j ψ hψ
      rw [← hIn]
      exact hJet j ψ hψ
    · intro j ψ hψ
      have hMember : a ∈ (W : Set (Input e × Input e)) := ha
      rw [hW] at hMember
      have hShift : (if !e then -S.delta false else 0) = κ := by cases e <;> rfl
      have hp := hMember j ψ hψ
      change (∫ t : ℝ, eb.repr (zeroExtend (U e a.2) t) j * (ψ t : ℂ) ∂dt) =
        ∫ t : ℝ, eb.repr (zeroExtend (U e a.1) t) j *
          (((freq e j : ℂ)^2 - ((if !e then -S.delta false else 0 : ℝ) : ℂ)^2) * (ψ t : ℂ) -
            ((deriv (deriv ψ) t : ℝ) : ℂ) +
            (2 * ((if !e then -S.delta false else 0 : ℝ) : ℂ)) * ((deriv ψ t : ℝ) : ℂ)) ∂dt at hp
      rw [hShift] at hp
      change (∫ t : ℝ, eb.repr (zeroExtend (U e a.2) t) j * (ψ t : ℂ) ∂dt) =
        ∫ t : ℝ, eb.repr (zeroExtend (U e a.1) t) j * rhs j ψ t ∂dt at hp
      rw [padded_modal_integral eb zeroExtend hZero (U e a.2) j (fun t => (ψ t : ℂ)),
        padded_modal_integral eb zeroExtend hZero (U e a.1) j (rhs j ψ), hOut, hIn] at hp
      exact hp
  run_tac liftM (recordBoundary "SAME_COLOR_PAIR_WEAK_TIME_BOUND_AND_PADDED_LOAD")
  obtain ⟨D, hDNorm, hD⟩ := bounded_weak_time_derivative eb R JetBound hn (fun x => by
    obtain ⟨d, hd, hWeak, _⟩ := hActual x
    exact ⟨d, hd, hWeak⟩)
  exact ⟨R, D, L, hR, hL, hDNorm, hD, fun x => (hActual x).choose_spec.2.2⟩
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeReadLoadAndTimeJetFeedTheSameEndEntrance
