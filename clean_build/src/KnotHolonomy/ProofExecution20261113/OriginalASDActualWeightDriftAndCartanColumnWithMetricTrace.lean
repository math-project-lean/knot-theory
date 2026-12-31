import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedReferenceCartanShellEntersEveryActualHighNativeDomain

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
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000



namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
universe u

private def actualWeightDriftContract : Prop :=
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
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val →
      readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    ∀ ζ : Tensor 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : Tan q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ (region false) then Real.smoothTransition (readTime false q-2) else 0;
      let cR : Tensor 0 := fun q => χ q • ζ q;
      let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
      let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
      let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
      let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
      ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
        (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
        let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
          ⟨x.val,by
            change x.val ∈ Native p k
            rw [← hX p k]
            exact x.property⟩;
        let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
        let drift := fun (q : P) (v : Tan q) =>
          (S.weight q)⁻¹ * mvfderiv (𝓡 4) S.weight q v;
        let Idx := fun p j : ℕ =>
          CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) p j;
        let rankTwo : ∀ j : ℕ, CovariantSobolev.tensorRank 2 j =
            CovariantSobolev.tensorRank 0 j+2 := (by
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            change CovariantSobolev.tensorRank 2 j+1 = (CovariantSobolev.tensorRank 0 j+1)+2
            rw [ih]);
        let traceIdx (j : ℕ) (a : Idx 0 j) (i : Fin 4) : Idx 2 j :=
          ((fun z => Fin.addCases (m := CovariantSobolev.tensorRank 0 j) (n := 2)
            a.1 (fun _ : Fin 2 => i) (Fin.cast (rankTwo j) z)), a.2);
        ∃ (hR : CovariantSobolev.SmoothTensor ad cR)
          (M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k)
          (cartanFirst : ∀ k : ℕ, X 1 k)
          (trc : ∀ k : ℕ, X 2 k →L[ℝ] X 0 k),
          (∀ (p k : ℕ) (a : Core p k) (x : X p k), x.val = coreJet p k a →
            ∃ v : Core (p+1) k, (M p k x).val = coreJet (p+1) k v ∧
              ∀ (q : P) (t : Tan q) (z : Fin p → Tan q),
                v.val.val q (Fin.cons t z) = drift q t • a.val.val q z) ∧
          (∀ (p k : ℕ) (x : X p k) (a : Tensor p), Phys p k x a →
            ∃ v : Tensor (p+1), Phys (p+1) k (M p k x) v ∧
              ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
                v q (Fin.cons t z) = drift q t • a q z) ∧
          (∀ k : ℕ, ∃ v : Core 1 k, (cartanFirst k).val = coreJet 1 k v ∧
            ∀ (q : P), v.val.val q = (S.weight q)⁻¹ •
              AdjointFirstCovariantTensor.firstTensor E J g Dref.val cR hR q) ∧
          (∀ k : ℕ, ‖trc k‖ ≤ 4) ∧
          (∀ (k : ℕ) (a : Core 2 k) (x : X 2 k), x.val = coreJet 2 k a →
            ∃ v : Core 0 k, (trc k x).val = coreJet 0 k v ∧
              v.val.val = originalScalarMetricTrace E g a.val.val) ∧
          ∀ (k : ℕ) (x : X 2 k) (j : Fin (k+1)), ∀ᵐ q ∂μ,
            ∀ a : Idx 0 j.val,
              (trc k x).val.ofLp j q a = -(∑ i : Fin 4, x.val.ofLp j q (traceIdx j.val a i))


open CovariantSobolev (tensorRank)

private abbrev CoeffIndex (r p j : ℕ) :=
  CovariantSobolev.JetIndex (n := 4) (r := r) p j

private abbrev Coeff (r p j : ℕ) :=
  CovariantSobolev.JetValue (n := 4) (r := r) p j

private theorem rawTraceRank (j : ℕ) :
    CovariantSobolev.tensorRank 2 j = CovariantSobolev.tensorRank 0 j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change CovariantSobolev.tensorRank 2 j + 1 = (CovariantSobolev.tensorRank 0 j + 1) + 2
    rw [ih]

private def traceIndex (r j : ℕ) (i : Fin 4) : CoeffIndex r 0 j ↪ CoeffIndex r 2 j where
  toFun a := ((fun z => Fin.addCases (m := CovariantSobolev.tensorRank 0 j) (n := 2)
    a.1 (fun _ : Fin 2 => i) (Fin.cast (rawTraceRank j) z)), a.2)
  inj' := by
    intro a b h
    refine Prod.ext ?_ (congrArg (fun c : CoeffIndex r 2 j => c.2) h)
    funext t
    have ht := congrArg (fun c : CoeffIndex r 2 j =>
      c.1 (Fin.cast (rawTraceRank j).symm (Fin.castAdd 2 t))) h
    simpa [Fin.addCases_left] using ht

open private slotsMap slotsMap_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots

private def traceRestriction (r j : ℕ) (i : Fin 4) : Coeff r 2 j →L[ℝ] Coeff r 0 j :=
  slotsMap (B := fun _ : CoeffIndex r 2 j => ℝ) (D := fun _ : CoeffIndex r 0 j => ℝ)
    (traceIndex r j i) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    1 zero_le_one (fun _ => ContinuousLinearMap.norm_id_le)

private theorem traceRestriction_norm (r j : ℕ) (i : Fin 4) : ‖traceRestriction r j i‖ ≤ 1 :=
  slotsMap_norm (B := fun _ : CoeffIndex r 2 j => ℝ) (D := fun _ : CoeffIndex r 0 j => ℝ)
    (traceIndex r j i) (fun _ => ContinuousLinearMap.id ℝ ℝ)
    1 zero_le_one (fun _ => ContinuousLinearMap.norm_id_le)

private def traceCoeff (r j : ℕ) : Coeff r 2 j →L[ℝ] Coeff r 0 j :=
  -(∑ i : Fin 4, traceRestriction r j i)

private theorem traceCoeff_apply (r j : ℕ) (x : Coeff r 2 j) (a : CoeffIndex r 0 j) :
    traceCoeff r j x a = -(∑ i : Fin 4, x (traceIndex r j i a)) := by
  let read : Coeff r 0 j →L[ℝ] ℝ := PiLp.proj _ _ a
  change read ((-(∑ i : Fin 4, traceRestriction r j i)) x) = _
  have hRead (i : Fin 4) : read (traceRestriction r j i x) = x (traceIndex r j i a) := rfl
  simp only [_root_.neg_apply, map_neg, _root_.sum_apply, map_sum, hRead]

private theorem traceCoeff_norm (r j : ℕ) : ‖traceCoeff r j‖ ≤ 4 := calc
  ‖traceCoeff r j‖ = ‖∑ i : Fin 4, traceRestriction r j i‖ := norm_neg _
  _ ≤ ∑ i : Fin 4, ‖traceRestriction r j i‖ := norm_sum_le _ _
  _ ≤ ∑ _ : Fin 4, (1 : ℝ) := Finset.sum_le_sum (fun i _ => traceRestriction_norm r j i)
  _ = 4 := by simp

private abbrev MeasuredJet {P : Type*} [MeasurableSpace P] (μ : Measure P) (r p k : ℕ) :=
  PiLp 2 (fun j : Fin (k+1) => Lp (Coeff r p j.val) 2 μ)

private def measuredTraceSlot {P : Type*} [MeasurableSpace P] (μ : Measure P) (r j : ℕ) :
    Lp (Coeff r 2 j) 2 μ →L[ℝ] Lp (Coeff r 0 j) 2 μ :=
  (traceCoeff r j).compLpL 2 μ

private theorem measuredTraceSlot_norm {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r j : ℕ) : ‖measuredTraceSlot μ r j‖ ≤ 4 :=
  ((traceCoeff r j).norm_compLpL_le (p := 2) (μ := μ)).trans (traceCoeff_norm r j)

private def measuredTrace {P : Type*} [MeasurableSpace P] (μ : Measure P) (r k : ℕ) :
    MeasuredJet μ r 2 k →L[ℝ] MeasuredJet μ r 0 k :=
  slotsMap (B := fun j : Fin (k+1) => Lp (Coeff r 2 j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (Coeff r 0 j.val) 2 μ)
    (Function.Embedding.refl _) (fun j => measuredTraceSlot μ r j.val)
    4 (by norm_num) (fun j => measuredTraceSlot_norm μ r j.val)

private theorem measuredTrace_norm {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r k : ℕ) : ‖measuredTrace μ r k‖ ≤ 4 :=
  slotsMap_norm (B := fun j : Fin (k+1) => Lp (Coeff r 2 j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (Coeff r 0 j.val) 2 μ)
    (Function.Embedding.refl _) (fun j => measuredTraceSlot μ r j.val)
    4 (by norm_num) (fun j => measuredTraceSlot_norm μ r j.val)

private theorem measuredTrace_read {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (r k : ℕ) (x : MeasuredJet μ r 2 k) (j : Fin (k+1)) :
    (fun q : P => (measuredTrace μ r k x).ofLp j q) =ᵐ[μ]
      fun q => traceCoeff r j.val (x.ofLp j q) :=
  (traceCoeff r j.val).coeFn_compLpL (x.ofLp j)

private theorem maps_core_closure {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {CA CB : Type*}
    {X : Submodule ℝ A} {Y : Submodule ℝ B} (T : A →L[ℝ] B) (a : CA → A) (b : CB → B)
    (hX : (X : Set A) = closure (range a)) (hY : (Y : Set B) = closure (range b))
    (hCore : ∀ c, ∃ d, T (a c) = b d) (x : X) : T x.val ∈ Y := by
  have hx : x.val ∈ closure (range a) := hX ▸ x.property
  change T x.val ∈ (Y : Set B)
  rw [hY]
  change x.val ∈ T ⁻¹' closure (range b)
  have h : range a ⊆ T ⁻¹' closure (range b) := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨d, hd⟩ := hCore c
    change T (a c) ∈ closure (range b)
    rw [hd]
    exact subset_closure (mem_range_self d)
  exact closure_minimal h (isClosed_closure.preimage T.continuous) hx

open private tail_append head_append update_append_left update_append_right evaluate_append
  lastSlots lastSlots_apply trace_frame_change skew_trace_slots negative_trace_balance from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
private theorem smooth_native_raw_trace :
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
  S.GeometryConditions →
    let ad := ASDAdjoint.AdjointModel;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Smooth := fun (p : ℕ) (a : Tensor p) => CovariantSobolev.SmoothTensor ad a;
    let Orb := fun (p : ℕ) (a : Tensor p) => ASDAdjoint.OrbifoldSmoothTensor E S.atlas p a;
    let value := fun (p : ℕ) (a : Tensor p) (j : ℕ) =>
      CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a j;
    let first := fun (p : ℕ) (a : Tensor p) (ha : Smooth p a) =>
      fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val a ha q;
    let trace := originalScalarMetricTrace E g;
    ∀ (t : Tensor 2) (ht : Smooth 2 t),
      Smooth 0 (trace t) ∧ (Orb 2 t → Orb 0 (trace t)) ∧
      ∀ (j : ℕ) (q : P) (a : CoeffIndex ASDDomains.coefficientDimension 0 j),
        value 0 (trace t) j q a = -(∑ i : Fin 4,
          value 2 t j q (traceIndex ASDDomains.coefficientDimension j i a)) := by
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
  intro E J g Aref Dref _μ hGeom ad Tensor Smooth Orb value first trace
  let castTensor {p q : ℕ} (h : p = q) (a : Tensor p) : Tensor q :=
    cast (congrArg Tensor h) a
  have cast_smooth {p q : ℕ} (h : p = q) (a : Tensor p) (ha : Smooth p a) :
      Smooth q (castTensor h a) := by
    subst q
    exact ha
  have cast_eval {p q : ℕ} (h : p = q) (a : Tensor p) (x : P)
      (v : Fin q → TangentSpace (𝓡 4) x) :
      castTensor h a x v = a x (fun j => v (Fin.cast h j)) := by
    subst q
    rfl
  have cast_first {p q : ℕ} (h : p = q) (a : Tensor p) (ha : Smooth p a)
      (hb : Smooth q (castTensor h a)) :
      castTensor (congrArg (fun n : ℕ => n+1) h) (first p a ha) =
        first q (castTensor h a) hb := by
    subst q
    rfl
  let tower {p : ℕ} (a : Tensor p) (ha : Smooth p a) (j : ℕ) : Tensor (tensorRank p j) :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref a ha j
  have tower_smooth {p : ℕ} (a : Tensor p) (ha : Smooth p a) (j : ℕ) :
      Smooth (tensorRank p j) (tower a ha j) :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref a ha j
  have tower_succ {p : ℕ} (a : Tensor p) (ha : Smooth p a) (j : ℕ) :
      tower a ha (j+1) = first (tensorRank p j) (tower a ha j) (tower_smooth a ha j) :=
    AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref a ha j
  have trace_smooth (t : Tensor 2) (ht : Smooth 2 t) : Smooth 0 (trace t) := by
    apply original_scalar_smooth_tensor_of_section E J (trace t)
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
      (fun p => (⟨p, trace t p 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E)))
    intro q
    let U := (extChartAt (𝓡 4) q).source
    have hU : IsOpen U := isOpen_extChartAt_source (I := 𝓡 4) q
    have hq : q ∈ U := mem_extChartAt_source (I := 𝓡 4) q
    let f (i : Fin 4) (p : P) : ASDAdjoint.Fiber E p :=
      t p (fun _ : Fin 2 => LocalMetricFrame.frameField g q i p)
    have hF (i : Fin 4) := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J t ht U hU
      (fun _ : Fin 2 => LocalMetricFrame.frameField g q i)
      (fun _ => LocalMetricFrame.frameField_contMDiffOn g q i)
    have hSum : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun p => (⟨p, ∑ i : Fin 4, f i p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U :=
      ContMDiffOn.sum_section (fun i _ => hF i)
    have hValue (p : P) (hp : p ∈ U) : trace t p 0 = -(∑ i : Fin 4, f i p) := by
      change -(∑ i : Fin 4, t p ![CovariantSobolev.metricFrame g p i,
        CovariantSobolev.metricFrame g p i]) = _
      have hPair (v : TangentSpace (𝓡 4) p) : ![v,v] = (fun _ : Fin 2 => v) := by
        funext i
        fin_cases i <;> rfl
      rw [original_metric_trace_equals_smooth_local_frame g q p hp (t p)]
      simp only [f, hPair]
    have hOut : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun p => (⟨p, trace t p 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U :=
      hSum.neg_section.congr (fun p hp => congrArg
        (fun y => (⟨p,y⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (hValue p hp))
    exact hOut.contMDiffAt (hU.mem_nhds hq)
  intro t ht
  let c := trace t
  have hc : Smooth 0 c := trace_smooth t ht
  refine ⟨hc, ?_, ?_⟩
  · intro ho
    exact same_original_raw_scalar_metric_trace_orbifold S hGeom t ho
  let rank := tensorRank 0
  let T (j : ℕ) : Tensor (rank (j+2)) :=
    castTensor (rawTraceRank j) (tower t ht j)
  let L (j : ℕ) : Tensor (rank j) := tower c hc j
  have hT (j : ℕ) : Smooth (rank (j+2)) (T j) :=
    cast_smooth (rawTraceRank j) (tower t ht j) (tower_smooth t ht j)
  have hL (j : ℕ) : Smooth (rank j) (L j) := tower_smooth c hc j
  have hTstep (j : ℕ) :
      T (j+1) = first (rank (j+2)) (T j) (hT j) := by
    change castTensor (rawTraceRank (j+1)) (tower t ht (j+1)) = _
    rw [tower_succ t ht j]
    exact cast_first (rawTraceRank j) (tower t ht j)
      (tower_smooth t ht j) (hT j)
  let field := CovariantSobolev.VectorField (n := 4) (M := P)
  have derivativeStep (j : ℕ) (q : P) (X : Fin (rank (j+2) + 1) → field)
      (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
      T (j+1) q (fun i => X i q) =
        CovariantSobolev.covariantStep ad g Dref.val (rank (j+2))
          (fun Z p => T j p (fun i => Z i p)) X q := by
    rw [hTstep j]
    exact (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
      g Dref.val (T j) (hT j) q X hX).symm
  have deltaStep (j : ℕ) (q : P) (X : Fin (rank j + 1) → field)
      (hX : ∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q) :
      L (j+1) q (fun i => X i q) =
        CovariantSobolev.covariantStep ad g Dref.val (rank j)
          (fun Z p => L j p (fun i => Z i p)) X q := by
    change tower c hc (j+1) q (fun i => X i q) = _
    rw [tower_succ c hc j]
    exact (AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J
      g Dref.val (L j) (hL j) q X hX).symm
  have htrace (j : ℕ) : ∀ (q : P) (v : Fin (rank j) → TangentSpace (𝓡 4) q),
      L j q v = -(∑ i : Fin 4, T j q
        (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) := by
    induction j with
    | zero =>
      intro q v
      change -(∑ i : Fin 4, t q ![CovariantSobolev.metricFrame g q i,
        CovariantSobolev.metricFrame g q i]) =
        -(∑ i : Fin 4, t q (Fin.append (m := 0) (n := 2) v
          (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg (t q)
      funext l
      fin_cases l <;> rfl
    | succ j ih =>
      intro q v
      let k := rank j
      let X : Fin (k+1) → field := fun i => FiberBundle.extend (Model 4) (v i)
      have hXs (i : Fin (k+1)) := FiberBundle.exists_contMDiffOn_extend
        (I := 𝓡 4) (k := ∞) (Model 4) (v i)
      choose s hs hXs using hXs
      let C := (extChartAt (𝓡 4) q).source
      have hCn : C ∈ 𝓝 q :=
        (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds (mem_extChartAt_source q)
      have hSn : (⋂ i, s i) ∈ 𝓝 q := Filter.iInter_mem.mpr hs
      obtain ⟨U,hUsub,hU,hqU⟩ := mem_nhds_iff.mp (inter_mem hCn hSn)
      have hUC : U ⊆ C := fun p hp => (hUsub hp).1
      have hX (i : Fin (k+1)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) U :=
        (hXs i).mono (fun p hp => Set.mem_iInter.mp (hUsub hp).2 i)
      have hXm (i : Fin (k+1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun p => (⟨p,X i p⟩ : TangentBundle (𝓡 4) P)) q :=
        ((hX i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
      have hXq : (fun i : Fin (k+1) => X i q) = v :=
        funext fun i => FiberBundle.extend_apply_self _ _
      let Y : Fin k → field := fun l => X l.succ
      let F : Fin 4 → field := LocalMetricFrame.frameField g q
      let pair : Fin 4 → Fin 2 → field := fun i _ => F i
      let full : Fin 4 → Fin (k+1+2) → field := fun i => Fin.append X (pair i)
      let vn := X 0 q
      have hY (l : Fin k) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,Y l p⟩ : TangentBundle (𝓡 4) P)) U := hX l.succ
      have hF (i : Fin 4) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,F i p⟩ : TangentBundle (𝓡 4) P)) U :=
        (LocalMetricFrame.frameField_contMDiffOn g q i).mono hUC
      have hFm (i : Fin 4) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun p => (⟨p,F i p⟩ : TangentBundle (𝓡 4) P)) q :=
        ((hF i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
      have hFullM (i : Fin 4) (l : Fin (k+1+2)) :
          MDifferentiableAt (𝓡 4) (𝓡 4).tangent
            (fun p => (⟨p,full i l p⟩ : TangentBundle (𝓡 4) P)) q := by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) l
        · simpa only [full, Fin.append_left] using hXm j
        · simpa only [full, Fin.append_right, pair] using hFm i
      have hTail (i : Fin 4) :
          (fun l : Fin (k+2) => full i l.succ) = Fin.append Y (pair i) :=
        tail_append X (pair i)
      have hHead (i : Fin 4) : full i 0 = X 0 := head_append X (pair i)
      let σ : Fin 4 → (p : P) → ASDAdjoint.Fiber E p :=
        fun i p => T j p (fun l => Fin.append Y (pair i) l p)
      let τ : (p : P) → ASDAdjoint.Fiber E p := fun p => L j p (fun l => Y l p)
      have hσ (i : Fin 4) : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞ (fun p => (⟨p,σ i p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
        have hsmooth (l : Fin (k+2)) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,Fin.append Y (pair i) l p⟩ : TangentBundle (𝓡 4) P)) U := by
          refine Fin.addCases (m := k) (n := 2) (fun m => ?_) (fun m => ?_) l
          · simpa only [Fin.append_left] using hY m
          · simpa only [Fin.append_right, pair] using hF i
        exact AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (T j) (hT j)
          U hU (Fin.append (m := k) (n := 2) Y (pair i)) hsmooth
      have hτ := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J (L j) (hL j) U hU Y hY
      have hsum (z : Finset (Fin 4)) : ContMDiffOn (𝓡 4)
          ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun p => (⟨p, (∑ i ∈ z, σ i) p⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) U := by
        simp only [Finset.sum_apply]
        exact ContMDiffOn.sum_section (fun i hi => hσ i)
      have hlin (z : Finset (Fin 4)) :
          Dref.val (∑ i ∈ z, σ i) q = ∑ i ∈ z, Dref.val (σ i) q := by
        induction z using Finset.induction_on with
        | empty =>
          simpa only [Finset.sum_empty] using Dref.val.isCovariantDerivativeOnUniv.zero (x := q)
        | insert i s hi ihs =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ihs]
          exact Dref.val.isCovariantDerivativeOnUniv.add
            (((hσ i q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
            (((hsum s q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
      have htr (p : P) (hp : p ∈ U) (Z : Fin k → field) :
          L j p (fun l => Z l p) = -(∑ i : Fin 4,
            T j p (fun l => Fin.append Z (pair i) l p)) := by
        exact (ih p (fun l => Z l p)).trans (congrArg Neg.neg (calc
          _ = ∑ i : Fin 4, T j p (Fin.append (m := k) (n := 2) (fun l => Z l p)
              (fun _ : Fin 2 => F i p)) :=
            trace_frame_change (k := k) g q p (hUC hp) (T j p) (fun l => Z l p)
          _ = _ := Finset.sum_congr rfl (fun i hi =>
            congrArg (T j p) (evaluate_append (fun X : field => X p) Z (pair i)).symm)))
      have hτEq : ∀ᶠ p in 𝓝 q, τ p = (-(∑ i : Fin 4, σ i)) p := by
        filter_upwards [hU.mem_nhds hqU] with p hp
        simpa only [Pi.neg_apply, Finset.sum_apply, τ, σ] using htr p hp Y
      have hτD : Dref.val τ q vn = -(∑ i : Fin 4, Dref.val (σ i) q vn) := by
        have hsmooth := hsum Finset.univ
        have hneg := hsmooth.neg_section
        have hnegMd := ((hneg q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        have hsMd := ((hsmooth q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
        rw [Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (((hτ q hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp))
          hnegMd Filter.univ_mem hτEq]
        have hNegLinear := Dref.val.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hsMd
        simp only [neg_smul, one_smul] at hNegLinear
        rw [hNegLinear, hlin]
        change (-1 : ℝ) • ((∑ i : Fin 4, Dref.val (σ i) q) vn) = _
        have hEval : (∑ i : Fin 4, Dref.val (σ i) q) vn =
            ∑ i : Fin 4, Dref.val (σ i) q vn := by
          apply _root_.sum_apply
        calc
          _ = (-1 : ℝ) • (∑ i : Fin 4, Dref.val (σ i) q vn) :=
            congrArg ((-1 : ℝ) • ·) hEval
          _ = _ := neg_one_smul ℝ _
      let DY : Fin k → field := fun l => CovariantSobolev.leviCivitaFormula g (Y l) (X 0)
      let DF : Fin 4 → field := fun i => CovariantSobolev.leviCivitaFormula g (F i) (X 0)
      let correction : Fin 4 → Fin k → ASDAdjoint.Fiber E q := fun i l =>
        T j q (fun m => Fin.append (Function.update Y l (DY l)) (pair i) m q)
      let endCorrection : Fin 4 → Fin 2 → ASDAdjoint.Fiber E q := fun i l =>
        T j q (fun m => Fin.append Y (Function.update (pair i) l (DF i)) m q)
      have hdelta :
          L (j+1) q v = -(∑ i : Fin 4, Dref.val (σ i) q vn) -
            ∑ l : Fin k, -(∑ i : Fin 4, correction i l) := by
        rw [← hXq]
        refine (deltaStep j q X hXm).trans ?_
        change Dref.val τ q vn -
          (∑ l : Fin k, L j q (fun m => Function.update Y l (DY l) m q)) = _
        rw [hτD]
        congr 1
        exact Finset.sum_congr rfl (fun l hl => htr q hqU (Function.update Y l (DY l)))
      have hlocal (i : Fin 4) :
          T (j+1) q (Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q)) =
            Dref.val (σ i) q vn -
              ((∑ l : Fin k, correction i l) + ∑ l : Fin 2, endCorrection i l) := by
        have hfullq : (fun l : Fin (k+1+2) => full i l q) =
            Fin.append (m := k+1) (n := 2) v (fun _ : Fin 2 => F i q) := by
          rw [← hXq]
          exact evaluate_append (fun X : field => X q) X (pair i)
        rw [← hfullq]
        change T (j+1) q (fun l : Fin (rank (j+2)+1) => full i l q) = _
        refine (derivativeStep j q (full i) (hFullM i)).trans ?_
        let tail : Fin (k+2) → field := fun l => full i l.succ
        change Dref.val (fun p => T j p (fun l => tail l p)) q (full i 0 q) -
          (∑ l : Fin (k+2), T j q (fun m =>
            Function.update tail l (CovariantSobolev.leviCivitaFormula g (tail l) (full i 0)) m q)) = _
        have ht : tail = Fin.append Y (pair i) := hTail i
        rw [ht, hHead i]
        change Dref.val (σ i) q vn - (∑ l : Fin (k+2), _) = _
        rw [Fin.sum_univ_add]
        congr 2
        · apply Finset.sum_congr rfl
          intro l hl
          simp only [Fin.append_left, update_append_left, correction, DY]
        · apply Finset.sum_congr rfl
          intro l hl
          simp only [Fin.append_right, update_append_right, endCorrection, pair, DF]
      let f := fun i : Fin 4 => F i q
      let df := fun i : Fin 4 => DF i q
      let c := fun i l : Fin 4 => g.tensor q (df i) (f l)
      have hdf (i : Fin 4) : df i = ∑ l, c i l • f l :=
        LocalMetricFrame.frameField_expansion g q q (hUC hqU) (df i)
      have hc (i l : Fin 4) : c i l + c l i = 0 := by
        have hpair : (fun p => g.tensor p (F i p) (F l p)) =ᶠ[𝓝 q]
            fun _ => if i = l then (1 : ℝ) else 0 := by
          filter_upwards [hU.mem_nhds hqU] with p hp
          exact LocalMetricFrame.frameField_pair g q p (hUC hp) i l
        have h0 : mvfderiv (𝓡 4) (fun p => g.tensor p (F i p) (F l p)) q vn = 0 := by
          unfold mvfderiv
          rw [hpair.mfderiv_eq]
          simp
        have h := LeviCivitaKoszul.metric_compatible g q (X 0) (F i) (F l)
          (hXm 0) (hFm i) (hFm l)
        change _ = c i l + g.tensor q (f i) (df l) at h
        rw [g.symmetric q (f i) (df l)] at h
        exact h.symm.trans h0
      have hCorr (i : Fin 4) (l : Fin 2) :
          endCorrection i l = lastSlots (T j q) (fun m => Y m q)
            (Function.update (fun _ => f i) l (df i)) := by
        refine Eq.trans ?_
          (lastSlots_apply (k := k) (T j q) (fun m => Y m q)
            (Function.update (fun _ => f i) l (df i))).symm
        have hup : (fun m : Fin 2 => Function.update (pair i) l (DF i) m q) =
            Function.update (fun _ => f i) l (df i) := by
          funext m
          by_cases hm : m = l
          · subst m
            simp [df]
          · simp [Function.update_of_ne hm, pair, f]
        exact congrArg (T j q) ((evaluate_append (fun Z : field => Z q)
          Y (Function.update (pair i) l (DF i))).trans
            (congrArg (Fin.append (fun m => Y m q)) hup))
      have hVan : (∑ i : Fin 4, ∑ l : Fin 2, endCorrection i l) = 0 := by
        simp_rw [hCorr, Fin.sum_univ_two]
        rw [Finset.sum_add_distrib]
        exact skew_trace_slots (lastSlots (T j q) (fun m => Y m q)).toMultilinearMap
          f df c hdf hc
      refine Eq.trans ?_ (congrArg Neg.neg
        (trace_frame_change (k := k+1) g q q (hUC hqU) (T (j+1) q) v)).symm
      exact hdelta.trans ((negative_trace_balance
        (fun i => Dref.val (σ i) q vn) correction endCorrection hVan).trans
          (congrArg Neg.neg (Finset.sum_congr rfl (fun i hi => (hlocal i).symm))))
  intro j q s
  let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
    ad q ASDDomains.coefficientBasis
  let v := fun i : Fin (rank j) => CovariantSobolev.metricFrame g q (s.1 i)
  let h := (rawTraceRank j)
  have hLo := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref c hc j q
  have hHi := AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref t ht j q
  have hInput (w : Fin (rank (j+2)) → TangentSpace (𝓡 4) q) :
      T j q w = CovariantSobolev.jetAt ad g Dref.val t j q (fun l => w (Fin.cast h l)) :=
    (cast_eval h (tower t ht j) q w).trans (congrFun hHi _)
  simp only [value, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
  change C (CovariantSobolev.jetAt ad g Dref.val c j q v) s.2 =
    -(∑ i : Fin 4, C (CovariantSobolev.jetAt ad g Dref.val t j q
      (fun l => CovariantSobolev.metricFrame g q ((traceIndex ASDDomains.coefficientDimension j i s).1 l))) s.2)
  rw [← congrFun hLo v]
  change C (L j q v) s.2 = _
  rw [htrace, map_neg, map_sum]
  change -((∑ i : Fin 4, C (T j q
    (Fin.append (m := rank j) (n := 2) v (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))) s.2) = _
  congr 1
  let z (i : Fin 4) := C (T j q (Fin.append (m := rank j) (n := 2) v
    (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i)))
  calc
    ((∑ i : Fin 4, z i) : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) s.2 =
        ∑ i : Fin 4, z i s.2 :=
      map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin ASDDomains.coefficientDimension => ℝ) s.2) z Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      change C (T j q (Fin.append (m := rank j) (n := 2) v
        (fun _ : Fin 2 => CovariantSobolev.metricFrame g q i))) s.2 = _
      rw [hInput]
      apply congrArg (fun w => C (CovariantSobolev.jetAt ad g Dref.val t j q w) s.2)
      funext l
      exact (congrFun (evaluate_append (CovariantSobolev.metricFrame g q) s.1
        (fun _ : Fin 2 => i)) (Fin.cast h l)).symm

open private zero_iterated_step from
  KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport

set_option linter.style.haveILetI false in
private theorem first_cartan_core :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := ad →L[ℝ] ad;
  let TanMap := Model 4 →L[ℝ] Model 4;
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad Adj q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad Adj a).symmL ℝ q))) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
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
      let J := S.adjoint;
      let μ := S.measure;
      let Aref := S.reference.val.val;
      let Core := fun k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 1 k;
      ∃ hR : CovariantSobolev.SmoothTensor ad cR, ∀ k : ℕ, ∃ v : Core k,
        ∀ q : P, v.val.val q = (S.weight q)⁻¹ •
          AdjointFirstCovariantTensor.firstTensor E J g Dref.val cR hR q := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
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
  intro E g Dref ad Adj Tan AdjMap TanMap hAdj hTan hGeom hRegular cyl em off
    region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar χ cR J μ Aref Core
  obtain ⟨hcSmooth, hcOrb, _, _, _, _, hcOutside, _⟩ :=
    OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport.the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support
      S hGeom hRegular region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar
  let first := AdjointFirstCovariantTensor.firstTensor E J g Dref.val cR hcSmooth
  have hFirst : CovariantSobolev.SmoothTensor ad first :=
    AdjointFirstTensorSmooth.firstTensor_smooth E J g Dref.val cR hcSmooth
      (AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J Aref Dref)
  have hFirstOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 first := by
    intro s
    obtain ⟨F, hF, hRead, _⟩ := hcOrb s
    obtain ⟨B, gc, _, _, hFamily⟩ :=
      same_original_raw_supplies_all_native_cover_tensor_jet_families S hGeom s
    obtain ⟨hSmooth, hPoint⟩ := hFamily 0 cR hcSmooth F hF hRead
    exact original_smooth_native_tensor_lift_is_orbifold E (S.atlas.charts s) 1
      first (originalCoverCovariantTensorJetFamily 0 F B (originalCoverChristoffelLinear gc) 1)
      (hSmooth 1) (hPoint 1)

  obtain ⟨_, hw, hwPos, hWeightCover⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  let invW : P → ℝ := fun q => (S.weight q)⁻¹
  have hInvW : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ invW := hw.inv₀ (fun q => (hwPos q).1.ne')
  let a := originalRealScalarTensor invW
  let column : ASDAdjoint.CovariantTensor E 1 := fun q => invW q • first q
  obtain ⟨c, hc, hOrb, hValue, _⟩ :=
    OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule.the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule
      S hGeom 0 1 a first (original_real_scalar_tensor_smooth invW hInvW) hFirst
  have hEq : c = column := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    let z : Fin 0 → Tan q := 0
    have hzv : (Fin.append z v : Fin (0 + 1) → Tan q) = v := by
      funext i
      have he : i = Fin.natAdd 0 i := Fin.ext (by simp)
      nth_rw 1 [he]
      exact Fin.append_right z v i
    have h := hValue q z v
    change c q (Fin.append z v) = invW q • first q v at h
    rw [hzv] at h
    exact h
  have hColumnSmooth : CovariantSobolev.SmoothTensor ad column := hEq ▸ hc
  have hColumnOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 1 column := by
    rw [← hEq]
    apply hOrb _ hFirstOrb
    intro s
    obtain ⟨w, hws, hwr, _, hwPos, _, _⟩ := hWeightCover s
    let pack := (continuousMultilinearCurryFin0 ℝ (Model 4) ℝ).symm
    refine ⟨fun x => pack ((w x)⁻¹), ?_, ?_⟩
    · exact pack.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hws.inv (fun x hx => (hwPos x hx).ne'))
    · intro z v
      exact congrArg Inv.inv (hwr z)

  let B : Set P := {q | q.val ∈ originalCompletionCompactBody disk 3}
  have hBClosed : IsClosed B :=
    (original_completion_compact_body_isCompact disk 3).isClosed.preimage
      (continuous_subtype_val : Continuous (Subtype.val : P → Completion.Ambient disk))
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hFinite : μ B < ⊤ :=
    OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume.the_actual_original_measure_is_finite_on_each_completed_compact_body
      S hGeom 3
  have hOutside (q : P) (hq : q ∉ B) : column q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hFirstZero : first q v = 0 :=
      (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val cR hcSmooth q) v).trans
        (hcOutside q hq 0 v)
    change invW q • first q v = 0
    rw [hFirstZero, smul_zero]
  have hAllOutside (j : ℕ) :
      ∀ (V : Fin (CovariantSobolev.tensorRank 1 j) → CovariantSobolev.VectorField (n := 4) (M := P))
        (q : P), q ∈ Bᶜ → CovariantSobolev.iteratedCovariantJet ad g Dref.val column j V q = 0 := by
    induction j with
    | zero =>
      intro V q hq
      simp [CovariantSobolev.iteratedCovariantJet, hOutside q hq]
    | succ j ih =>
      exact zero_iterated_step g Dref.val column hBClosed.isOpen_compl j ih
  let coeff (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val
    ASDDomains.coefficientBasis (fun _ => 1) column j
  have hMem (j : ℕ) : MemLp (coeff j) 2 μ := by
    let Value := Coeff ASDDomains.coefficientDimension 1 j
    letI : MeasurableSpace Value := borel Value
    letI : BorelSpace Value := ⟨rfl⟩
    have hMeas : AEStronglyMeasurable (coeff j) μ :=
      (OriginalASDNativeSmoothTensorAllPhysicalCFCJetsAreBorel.the_same_smooth_native_tensor_has_borel_original_weighted_CFC_jets
        S hAdj hTan 1 column hColumnSmooth (fun _ => 1) measurable_const j).aestronglyMeasurable
    obtain ⟨A, _, hBound⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hGeom 1 column hColumnSmooth hColumnOrb 3 j
    have hRestr : MemLp (coeff j) 2 (μ.restrict B) := by
      letI : IsFiniteMeasure (μ.restrict B) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
      exact MemLp.of_bound hMeas.restrict A ((ae_restrict_mem hB).mono (fun q hq => (hBound q hq).1))
    have hInd : B.indicator (coeff j) = coeff j := by
      funext q
      by_cases hq : q ∈ B
      · exact indicator_of_mem hq _
      · rw [indicator_of_notMem hq]
        symm
        apply PiLp.ext
        intro i
        have hz : CovariantSobolev.jetAt ad g Dref.val column j q
            (fun l => CovariantSobolev.metricFrame g q (i.1 l)) = 0 :=
          hAllOutside j _ q hq
        simp [coeff, CovariantSobolev.weightedJet, hz]
    exact hInd ▸ (memLp_indicator_iff_restrict hB).mpr hRestr
  exact ⟨hcSmooth, fun k => ⟨⟨⟨column, hColumnSmooth, fun j => hMem j.val⟩, hColumnOrb⟩, fun _ => rfl⟩⟩

section DriftMeasuredRows

variable {P : Type*} [MeasurableSpace P] {μ : Measure P}

private structure BoundedDriftCoefficient (P : Type*) [MeasurableSpace P] where
  fn : P → ℝ
  measurable : Measurable fn
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ q, ‖fn q‖ ≤ C

private def BoundedDriftCoefficient.mul (f g : BoundedDriftCoefficient P) :
    BoundedDriftCoefficient P where
  fn q := f.fn q * g.fn q
  measurable := f.measurable.mul g.measurable
  bounded := by
    obtain ⟨C, hC, hf⟩ := f.bounded
    obtain ⟨D, hD, hg⟩ := g.bounded
    exact ⟨C * D, mul_nonneg hC hD, fun q =>
      (norm_mul _ _).le.trans (mul_le_mul (hf q) (hg q) (norm_nonneg _) hC)⟩

private theorem BoundedDriftCoefficient.multiplier (c : BoundedDriftCoefficient P) :
    ∃ M : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ∀ x : Lp ℝ 2 μ,
      (fun q : P => M x q) =ᵐ[μ] (fun q => c.fn q * x q) := by
  obtain ⟨C, hC, hBound⟩ := c.bounded
  obtain ⟨M, _, hM⟩ := bounded_real_scalar_L2_multiplier μ (F := ℝ)
    c.fn c.measurable C hC hBound
  exact ⟨M, hM⟩

private def insertSlot {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (i : α) : F i →L[ℝ] PiLp 2 F :=
  (PiLp.continuousLinearEquiv 2 ℝ F).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ F i)

private theorem insertSlot_same {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (i : α) (x : F i) : (insertSlot i x).ofLp i = x := by
  simp [insertSlot]

private theorem insertSlot_other {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {i j : α} (h : i ≠ j) (x : F i) : (insertSlot i x).ofLp j = 0 := by
  simp [insertSlot, Ne.symm h]

private theorem insertSlot_sum {α : Type*} [Fintype α] [DecidableEq α]
    {F : α → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (x : ∀ i, F i) (j : α) :
    (∑ i, insertSlot i (x i) : PiLp 2 F).ofLp j = x j := by
  change (PiLp.proj (𝕜 := ℝ) 2 F j) (∑ i, insertSlot i (x i)) = x j
  rw [map_sum, Finset.sum_eq_single j]
  · exact insertSlot_same j (x j)
  · intro i _ h
    exact insertSlot_other h (x i)
  · simp

private theorem lp_read_list_sum {A F : Type*} [NormedAddCommGroup F]
    (xs : List A) (M : A → Lp F 2 μ) (f : A → P → F)
    (h : ∀ a ∈ xs, (fun q => M a q) =ᵐ[μ] f a) :
    (fun q => (xs.map M).sum q) =ᵐ[μ] (fun q => (xs.map fun a => f a q).sum) := by
  induction xs with
  | nil => exact Lp.coeFn_zero F 2 μ
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    filter_upwards [Lp.coeFn_add (M a) (xs.map M).sum,
      h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))] with q h₁ h₂ h₃
    exact h₁.trans (congrArg₂ (· + ·) h₂ h₃)

private structure MeasuredDriftTerm (P : Type*) [MeasurableSpace P] (r p k : ℕ) where
  order : Fin (k + 1)
  index : CoeffIndex r p order.val
  coefficient : BoundedDriftCoefficient P

private def MeasuredDriftTerm.eval {r p k : ℕ} (a : MeasuredDriftTerm P r p k)
    (x : MeasuredJet μ r p k) (q : P) : ℝ :=
  a.coefficient.fn q * x.ofLp a.order q a.index

private theorem measured_drift_rows (μ : Measure P) (r p k : ℕ)
    (rows : ∀ j : Fin (k+1), CoeffIndex r (p+1) j.val → List (MeasuredDriftTerm P r p k)) :
    ∃ M : MeasuredJet μ r p k →L[ℝ] MeasuredJet μ r (p+1) k,
      ∀ (x : MeasuredJet μ r p k) (j : Fin (k+1)), ∀ᵐ q ∂μ, ∀ a,
        (M x).ofLp j q a = ((rows j a).map (fun t => t.eval x q)).sum := by
  classical
  let J := MeasuredJet μ r p k
  let term := MeasuredDriftTerm P r p k
  have measured (t : term) := BoundedDriftCoefficient.multiplier (μ := μ) t.coefficient
  choose mulMap hmulMap using measured
  let coord (t : term) : Coeff r p t.order.val →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : CoeffIndex r p t.order.val => ℝ) t.index
  let slot (t : term) : J →L[ℝ] Lp (Coeff r p t.order.val) 2 μ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin (k+1) => Lp (Coeff r p j.val) 2 μ) t.order
  let atom (t : term) : J →L[ℝ] Lp ℝ 2 μ :=
    (mulMap t).comp (((coord t).compLpL 2 μ).comp (slot t))
  have hAtom (t : term) (x : J) : (fun q => atom t x q) =ᵐ[μ] fun q => t.eval x q := by
    filter_upwards [hmulMap t ((coord t).compLpL 2 μ (slot t x)),
      (coord t).coeFn_compLpL (slot t x)] with q hm hc
    change mulMap t ((coord t).compLpL 2 μ (slot t x)) q = _
    rw [hm, hc]
    rfl
  let scalar (xs : List term) : J →L[ℝ] Lp ℝ 2 μ := (xs.map atom).sum
  have hScalar (xs : List term) (x : J) :
      (fun q => scalar xs x q) =ᵐ[μ] fun q => (xs.map (fun t => t.eval x q)).sum := by
    have h : scalar xs x = (xs.map fun t => atom t x).sum := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        change (atom a + scalar xs) x = atom a x + (xs.map fun t => atom t x).sum
        rw [_root_.add_apply, ih]
    rw [h]
    exact lp_read_list_sum xs (fun t => atom t x) (fun t q => t.eval x q) (fun t _ => hAtom t x)
  let insert (j : Fin (k+1)) (i : CoeffIndex r (p+1) j.val) :
      ℝ →L[ℝ] Coeff r (p+1) j.val :=
    insertSlot (F := fun _ : CoeffIndex r (p+1) j.val => ℝ) i
  let block (j : Fin (k+1)) (a : CoeffIndex r (p+1) j.val) :
      J →L[ℝ] Lp (Coeff r (p+1) j.val) 2 μ :=
    ((insert j a).compLpL 2 μ).comp (scalar (rows j a))
  let vector (j : Fin (k+1)) : J →L[ℝ] Lp (Coeff r (p+1) j.val) 2 μ :=
    ∑ a, block j a
  let out (j : Fin (k+1)) :
      Lp (Coeff r (p+1) j.val) 2 μ →L[ℝ] MeasuredJet μ r (p+1) k :=
    insertSlot (F := fun l : Fin (k+1) => Lp (Coeff r (p+1) l.val) 2 μ) j
  let M : J →L[ℝ] MeasuredJet μ r (p+1) k := ∑ j, (out j).comp (vector j)
  refine ⟨M, ?_⟩
  intro x j
  have hSlot : (M x).ofLp j = vector j x := by
    change ((∑ l, (out l).comp (vector l)) x).ofLp j = _
    rw [_root_.sum_apply]
    exact insertSlot_sum (fun l => vector l x) j
  have hVector : vector j x = ∑ a, block j a x := by
    change (∑ a, block j a) x = _
    rw [_root_.sum_apply]
  have hLift (a : CoeffIndex r (p+1) j.val) :
      (fun q => block j a x q) =ᵐ[μ] fun q => insert j a (scalar (rows j a) x q) :=
    (insert j a).coeFn_compLpL (scalar (rows j a) x)
  have hAll (a : CoeffIndex r (p+1) j.val) := hScalar (rows j a) x
  rw [hSlot, hVector]
  filter_upwards [Lp.coeFn_finsetSum (s := Finset.univ) (fun a => block j a x),
    ae_all_iff.mpr hLift, ae_all_iff.mpr hAll] with q hsum hLiftq hScalarq a
  have hValues :
      (∑ b, block j b x) q = ∑ b, insert j b (scalar (rows j b) x q) := by
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun b _ => hLiftq b)
  rw [hValues]
  exact (insertSlot_sum (fun b => scalar (rows j b) x q) a).trans (hScalarq a)

end DriftMeasuredRows

open KnotHolonomy.Dots.Development.GaugeGeometry

open private OrderedSplit OrderedSplit.left OrderedSplit.right OrderedSplit.order
  pack pack_zero rank_normal splitNil splits leftDirections rightDirections parts list_splits list_get_eval
  from KnotHolonomy.ProofExecution20261113.OriginalASDNativeBracketHasExactAllOrderOrderedLeibniz

private theorem split_orders {j : ℕ} (s : OrderedSplit j) :
    (OrderedSplit.left s) + (OrderedSplit.right s) = j := by
  simpa using Fintype.card_congr (OrderedSplit.order s)

private def derivativeSlots {V : Type*} (p j : ℕ) (z : Fin (tensorRank p j) → V) :
    Fin j → V := fun i => z (Fin.cast (rank_normal p j).symm (Fin.castAdd p i))

private def tensorSlots {V : Type*} (p j : ℕ) (z : Fin (tensorRank p j) → V) :
    Fin p → V := fun i => z (Fin.cast (rank_normal p j).symm (Fin.natAdd j i))

private theorem pack_eta {V : Type*} (p j : ℕ) (z : Fin (tensorRank p j) → V) :
    pack p j (derivativeSlots p j z) (tensorSlots p j z) = z := by
  funext i
  let l := Fin.cast (rank_normal p j) i
  change Fin.append (derivativeSlots p j z) (tensorSlots p j z) l = z i
  have hi : Fin.cast (rank_normal p j).symm l = i := Fin.ext rfl
  rw [← hi]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) l
  · simp only [Fin.append_left, derivativeSlots]
  · simp only [Fin.append_right, tensorSlots]

private theorem pack_map {V W : Type*} (f : V → W) (p j : ℕ)
    (d : Fin j → V) (v : Fin p → V) :
    pack p j (f ∘ d) (f ∘ v) = f ∘ pack p j d v := by
  funext i
  change Fin.append (f ∘ d) (f ∘ v) (Fin.cast _ i) =
    f (Fin.append d v (Fin.cast _ i))
  generalize Fin.cast _ i = w
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) w <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply]

private theorem append_scalar {V : Type*} {p : ℕ} (v : Fin p → V) :
    Fin.append (Fin.elim0 : Fin 0 → V) v = fun i : Fin (0+p) => v (Fin.cast (Nat.zero_add p) i) := by
  funext i
  refine Fin.addCases (fun e => Fin.elim0 e) (fun e => ?_) i
  rw [Fin.append_right]
  apply congrArg v
  apply Fin.ext
  simp

private theorem prepend_actual {V : Type*} {p : ℕ} (t : V) (v : Fin p → V) :
    (fun i : Fin (p+1) => Fin.append (fun _ : Fin 1 => t) v (Fin.cast (Nat.add_comm p 1) i)) =
      Fin.cons t v := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · have h : Fin.cast (Nat.add_comm p 1) (0 : Fin (p+1)) = Fin.castAdd p (0 : Fin 1) :=
      Fin.ext rfl
    rw [h, Fin.append_left, Fin.cons_zero]
  · have h : Fin.cast (Nat.add_comm p 1) l.succ = Fin.natAdd 1 l := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_succ, Fin.val_natAdd]
      omega
    rw [h, Fin.append_right, Fin.cons_succ]

set_option linter.style.haveILetI false in
private theorem ordered_real_adjoint_product :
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
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Tan := TangentSpace (𝓡 4) (M := P);
  let Tensor := ASDAdjoint.CovariantTensor E;
  let RealTensor := CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ);
  let Dr := trivialNativeCovariantDerivative (𝓡 4) ℝ;
  let LiftReal := fun (p : ℕ) (a : RealTensor p) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ,
        ContDiffOn ℝ ∞ F U ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
          F z.val v = a (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i));
  ∀ (p r : ℕ) (a : RealTensor p) (b : Tensor r),
    CovariantSobolev.SmoothTensor ℝ a → CovariantSobolev.SmoothTensor ad b →
    ∃ c : Tensor (p+r),
      CovariantSobolev.SmoothTensor ad c ∧
      (LiftReal p a → ASDAdjoint.OrbifoldSmoothTensor E S.atlas r b →
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+r) c) ∧
      (∀ (q : P) (v : Fin p → Tan q) (w : Fin r → Tan q),
        c q (Fin.append v w) = a q v • b q w) ∧
      ∀ (q : P) (j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q) (w : Fin r → Tan q),
        CovariantSobolev.jetAt ad g Dref.val c j q (pack (p+r) j d (Fin.append v w)) =
          ((splits j).map (fun s =>
            (CovariantSobolev.jetAt ℝ g Dr a (OrderedSplit.left s) q
              (pack p (OrderedSplit.left s) (leftDirections s d) v)) •
            (CovariantSobolev.jetAt ad g Dref.val b (OrderedSplit.right s) q
              (pack r (OrderedSplit.right s) (rightDirections s d) w)))).sum := by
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
  intro E g Dref ad hGeom Tan Tensor RealTensor Dr LiftReal p r a b ha hb
  obtain ⟨c, hc, hOrb, hFormula⟩ :=
    OriginalASDRealAndAdjointTensorProductHasExactAllOrderOrderedLeibniz.the_same_original_real_adjoint_product_has_all_its_ordered_covariant_jets
      S hGeom p r a b ha hb
  let realJet (q : P) (j : ℕ) := CovariantSobolev.jetAt ℝ g Dr a j q
  let rhsJet (q : P) (j : ℕ) := CovariantSobolev.jetAt ad g Dref.val b j q
  have hOrdered (q : P) (j : ℕ) (d : Fin j → Tan q) (v : Fin p → Tan q)
      (w : Fin r → Tan q) :
      CovariantSobolev.jetAt ad g Dref.val c j q (pack (p+r) j d (Fin.append v w)) =
        ((splits j).map (fun s =>
          realJet q (OrderedSplit.left s) (pack p (OrderedSplit.left s) (leftDirections s d) v) •
          rhsJet q (OrderedSplit.right s) (pack r (OrderedSplit.right s) (rightDirections s d) w))).sum := by
    have h := hFormula q j d v w
    change CovariantSobolev.jetAt ad g Dref.val c j q (pack (p+r) j d (Fin.append v w)) =
      ((parts (List.ofFn d)).map fun ab =>
        realJet q ab.1.length (pack p ab.1.length ab.1.get v) •
          rhsJet q ab.2.length (pack r ab.2.length ab.2.get w)).sum at h
    rw [← list_splits j d, List.map_map] at h
    refine h.trans (congrArg List.sum ?_)
    apply List.map_congr_left
    intro s _
    exact congrArg₂ (· • ·)
      (list_get_eval (realJet q) (leftDirections s d) v)
      (list_get_eval (rhsJet q) (rightDirections s d) w)
  refine ⟨c, hc, hOrb, ?_, hOrdered⟩
  intro q v w
  let d : Fin 0 → Tan q := Fin.elim0
  have hv := hOrdered q 0 d v w
  change CovariantSobolev.jetAt ad g Dref.val c 0 q (pack (p+r) 0 d (Fin.append v w)) =
    realJet q 0 (pack p 0 d v) • rhsJet q 0 (pack r 0 d w) + 0 at hv
  simp only [pack_zero, add_zero] at hv
  change c q (fun i => FiberBundle.extend (Model 4) (Fin.append v w i) q) =
    a q (fun i => FiberBundle.extend (Model 4) (v i) q) •
      b q (fun i => FiberBundle.extend (Model 4) (w i) q) at hv
  simp only [FiberBundle.extend_apply_self] at hv
  exact hv

private theorem firstRealRank (j : ℕ) : tensorRank 0 (j+1) = tensorRank 1 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change tensorRank 0 (j+1)+1 = tensorRank 1 j+1
    rw [ih]

set_option maxHeartbeats 1800000 in
private theorem real_first_tower {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (g : SmoothMetric (n := 4) P)
    (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (j : ℕ) (q : P) (v : Fin (tensorRank 1 j) → TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt ℝ g (trivialNativeCovariantDerivative (𝓡 4) ℝ)
      (originalRealScalarJet g φ hφ 1) j q v =
      originalRealScalarJet g φ hφ (j+1) q (fun i => v (Fin.cast (firstRealRank j) i)) := by
  let T := CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ)
  let Smooth (p : ℕ) (a : T p) := CovariantSobolev.SmoothTensor ℝ a
  let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let first (p : ℕ) (a : T p) (ha : Smooth p a) : T (p+1) :=
    fun q => FirstCovariantTensor.firstTensor ℝ g D a ha q
  let castTensor {p r : ℕ} (h : p = r) (a : T p) : T r := cast (congrArg T h) a
  have castSmooth {p r} (h : p = r) (a : T p) (ha : Smooth p a) : Smooth r (castTensor h a) := by
    subst r
    exact ha
  have castEval {p r} (h : p = r) (a : T p) (q : P) (v : Fin r → TangentSpace (𝓡 4) q) :
      castTensor h a q v = a q (fun i => v (Fin.cast h i)) := by
    subst r
    rfl
  have castFirst {p r} (h : p = r) (a : T p) (ha : Smooth p a)
      (hb : Smooth r (castTensor h a)) :
      castTensor (congrArg (fun n : ℕ => n+1) h) (first p a ha) =
        first r (castTensor h a) hb := by
    subst r
    rfl
  let J := originalRealScalarJet g φ hφ
  let A (m : ℕ) := castTensor (firstRealRank m) (J (m+1))
  have hA (m : ℕ) : Smooth _ (A m) :=
    castSmooth (firstRealRank m) _ (original_real_scalar_jet_smooth g φ hφ (m+1))
  let hOne := original_real_scalar_jet_smooth g φ hφ 1
  let L := OriginalRealHigherJets.smoothJetTensor ℝ g D (J 1) hOne
    original_real_trivial_covariant_derivative_smooth_on
  have hL (m : ℕ) : Smooth _ (L m) :=
    OriginalRealHigherJets.smoothJetTensor_smooth ℝ g D (J 1) hOne
      original_real_trivial_covariant_derivative_smooth_on m
  have hJstep (m : ℕ) : J (m+1) = first _ (J m) (original_real_scalar_jet_smooth g φ hφ m) :=
    OriginalRealHigherJets.smoothJetTensor_succ ℝ g D (originalRealScalarTensor φ)
      (original_real_scalar_tensor_smooth φ hφ) original_real_trivial_covariant_derivative_smooth_on m
  have hAstep (m : ℕ) : A (m+1) = first _ (A m) (hA m) := by
    change castTensor (firstRealRank (m+1)) (J (m+1+1)) = _
    exact (congrArg (castTensor (firstRealRank (m+1))) (hJstep (m+1))).trans
      (castFirst (firstRealRank m) (J (m+1))
        (original_real_scalar_jet_smooth g φ hφ (m+1)) (hA m))
  have hLstep (m : ℕ) : L (m+1) = first _ (L m) (hL m) :=
    OriginalRealHigherJets.smoothJetTensor_succ ℝ g D (J 1) hOne
      original_real_trivial_covariant_derivative_smooth_on m
  have hEq (m : ℕ) : L m = A m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hFirst := congrArg (fun a : {a : T (tensorRank 1 m) // Smooth _ a} =>
        first _ a.val a.property) (Subtype.ext ih :
          (⟨L m,hL m⟩ : {a : T (tensorRank 1 m) // Smooth _ a}) = ⟨A m,hA m⟩)
      exact (hLstep m).trans (hFirst.trans (hAstep m).symm)
  calc
    _ = L j q v := (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g D
      (J 1) hOne original_real_trivial_covariant_derivative_smooth_on j q) v).symm
    _ = A j q v := congrArg (fun a : T (tensorRank 1 j) => a q v) (hEq j)
    _ = _ := castEval (firstRealRank j) (J (j+1)) q v

private theorem real_first_read {P : Type u} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P] (g : SmoothMetric (n := 4) P)
    (φ : P → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (q : P) (v : Fin 1 → TangentSpace (𝓡 4) q) :
    originalRealScalarJet g φ hφ 1 q v = mvfderiv (𝓡 4) φ q (v 0) := by
  have hv : v = ![v 0] := by
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    rfl
  exact (congrArg (fun z => originalRealScalarJet g φ hφ 1 q z) hv).trans
    (original_real_first_scalar_jet_eq_native_differential g φ hφ q (v 0))

set_option linter.style.haveILetI false in
private theorem real_first_cover {K : Representative} {disk : ImmersedDisk K}
    {ν : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    S.GeometryConditions →
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight) →
    ∀ (s : Completion.Surface disk) (w : Model 4 → ℝ),
      ContDiffOn ℝ ∞ w (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) →
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart,
        w z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) →
      ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ℝ,
        ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν (S.atlas.charts s).chart) ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν (S.atlas.charts s).chart)
          (v : Fin 1 → Model 4),
          F z.val v = originalRealScalarJet S.metricData.metric S.weight hφ 1
            (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)) := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hGeom hφ s w hws hwRead
  let C := (S.atlas.charts s).chart
  let pack1 := (continuousMultilinearCurryFin1 ℝ (Model 4) ℝ).symm
  refine ⟨fun x => pack1 (fderiv ℝ w x), ?_, ?_⟩
  · exact pack1.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hws.fderiv_of_isOpen (ASDGeometry.uniformizingSource_isOpen G ν C) (by simp))
  intro z v
  obtain ⟨e, U, hU, hz, hOff, _, hLocal⟩ :=
    original_complement_cover_local_differential_data G (Nat.ne_of_gt hGeom.metric.1) C z
  obtain ⟨he, hSmooth, hDeriv⟩ := hLocal z hz
  have germ : w =ᶠ[𝓝 z.val] S.weight ∘ (e : Model 4 → P) := by
    filter_upwards [hU.mem_nhds hz] with x hx
    let xOff : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨x,hOff hx⟩
    change w xOff.val = S.weight (e xOff.val)
    rw [(hLocal xOff hx).1]
    exact hwRead xOff
  rw [real_first_read]
  change fderiv ℝ w z.val (v 0) = _
  rw [germ.fderiv_eq]
  calc
    _ = mvfderiv 𝓘(ℝ,Model 4) (S.weight ∘ (e : Model 4 → P)) z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (v 0)) := by
      rw [mvfderiv_eq_fderiv]
      rfl
    _ = mvfderiv (𝓡 4) S.weight (ASDAdjoint.coverPoint ν C z)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (v 0))) :=
      mvfderiv_comp_apply_of_eq z.val (hφ.contMDiffAt.mdifferentiableAt (by simp))
        (hSmooth.mdifferentiableAt (by simp)) he _
    _ = _ := by rw [hDeriv (v 0)]

private theorem drift_cast_jet {p r : ℕ} (h : p = r) (j : ℕ)
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : P → Type*) [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 4)]
    (g : SmoothMetric (n := 4) P) (D : CovariantDerivative (𝓡 4) F V)
    (a : CovariantSobolev.Tensor (n := 4) (V := V) p) (q : P)
    (d : Fin j → TangentSpace (𝓡 4) q) (v : Fin r → TangentSpace (𝓡 4) q) :
    CovariantSobolev.jetAt F g D
      (cast (congrArg (CovariantSobolev.Tensor (n := 4) (V := V)) h) a) j q (pack r j d v) =
      CovariantSobolev.jetAt F g D a j q (pack p j d (fun i => v (Fin.cast h i))) := by
  subst r
  rfl

private theorem list_sum_flatmap {A B F : Type*} [AddMonoid F] (xs : List A)
    (l : A → List B) (f : B → F) :
    ((xs.flatMap l).map f).sum = (xs.map (fun a => ((l a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem linear_list_smul {A F : Type*} [AddCommMonoid F] [Module ℝ F]
    (a : ℝ) (l : List A) (f : A → F) :
    a • (l.map f).sum = (l.map fun x => a • f x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

open private tensorProduct tensorProduct_apply left_append right_append from
  KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule

set_option linter.style.haveILetI false in
private theorem native_drift_maps :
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
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  (∀ q : P, 0 < S.weight q ∧ S.weight q ≤ 1) →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →

  ∀ region : Bool → Set P,
    (∀ e, IsOpen (region e)) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
      (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
      let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
        ⟨x.val,by
          change x.val ∈ Native p k
          rw [← hX p k]
          exact x.property⟩;
      let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
        ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) a;
      let drift := fun (q : P) (v : Tan q) =>
        (S.weight q)⁻¹ * mvfderiv (𝓡 4) S.weight q v;
      ∃ M : ∀ p k : ℕ, X p k →L[ℝ] X (p+1) k,
        (∀ (p k : ℕ) (a : Core p k) (x : X p k), x.val = coreJet p k a →
          ∃ v : Core (p+1) k, (M p k x).val = coreJet (p+1) k v ∧
            ∀ (q : P) (t : Tan q) (z : Fin p → Tan q),
              v.val.val q (Fin.cons t z) = drift q t • a.val.val q z) ∧
        (∀ (p k : ℕ) (x : X p k) (a : Tensor p), Phys p k x a →
          ∃ v : Tensor (p+1), Phys (p+1) k (M p k x) v ∧
            ∀ᵐ q ∂μ, ∀ (t : Tan q) (z : Fin p → Tan q),
              v q (Fin.cons t z) = drift q t • a q z) := by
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

  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hRegular hPos hTan _hAdj
    region hOpen hRegion Tensor Jet Native Core coreJet X hX enc Phys drift
  let r := ASDDomains.coefficientDimension
  let φ := S.weight
  let φi : P → ℝ := fun q => (φ q)⁻¹
  let frame (q : P) := CovariantSobolev.metricFrame g q
  let V := ASDAdjoint.Fiber E
  let Dr := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let read {p : ℕ} (T : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) T j
  let coeff (q : P) (i : Fin r) : V q →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin r => ℝ) i).comp
      (CFCMetricReadout.originalFiberIsometry (V := V) ad q ASDDomains.coefficientBasis).toContinuousLinearMap
  have coeffRead {p : ℕ} (T : Tensor p) (j : ℕ) (q : P) (a : CoeffIndex r p j) :
      read T j q a = coeff q a.2
        (CovariantSobolev.jetAt ad g Dref.val T j q (fun i => frame q (a.1 i))) := by
    simp only [read, CovariantSobolev.weightedJet, PiLp.toLp_apply, one_mul]
    rfl
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q => (coreJet p k a).ofLp j q) =ᵐ[μ] read a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  obtain ⟨hw, hwi, hNormalized⟩ :=
    OriginalASDNormalizedWeightJetCoefficientsHaveActualMeasuredMultipliers.the_same_all_order_normalized_weight_coefficients_act_boundedly_on_the_actual_measured_slots
      S hGeom hTan (fun e : Bool => e = false) hRegular region hOpen hRegion
  let W := originalRealScalarJet g φ hw
  let Wi := originalRealScalarJet g φi hwi
  let weightOne := W 1
  let invScalar := originalRealScalarTensor φi
  let plus (n : ℕ) (w : Fin (tensorRank 0 n) → Fin 4) : BoundedDriftCoefficient P :=
    { fn := fun q => (φ q)⁻¹ * W n q (fun i => frame q (w i))
      measurable := by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact (h w).1
      bounded := by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact ⟨C,hC.le,fun q => ((h w).2.2.1 q).1⟩ }
  let minus (n : ℕ) (w : Fin (tensorRank 0 n) → Fin 4) : BoundedDriftCoefficient P :=
    { fn := fun q => φ q * Wi n q (fun i => frame q (w i))
      measurable := by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact (h w).2.1
      bounded := by
        obtain ⟨C, hC, h⟩ := hNormalized n
        exact ⟨C,hC.le,fun q => ((h w).2.2.1 q).2⟩ }
  let headWord {l : ℕ} (d : Fin l → Fin 4) (t : Fin 4) :
      Fin (tensorRank 0 (l+1)) → Fin 4 :=
    fun i => pack 1 l d (fun _ => t) (Fin.cast (firstRealRank l) i)
  let term (p k : ℕ) (j : Fin (k+1)) (a : CoeffIndex r (p+1) j.val)
      (s : OrderedSplit j.val) (o : OrderedSplit (OrderedSplit.right s)) :
      MeasuredDriftTerm P r p k :=
    let d := derivativeSlots (p+1) j.val a.1
    let v := tensorSlots (p+1) j.val a.1
    let dl := leftDirections s d
    let dr := rightDirections s d
    let n := OrderedSplit.right o
    { order := ⟨n, by
        have hs := split_orders s
        have ho := split_orders o
        have hj := j.isLt
        dsimp [n]
        omega⟩
      index := (pack p n (rightDirections o dr) (Fin.tail v), a.2)
      coefficient := (minus (OrderedSplit.left s) (pack 0 _ dl Fin.elim0)).mul
        (plus (OrderedSplit.left o+1) (headWord (leftDirections o dr) (v 0))) }
  let rows (p k : ℕ) (j : Fin (k+1)) (a : CoeffIndex r (p+1) j.val) :=
    (splits j.val).flatMap (fun s => (splits (OrderedSplit.right s)).map (term p k j a s))
  have measured (p k : ℕ) := measured_drift_rows μ r p k (rows p k)
  choose M0 hRows using measured
  obtain ⟨_, _, _, hCover⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hRegular
  let LiftReal := fun (p : ℕ)
      (a : CovariantSobolev.Tensor (n := 4) (V := Bundle.Trivial P ℝ) p) =>
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) ℝ,
        ContDiffOn ℝ ∞ F U ∧
        ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin p → Model 4),
          F z.val v = a (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))
  have hLiftOne : LiftReal 1 weightOne := by
    intro s
    obtain ⟨w, hws, hwRead, _⟩ := hCover s
    exact real_first_cover S hGeom hw s w hws hwRead
  have hLiftInv : LiftReal 0 invScalar := by
    intro s
    obtain ⟨w, hws, hwRead, _, hwPos, _, _⟩ := hCover s
    let pack0 := (continuousMultilinearCurryFin0 ℝ (Model 4) ℝ).symm
    refine ⟨fun x => pack0 ((w x)⁻¹), ?_, ?_⟩
    · exact pack0.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hws.inv (fun x hx => (hwPos x hx).ne'))
    · intro z v
      exact congrArg Inv.inv (hwRead z)
  have realZero (n : ℕ) (q : P) (v : Fin (tensorRank 0 n) → Tan q) :
      CovariantSobolev.jetAt ℝ g Dr invScalar n q v = Wi n q v :=
    (congrFun (OriginalRealHigherJets.smoothJetTensor_full_value ℝ g Dr invScalar
      (original_real_scalar_tensor_smooth φi hwi)
      original_real_trivial_covariant_derivative_smooth_on n q) v).symm
  have cancel (q : P) (b a : ℝ) :
      (φ q * b) * ((φ q)⁻¹ * a) = b * a := by
    calc
      _ = (φ q * (φ q)⁻¹) * (b * a) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hPos q).1.ne', one_mul]
  have hCastEval {m n : ℕ} (e : m = n) (A : Tensor m) (q : P) (v : Fin n → Tan q) :
      (cast (congrArg Tensor e) A) q v = A q (fun i => v (Fin.cast e i)) := by
    cases e
    rfl
  have coreBridge (p k : ℕ) (a : Core p k) : ∃ v : Core (p+1) k,
      M0 p k (coreJet p k a) = coreJet (p+1) k v ∧
      ∀ (q : P) (t : Tan q) (z : Fin p → Tan q),
        v.val.val q (Fin.cons t z) = drift q t • a.val.val q z := by
    let T := a.val.val
    obtain ⟨b, hb, hbOrb, hbZero, hbJet⟩ := ordered_real_adjoint_product S hGeom 1 p weightOne T
      (original_real_scalar_jet_smooth g φ hw 1) a.val.property.1
    obtain ⟨c, hc, hcOrb, hcZero, hcJet⟩ := ordered_real_adjoint_product S hGeom 0 (1+p)
      invScalar b (original_real_scalar_tensor_smooth φi hwi) hb
    let h : 0+(1+p) = p+1 := (Nat.zero_add _).trans (Nat.add_comm 1 p)
    let w : Tensor (p+1) := cast (congrArg Tensor h) c
    have castSmooth {m n : ℕ} (e : m = n) (A : Tensor m)
        (ha : CovariantSobolev.SmoothTensor ad A) :
        CovariantSobolev.SmoothTensor ad (cast (congrArg Tensor e) A) := by
      subst n
      exact ha
    have castOrb {m n : ℕ} (e : m = n) (A : Tensor m)
        (ha : ASDAdjoint.OrbifoldSmoothTensor E S.atlas m A) :
        ASDAdjoint.OrbifoldSmoothTensor E S.atlas n (cast (congrArg Tensor e) A) := by
      subst n
      exact ha
    have hSmooth : CovariantSobolev.SmoothTensor ad w := castSmooth h c hc
    have hOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas (p+1) w :=
      castOrb h c (hcOrb hLiftInv (hbOrb hLiftOne a.property))
    have hTail (q : P) (v : Fin (p+1) → Tan q) :
        (fun i => v (Fin.cast h i)) =
          Fin.append (Fin.elim0 : Fin 0 → Tan q)
            (Fin.append (fun _ : Fin 1 => v 0) (Fin.tail v)) := by
      have hv : (fun i => (Fin.append (fun _ : Fin 1 => v 0) (Fin.tail v))
          (Fin.cast (Nat.add_comm p 1) i)) = v :=
        (prepend_actual (v 0) (Fin.tail v)).trans (Fin.cons_self_tail v)
      rw [append_scalar]
      funext i
      have he := (congrFun hv (Fin.cast h i)).symm
      exact he.trans (congrArg _ (Fin.ext rfl))
    have point (q : P) (t : Tan q) (z : Fin p → Tan q) :
        w q (Fin.cons t z) = drift q t • T q z := by
      rw [hCastEval h c q, hTail, hcZero, hbZero]
      simp only [Fin.cons_zero, Fin.tail_cons, smul_smul]
      change ((φ q)⁻¹ * originalRealScalarJet g φ hw 1 q (fun _ => t)) • T q z = _
      rw [real_first_read]
    have pointJet (j : Fin (k+1)) (q : P) (i : CoeffIndex r (p+1) j.val) :
        read w j.val q i =
          ((rows p k j i).map fun t => t.coefficient.fn q *
            read T t.order.val q t.index).sum := by
      let d := derivativeSlots (p+1) j.val i.1
      let v := tensorSlots (p+1) j.val i.1
      let ds := fun l => frame q (d l)
      let vs := fun l => frame q (v l)
      rw [coeffRead]
      have hPack : (fun l => frame q (i.1 l)) = pack (p+1) j.val ds vs := by
        change frame q ∘ i.1 = pack (p+1) j.val (frame q ∘ d) (frame q ∘ v)
        rw [pack_map, pack_eta]
      rw [hPack, drift_cast_jet h, hTail, hcJet, map_list_sum, List.map_map]
      simp only [rows, list_sum_flatmap, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro s _
      simp only [Function.comp_apply]
      rw [hbJet, realZero, linear_list_smul, map_list_sum, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro o _
      simp only [Function.comp_apply]
      rw [smul_smul, map_smul, coeffRead, real_first_tower]
      have hEmpty : (Fin.elim0 : Fin 0 → Tan q) = frame q ∘ Fin.elim0 := by
        funext x
        exact Fin.elim0 x
      have hLeft : pack 0 (OrderedSplit.left s) (leftDirections s ds) Fin.elim0 =
          frame q ∘ pack 0 (OrderedSplit.left s) (leftDirections s d) Fin.elim0 := by
        refine (congrArg (pack 0 (OrderedSplit.left s) (leftDirections s ds)) hEmpty).trans ?_
        exact pack_map (frame q) 0 (OrderedSplit.left s) (leftDirections s d) Fin.elim0
      have hOne :
          (fun l => pack 1 (OrderedSplit.left o) (leftDirections o (rightDirections s ds))
            (fun _ => vs 0) (Fin.cast (firstRealRank (OrderedSplit.left o)) l)) =
          frame q ∘ headWord (leftDirections o (rightDirections s d)) (v 0) := by
        exact congrArg (fun f l => f (Fin.cast (firstRealRank (OrderedSplit.left o)) l))
          (pack_map (frame q) 1 (OrderedSplit.left o) (leftDirections o (rightDirections s d))
            (fun _ => v 0))
      have hInput : pack p (OrderedSplit.right o) (rightDirections o (rightDirections s ds))
          (Fin.tail vs) = frame q ∘ pack p (OrderedSplit.right o)
          (rightDirections o (rightDirections s d)) (Fin.tail v) :=
        pack_map (frame q) p (OrderedSplit.right o) (rightDirections o (rightDirections s d))
          (Fin.tail v)
      change _ = (minus _ _).fn q * (plus _ _).fn q * _
      simp only [minus, plus, BoundedDriftCoefficient.mul, term]
      change _ = ((φ q * _) * ((φ q)⁻¹ * _)) * _
      rw [cancel, hLeft, hOne, hInput] <;> rfl
    have hMeasured (j : Fin (k+1)) :
        (fun q => (M0 p k (coreJet p k a)).ofLp j q) =ᵐ[μ] read w j.val := by
      filter_upwards [hRows p k (coreJet p k a) j,
        ae_all_iff.mpr (fun l : Fin (k+1) => coreRead p k a l)] with q hAt hRead
      apply PiLp.ext
      intro i
      rw [hAt i, pointJet j q i]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      exact congrArg (fun x => t.coefficient.fn q * x t.index) (hRead t.order)
    let v : Core (p+1) k := ⟨⟨w,hSmooth,fun j =>
      (memLp_congr_ae (hMeasured j)).mp (Lp.memLp _)⟩, hOrb⟩
    refine ⟨v, ?_, point⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hMeasured j).trans (coreRead (p+1) k v j).symm)
  let restrict (p k : ℕ) : X p k →L[ℝ] X (p+1) k :=
    ((M0 p k).domRestrict (X p k)).codRestrict (X (p+1) k)
      (maps_core_closure (M0 p k) (coreJet p k) (coreJet (p+1) k)
        (hX p k) (hX (p+1) k)
        (fun a => ⟨(coreBridge p k a).choose, (coreBridge p k a).choose_spec.1⟩))
  refine ⟨restrict, ?_, ?_⟩
  · intro p k a x hx
    obtain ⟨v, hv, h⟩ := coreBridge p k a
    have he : (restrict p k x).val = M0 p k x.val := rfl
    exact ⟨v, (he.trans (congrArg (M0 p k) hx)).trans hv, h⟩
  intro p k x a ha
  let dform (q : P) : Tan q →L[ℝ] ℝ := (φ q)⁻¹ • mvfderiv (𝓡 4) φ q
  let one (q : P) := (continuousMultilinearCurryFin1 ℝ (Model 4) ℝ).symm (dform q)
  let prod : Tensor (1+p) := fun q =>
    tensorProduct (W := Model 4) (V := V q) (one q) (a q)
  let hRank := Nat.add_comm 1 p
  let v : Tensor (p+1) := cast (congrArg Tensor hRank) prod
  have hValue (q : P) (t : Tan q) (z : Fin p → Tan q) :
      v q (Fin.cons t z) = drift q t • a q z := by
    have hRead : (fun i : Fin (1+p) =>
        Fin.cons (α := fun _ : Fin (p+1) => Tan q) t z (Fin.cast hRank i)) =
        Fin.append (fun _ : Fin 1 => t) z := by
      funext i
      have he := (congrFun (prepend_actual t z) (Fin.cast hRank i)).symm
      exact he.trans (congrArg (Fin.append (fun _ : Fin 1 => t) z) (Fin.ext rfl))
    rw [hCastEval hRank prod q, hRead]
    change tensorProduct (one q) (a q) (Fin.append (fun _ : Fin 1 => t) z) = _
    rw [tensorProduct_apply, left_append, right_append] <;> rfl
  have hZero (u : Jet p k) : ∀ᵐ q ∂μ, ∀ i : CoeffIndex r (p+1) 0,
      (M0 p k u).ofLp 0 q i = drift q (frame q (i.1 (0 : Fin (p+1)))) *
        u.ofLp 0 q (Fin.tail i.1,i.2) := by
    filter_upwards [hRows p k u (0 : Fin (k+1))] with q hAt i
    rw [hAt i]
    have hTensor : tensorSlots (p+1) 0 i.1 = i.1 := by
      simpa only [pack_zero] using pack_eta (p+1) 0 i.1
    change (((minus 0 _).fn q * (plus 1 _).fn q) * u.ofLp 0 q
      (pack p 0 _ (Fin.tail (tensorSlots (p+1) 0 i.1)), i.2) + 0) = _
    simp only [pack_zero, add_zero, hTensor, minus, plus]
    change ((φ q * (φ q)⁻¹) * ((φ q)⁻¹ * W 1 q _)) * _ = _
    rw [mul_inv_cancel₀ (hPos q).1.ne', one_mul, real_first_read] <;> rfl
  refine ⟨v, ?_, Filter.Eventually.of_forall hValue⟩
  change (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) v q) =ᵐ[μ] (fun q => φ q • (M0 p k x.val).ofLp 0 q)
  change (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
      (fun _ => 1) a q) =ᵐ[μ] (fun q => φ q • x.val.ofLp 0 q) at ha
  filter_upwards [ha,hZero x.val] with q hA hZ
  apply PiLp.ext
  intro i
  have hin := congrArg (fun z : Coeff r p 0 => z (Fin.tail i.1,i.2)) hA
  change 1 * coeff q i.2 (v q (fun l => frame q (i.1 l))) =
      φ q * (M0 p k x.val).ofLp 0 q i
  change 1 * coeff q i.2 (a q (fun l => frame q ((Fin.tail i.1) l))) =
      φ q * x.val.ofLp 0 q (Fin.tail i.1,i.2) at hin
  have harg : (fun l : Fin (p+1) => frame q (i.1 l)) =
      Fin.cons (α := fun _ : Fin (p+1) => Tan q) (frame q (i.1 (0 : Fin (p+1)))) (fun l => frame q ((Fin.tail i.1) l)) :=
    (Fin.cons_self_tail (fun l => frame q (i.1 l))).symm
  rw [harg,hValue,hZ i,map_smul,one_mul]
  rw [one_mul] at hin
  rw [hin]
  exact mul_left_comm (drift q (frame q (i.1 (0 : Fin (p+1))))) (φ q)
    (x.val.ofLp 0 q (Fin.tail i.1,i.2))

set_option linter.style.haveILetI false in
theorem the_same_original_weight_drift_cartan_derivative_and_negative_metric_trace_extend_on_native_jets :
    actualWeightDriftContract := by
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
  intro E J g Aref Dref μ ad Tan TanMap AdjMap cyl em off hGeom hRegular hPos hTan hAdj
    region readTime hOpen hDis hRegion hTimeRead Tensor ζ hζ hζPar χ cR Jet Native Core
    coreJet X hX enc Phys drift Idx rankTwo traceIdx
  obtain ⟨M, hMCore, hMPhys⟩ :=
    native_drift_maps S hGeom hRegular hPos hTan hAdj region hOpen hRegion X hX
  obtain ⟨hR, hCartan⟩ :=
    first_cartan_core S hAdj hTan hGeom hRegular region readTime hOpen hDis hRegion hTimeRead
      ζ hζ hζPar
  let cartan (k : ℕ) : X 1 k := ⟨coreJet 1 k (hCartan k).choose, by
    change coreJet 1 k (hCartan k).choose ∈ (X 1 k : Set (Jet 1 k))
    rw [hX]
    exact subset_closure (mem_range_self _)⟩
  let r := ASDDomains.coefficientDimension
  let rawTrace (k : ℕ) : Jet 2 k →L[ℝ] Jet 0 k := measuredTrace μ r k
  let value (p : ℕ) (a : Tensor p) (j : ℕ) :=
    CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a j
  have coreRead (p k : ℕ) (a : Core p k) (j : Fin (k+1)) :
      (fun q : P => (coreJet p k a).ofLp j q) =ᵐ[μ] value p a.val.val j.val :=
    (a.val.property.2 j).coeFn_toLp
  have traceCore (k : ℕ) (a : Core 2 k) : ∃ v : Core 0 k,
      rawTrace k (coreJet 2 k a) = coreJet 0 k v ∧
      v.val.val = originalScalarMetricTrace E g a.val.val := by
    let t := originalScalarMetricTrace E g a.val.val
    obtain ⟨hs, ho, hp⟩ := smooth_native_raw_trace S hGeom a.val.val a.val.property.1
    have hRead (j : Fin (k+1)) :
        (fun q : P => (rawTrace k (coreJet 2 k a)).ofLp j q) =ᵐ[μ] value 0 t j.val := by
      filter_upwards [measuredTrace_read μ r k (coreJet 2 k a) j,
        coreRead 2 k a j] with q hOut hIn
      apply PiLp.ext
      intro i
      change (rawTrace k (coreJet 2 k a)).ofLp j q =
        traceCoeff r j.val ((coreJet 2 k a).ofLp j q) at hOut
      rw [hOut,hIn,traceCoeff_apply]
      exact (hp j.val q i).symm
    let v : Core 0 k := ⟨⟨t, hs, fun j => (memLp_congr_ae (hRead j)).mp (Lp.memLp _)⟩,
      ho a.property⟩
    refine ⟨v, ?_, rfl⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hRead j).trans (coreRead 0 k v j).symm)
  let trc (k : ℕ) : X 2 k →L[ℝ] X 0 k :=
    ((rawTrace k).domRestrict (X 2 k)).codRestrict (X 0 k)
      (maps_core_closure (rawTrace k) (coreJet 2 k) (coreJet 0 k)
        (hX 2 k) (hX 0 k) (fun a => ⟨(traceCore k a).choose,(traceCore k a).choose_spec.1⟩))
  refine ⟨hR, M, cartan, trc, hMCore, hMPhys, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨(hCartan k).choose,rfl,(hCartan k).choose_spec⟩
  · intro k
    apply (trc k).opNorm_le_bound (by norm_num)
    intro x
    change ‖rawTrace k x.val‖ ≤ 4 * ‖x.val‖
    exact ((rawTrace k).le_opNorm x.val).trans
      (mul_le_mul_of_nonneg_right (measuredTrace_norm μ r k) (norm_nonneg _))
  · intro k a x hx
    obtain ⟨v,hv,ht⟩ := traceCore k a
    have he : (trc k x).val = rawTrace k x.val := rfl
    exact ⟨v, (he.trans (congrArg (rawTrace k) hx)).trans hv, ht⟩
  · intro k x j
    filter_upwards [measuredTrace_read μ r k x.val j] with q hq a
    change (measuredTrace μ r k x.val).ofLp j q a = _
    rw [hq,traceCoeff_apply]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightDriftAndCartanColumnWithMetricTrace
