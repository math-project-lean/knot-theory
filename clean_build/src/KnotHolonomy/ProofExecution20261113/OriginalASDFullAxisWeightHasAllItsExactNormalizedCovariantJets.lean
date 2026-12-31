import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1483:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a5c7f5597f78_B1483_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def scalarJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : V → V → V → V) (f : V → ℝ) : (k : ℕ) → V → (Fin k → V) → ℝ :=
  Nat.rec (motive := fun k => V → (Fin k → V) → ℝ)
    (fun x _ => f x) (fun k Jprev x v =>
      let tail := fun i : Fin k => v i.succ
      fderiv ℝ (fun y : V => Jprev y tail) x (v 0) -
        ∑ i : Fin k, Jprev x (Function.update tail i (Γ x (v 0) (tail i))))

private theorem scalarJet_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : V → V → V → V) {f g : V → ℝ} {O : Set V} (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ (k : ℕ) (x : V), x ∈ O → ∀ v : Fin k → V, scalarJet Γ f k x v = scalarJet Γ g k x v := by
  intro k
  induction k with
  | zero => exact fun x hx _ => hfg hx
  | succ k ih =>
    intro x hx v
    let tail (i : Fin k) := v i.succ
    have hgerm : (fun y => scalarJet Γ f k y tail) =ᶠ[𝓝 x] (fun y => scalarJet Γ g k y tail) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact ih y hy tail
    change fderiv ℝ (fun y => scalarJet Γ f k y tail) x (v 0) -
        (∑ i : Fin k, scalarJet Γ f k x (Function.update tail i (Γ x (v 0) (tail i)))) =
      fderiv ℝ (fun y => scalarJet Γ g k y tail) x (v 0) -
        (∑ i : Fin k, scalarJet Γ g k x (Function.update tail i (Γ x (v 0) (tail i))))
    rw [hgerm.fderiv_eq]
    exact congrArg (fun s : ℝ => fderiv ℝ (fun y => scalarJet Γ g k y tail) x (v 0) - s)
      (Finset.sum_congr rfl (fun i _ => ih x hx (Function.update tail i (Γ x (v 0) (tail i)))))

run_cmd recordBoundary "EXACT_COVARIANT_RECURSION_AGREES_ON_OPEN_GERMS"

private theorem exponentialProfile_smooth (a : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (a*t)) := by
  fun_prop

private theorem expJet (a : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => Real.exp (a*s)) t = a^k * Real.exp (a*t) :=
  congrFun (_root_.iteratedDeriv_exp_const_mul k a) t

private theorem normalized_product_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) (m : V → V → ℝ) (hm : ∀ v : V, (L v)^2 ≤ m v v)
    (c : ℝ) (k : ℕ) (v : Fin k → V) :
    |c^k * ∏ i, L (v i)| ≤ |c|^k * ∏ i, Real.sqrt (m (v i) (v i)) := by
  rw [abs_mul, abs_pow, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (pow_nonneg (abs_nonneg c) _)
  intro i _
  exact Real.abs_le_sqrt (hm (v i))

run_cmd recordBoundary "EXPONENTIAL_ORDINARY_JETS_AND_THE_NORMALIZED_METRIC_PRODUCT"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_positive_full_axis_weight_and_reciprocal_have_exact_normalized_covariant_jets :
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
  S.GeometryConditions →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    S.EndWeightConditions reducible ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight ∧
    (∀ p : P, 0 < S.weight p ∧ S.weight p ≤ 1) ∧
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let V := Model 4;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let F := ASDGeometry.uniformizingMap G ν C.chart;
      let Reads := fun (w : V → ℝ) =>
        ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
          w z.val = S.weight (ASDAdjoint.coverPoint ν C.chart z);
      ∃ w : V → ℝ,
        ContDiffOn ℝ ∞ w U ∧ Reads w ∧
        (∀ (k : ℤ) (z : V), z ∈ U → w (ASDAdjoint.deckCoordinates ν k z) = w z) ∧
        (∀ x ∈ U, 0 < w x) ∧
        (∀ w' : V → ℝ, ContinuousOn w' U → Reads w' → Set.EqOn w' w U) ∧
        ∀ e : Bool,
          let em := ASDGeometry.openEndMap (d := disk) e;
          let O := U ∩ F ⁻¹' (em '' {p : UnitS3 × Completion.PositiveTime | 1 < p.2.val});
          let time := KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm.actualCompletedHeight disk ∘ F;
          let κ := @ite ℝ (reducible e) (Classical.propDecidable _) (-(S.delta e)) 0;
          IsOpen O ∧ ContDiffOn ℝ ∞ time O ∧
          Set.EqOn w (fun x => Real.exp (κ * time x)) O ∧
          Set.EqOn (fun x => (w x)⁻¹) (fun x => Real.exp (-κ * time x)) O ∧
          ∃ gc : SmoothMetric (n := 4) V,
            let g := S.metricData.metric;
            let m := fun (x v r : V) =>
              gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm r);
            (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v r : V,
              m z.val v r = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
                (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z r)) ∧
            let J := fun (a : V → ℝ) =>
              Nat.rec (motive := fun k => V → (Fin k → V) → ℝ)
                (fun x _ => a x) (fun k Jprev x v =>
                  let tail := fun i : Fin k => v i.succ;
                  fderiv ℝ (fun y : V => Jprev y tail) x (v 0) -
                    ∑ i : Fin k, Jprev x
                      (Function.update tail i (originalCoverChristoffelLinear gc x (v 0) (tail i))));
            ∀ (k : ℕ) (x : V), x ∈ O → ∀ v : Fin k → V,
              (w x)⁻¹ * J w k x v = κ^k * ∏ i, fderiv ℝ time x (v i) ∧
              w x * J (fun y => (w y)⁻¹) k x v = (-κ)^k * ∏ i, fderiv ℝ time x (v i) ∧
              |(w x)⁻¹ * J w k x v| ≤ |κ|^k * ∏ i, Real.sqrt (m x (v i) (v i)) ∧
              |w x * J (fun y => (w y)⁻¹) k x v| ≤ |κ|^k * ∏ i, Real.sqrt (m x (v i) (v i))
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
  intro hGeom reducible hRegular
  obtain ⟨hEnd,hWeightSmooth,hWeightRange,hCoverWeight⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom reducible hRegular
  refine ⟨hEnd,hWeightSmooth,hWeightRange,?_⟩
  intro s C V U F Reads
  obtain ⟨w,hwSmooth,hRead,hDeck,hPos,hUnique,hEndWeight⟩ := hCoverWeight s
  refine ⟨w,hwSmooth,hRead,hDeck,hPos,hUnique,?_⟩
  intro e em O time κ
  obtain ⟨hOpenO,hTimeSmooth,hOnWeight,hOnInverse,_⟩ := hEndWeight e
  obtain ⟨gc,hMetric,_,_,_,hParallel,hProfile⟩ :=
    OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives.the_same_original_parallel_time_has_its_literal_all_order_profile_jets_on_the_full_axis
      S hGeom s e
  run_tac liftM (recordBoundary "SAME_POSITIVE_WEIGHT_RECIPROCAL_AND_ACTUAL_FULL_AXIS_METRIC")
  refine ⟨hOpenO,hTimeSmooth,hOnWeight,hOnInverse,gc,?_⟩
  intro g m
  refine ⟨hMetric,?_⟩
  intro J k x hx v
  let Γ : V → V → V → V := fun y u r => originalCoverChristoffelLinear gc y u r
  let t := ∏ i, fderiv ℝ time x (v i)
  have hxPos : 0 < w x := hPos x hx.1
  have hwValue : w x = Real.exp (κ * time x) := hOnWeight hx
  have hInvValue : (w x)⁻¹ = Real.exp (-κ * time x) := hOnInverse hx
  have hRawWeight : J w k x v = κ^k * w x * t := calc
    _ = scalarJet Γ (fun y => Real.exp (κ * time y)) k x v :=
      scalarJet_eqOn Γ hOpenO hOnWeight k x hx v
    _ = iteratedDeriv k (fun u : ℝ => Real.exp (κ*u)) (time x) * t :=
      (hProfile (fun u : ℝ => Real.exp (κ*u)) (exponentialProfile_smooth κ) k x hx v).1
    _ = _ := by rw [expJet, ← hwValue]
  have hRawInverse : J (fun y => (w y)⁻¹) k x v = (-κ)^k * (w x)⁻¹ * t := calc
    _ = scalarJet Γ (fun y => Real.exp (-κ * time y)) k x v :=
      scalarJet_eqOn Γ hOpenO hOnInverse k x hx v
    _ = iteratedDeriv k (fun u : ℝ => Real.exp (-κ*u)) (time x) * t :=
      (hProfile (fun u : ℝ => Real.exp (-κ*u)) (exponentialProfile_smooth (-κ)) k x hx v).1
    _ = _ := by rw [expJet, ← hInvValue]
  have hNormWeight : (w x)⁻¹ * J w k x v = κ^k * t := calc
    _ = (w x)⁻¹ * (κ^k * w x * t) := congrArg (fun r : ℝ => (w x)⁻¹ * r) hRawWeight
    _ = κ^k * ((w x)⁻¹ * w x) * t := by ring
    _ = _ := by rw [inv_mul_cancel₀ hxPos.ne',mul_one]
  have hNormInverse : w x * J (fun y => (w y)⁻¹) k x v = (-κ)^k * t := calc
    _ = w x * ((-κ)^k * (w x)⁻¹ * t) := congrArg (fun r : ℝ => w x * r) hRawInverse
    _ = (-κ)^k * (w x * (w x)⁻¹) * t := by ring
    _ = _ := by rw [mul_inv_cancel₀ hxPos.ne',mul_one]
  run_tac liftM (recordBoundary "SAME_EXPONENTIAL_FACTORS_CANCEL_WITH_THEIR_LITERAL_POSITIVE_LIFT")
  have hUnit (r : V) : (fderiv ℝ time x r)^2 ≤ m x r r :=
    (hParallel x hx 0 r).2
  refine ⟨hNormWeight,hNormInverse,?_,?_⟩
  · rw [hNormWeight]
    exact normalized_product_bound (fderiv ℝ time x) (m x) hUnit κ k v
  · rw [hNormInverse]
    simpa only [abs_neg] using normalized_product_bound (fderiv ℝ time x) (m x) hUnit (-κ) k v

run_cmd recordBoundary "ORIGINAL_POSITIVE_WEIGHT_AND_RECIPROCAL_HAVE_ALL_SIGNED_NORMALIZED_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets
