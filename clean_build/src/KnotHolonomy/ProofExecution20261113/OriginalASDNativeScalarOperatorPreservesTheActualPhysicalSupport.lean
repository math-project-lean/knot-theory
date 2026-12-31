import KnotHolonomy.ProofExecution20261113.OriginalASDChosenBoundaryCartanDataUsesTheSamePhysicalCutoffInverse
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B1188:{stage}:NOT_PASS {← IO.monoMsNow}"
  out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

section Restriction

variable {M C : Type*} [MeasurableSpace M] [NormedAddCommGroup C]

private def restrictLp (μ : Measure M) (s : Set M) (f : Lp C 2 μ) : Lp C 2 (μ.restrict s) :=
  ((Lp.memLp f).restrict s).toLp f

private theorem restrictLp_read (μ : Measure M) (s : Set M) (f : Lp C 2 μ) :
    (fun x => restrictLp μ s f x) =ᵐ[μ.restrict s] (fun x => f x) :=
  ((Lp.memLp f).restrict s).coeFn_toLp

private theorem restrictLp_continuous (μ : Measure M) (s : Set M) :
    Continuous (restrictLp (C := C) μ s) := by
  have hLip : LipschitzWith 1 (restrictLp (C := C) μ s) := by
    intro f g
    simp only [ENNReal.coe_one, one_mul]
    rw [Lp.edist_def, Lp.edist_def,
      eLpNorm_congr_ae ((restrictLp_read μ s f).sub (restrictLp_read μ s g))]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  exact hLip.continuous

end Restriction

run_cmd recordBoundary "CONTINUOUS_RESTRICTION_OF_ACTUAL_COEFFICIENT_LP"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 150000 in
theorem same_normalized_native_scalar_operator_preserves_support_of_the_actual_closed_core_limit :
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
  let Core := fun k => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k;
  let Native := fun k => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 k;
  let Jet := fun k => ASDDomains.JetSpace μ 0 k;
  let coreJet := fun k (a : Core k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 k a;
  let op := fun (T : ASDAdjoint.CovariantTensor E 0) (q : P) =>
    (S.weight q)⁻¹ • scalarNativeDeltaCore E J g Aref Dref (fun q => S.weight q • T q) q;
  ∀ (A : Set P), IsClosed A →
    (∀ a : Core 2, (∀ q : P, q ∉ A → a.val.val q = 0) → ∀ q : P, q ∉ A → op a.val.val q = 0) ∧
    ∀ (X : Submodule ℝ (Jet 2)) (Y : Submodule ℝ (Jet 0)),
      (X : Set (Jet 2)) = Native 2 → (Y : Set (Jet 0)) = Native 0 →
      ∀ N0 : X →L[ℝ] Y,
        (∀ a : Core 2, ∃ b : Core 0,
          b.val.val = op a.val.val ∧
          ∀ x : X, x.val = coreJet 2 a → (N0 x).val = coreJet 0 b) →
        ∀ (x : X) (a : ℕ → Core 2),
          (∀ n (q : P), q ∉ A → (a n).val.val q = 0) →
          Tendsto (fun n => coreJet 2 (a n)) atTop (𝓝 x.val) →
          (fun q : P => (N0 x).val 0 q) =ᵐ[μ.restrict Aᶜ] 0 := by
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
  intro E J g Aref Dref ad μ Core Native Jet coreJet op A hA
  have hIter (V : ASDAdjoint.CovariantTensor E 0) (hV : ∀ q : P, q ∉ A → V q = 0) :
      ∀ k (W : Fin (CovariantSobolev.tensorRank 0 k) → CovariantSobolev.VectorField (n := 4) (M := P))
        (q : P), q ∉ A → CovariantSobolev.iteratedCovariantJet ad g Dref.val V k W q = 0 := by
    intro k
    induction k with
    | zero =>
      intro W q hq
      change V q (fun i => W i q) = 0
      rw [hV q hq]
      rfl
    | succ k ih =>
      intro W q hq
      let tail : Fin (CovariantSobolev.tensorRank 0 k) → CovariantSobolev.VectorField (n := 4) (M := P) :=
        fun i => W i.succ
      let head : CovariantSobolev.VectorField (n := 4) (M := P) :=
        W (0 : Fin (CovariantSobolev.tensorRank 0 k + 1))
      let F := CovariantSobolev.iteratedCovariantJet ad g Dref.val V k tail
      have hGerm : ∀ᶠ y in 𝓝 q, F y = 0 := by
        filter_upwards [hA.isOpen_compl.mem_nhds hq] with y hy
        exact ih tail y hy
      have h0 : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y : P => (⟨y,0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 4) (F := ASDAdjoint.AdjointModel)
          ℝ (ASDAdjoint.Fiber E)
      have hF : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun y : P => (⟨y,F y⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
        h0.congr_of_eventuallyEq (hGerm.mono fun y hy =>
          congrArg (fun a => (⟨y,a⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) hy)
      have hcov := Dref.val.isCovariantDerivativeOnUniv
      have hD : Dref.val F q = Dref.val 0 q :=
        hcov.congr_of_eventuallyEq hF h0 Filter.univ_mem hGerm
      have hD0 : Dref.val 0 q = 0 := hcov.zero (x := q)
      have hs : (∑ i : Fin (CovariantSobolev.tensorRank 0 k),
          CovariantSobolev.iteratedCovariantJet ad g Dref.val V k
            (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) head)) q) = 0 :=
        Finset.sum_eq_zero fun i _ => ih _ q hq
      change Dref.val F q (head q) -
        (∑ i : Fin (CovariantSobolev.tensorRank 0 k), CovariantSobolev.iteratedCovariantJet ad g Dref.val V k
          (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) head)) q) = 0
      rw [hD, hD0, hs]
      simp
  have hOp (a : Core 2) (ha : ∀ q : P, q ∉ A → a.val.val q = 0) (q : P) (hq : q ∉ A) :
      op a.val.val q = 0 := by
    let V : ASDAdjoint.CovariantTensor E 0 := fun y => S.weight y • a.val.val y
    have hV (y : P) (hy : y ∉ A) : V y = 0 := by
      change S.weight y • a.val.val y = 0
      rw [ha y hy, smul_zero]
    have hJet (v : Fin (CovariantSobolev.tensorRank 0 2) → TangentSpace (𝓡 4) q) :
        CovariantSobolev.jetAt ad g Dref.val V 2 q v = 0 :=
      hIter V hV 2 (fun i => FiberBundle.extend (Model 4) (v i)) q hq
    have hTrace : scalarNativeDeltaCore E J g Aref Dref V q = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
        CovariantSobolev.jetAt ad g Dref.val V 2 q
          ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) = 0
      simp only [hJet, smul_zero, Finset.sum_const_zero, neg_zero]
    change (S.weight q)⁻¹ • scalarNativeDeltaCore E J g Aref Dref V q = 0
    rw [hTrace]
    exact smul_zero (A := TangentSpace (𝓡 4) q [×0]→L[ℝ] ASDAdjoint.Fiber E q)
      (S.weight q)⁻¹
  run_tac liftM (recordBoundary "SAME_NATIVE_COVARIANT_JET_GERMS_AND_SCALAR_TRACE")
  refine ⟨hOp, ?_⟩
  intro X Y hX hY N0 hN0 x a ha hlim
  have hCoreCoeff (b : Core 0) (hb : ∀ q : P, q ∉ A → b.val.val q = 0) :
      (fun q : P => coreJet 0 b 0 q) =ᵐ[μ.restrict Aᶜ] 0 := by
    have hr : (fun q : P => coreJet 0 b 0 q) =ᵐ[μ]
        CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 :=
      (b.val.property.2 (0 : Fin 1)).coeFn_toLp
    have hrr : (fun q : P => coreJet 0 b 0 q) =ᵐ[μ.restrict Aᶜ]
        CovariantSobolev.weightedJet ad g Dref.val ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 :=
      ae_restrict_of_ae hr
    refine Filter.EventuallyEq.trans hrr ?_
    letI : BorelSpace P := ⟨rfl⟩
    filter_upwards [ae_restrict_mem hA.isOpen_compl.measurableSet (μ := μ)] with q hq
    have hbq := hb q hq
    simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
      CovariantSobolev.metricFiberCoefficient, hbq, zero_apply, map_zero, Finsupp.zero_apply, mul_zero,
      Finset.sum_const_zero, Pi.zero_apply]
    rfl
  let aX (n : ℕ) : X := ⟨coreJet 2 (a n), by
    change coreJet 2 (a n) ∈ (X : Set (Jet 2))
    rw [hX]
    exact subset_closure ⟨a n,rfl⟩⟩
  have hXa : Tendsto aX atTop (𝓝 x) := tendsto_subtype_rng.mpr hlim
  let C0 := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
  let R : Lp C0 2 μ → Lp C0 2 (μ.restrict Aᶜ) := restrictLp μ Aᶜ
  have hProj : Continuous (fun y : Jet 0 => y 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin 1 => Lp (CovariantSobolev.JetValue
      (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 μ) 0).continuous
  have hCont : Continuous (fun y : X => R ((N0 y).val 0)) :=
    (restrictLp_continuous μ Aᶜ).comp (hProj.comp (continuous_subtype_val.comp N0.continuous))
  have hOutZero (n : ℕ) : R ((N0 (aX n)).val 0) = 0 := by
    obtain ⟨b,hb,hbx⟩ := hN0 (a n)
    have hb0 (q : P) (hq : q ∉ A) : b.val.val q = 0 :=
      (congrFun hb q).trans (hOp (a n) (ha n) q hq)
    rw [hbx (aX n) rfl]
    apply Lp.ext
    exact ((restrictLp_read μ Aᶜ (coreJet 0 b 0)).trans (hCoreCoeff b hb0)).trans
      (Lp.coeFn_zero C0 2 (μ.restrict Aᶜ)).symm
  have ht : Tendsto (fun n : ℕ => R ((N0 (aX n)).val 0)) atTop (𝓝 (R ((N0 x).val 0))) :=
    hCont.continuousAt.tendsto.comp hXa
  have ht0 : Tendsto (fun _ : ℕ => (0 : Lp C0 2 (μ.restrict Aᶜ))) atTop
      (𝓝 (R ((N0 x).val 0))) := by simpa only [hOutZero] using ht
  have hx0 : R ((N0 x).val 0) = 0 := tendsto_nhds_unique ht0 tendsto_const_nhds
  have hr : (fun q : P => R ((N0 x).val 0) q) =ᵐ[μ.restrict Aᶜ] (fun q : P => (N0 x).val 0 q) :=
    restrictLp_read μ Aᶜ ((N0 x).val 0)
  rw [hx0] at hr
  exact hr.symm.trans (Lp.coeFn_zero C0 2 (μ.restrict Aᶜ))

run_cmd recordBoundary "SAME_PHYSICAL_SUPPORT_IN_COMPLETED_NATIVE_TARGET"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarOperatorPreservesTheActualPhysicalSupport
