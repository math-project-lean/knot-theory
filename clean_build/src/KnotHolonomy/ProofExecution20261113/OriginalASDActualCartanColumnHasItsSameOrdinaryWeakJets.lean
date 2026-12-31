import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsSameOrdinaryWeakJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1459:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_91302f006e58_B1459_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_normalized_cartan_column_is_smooth_and_has_all_its_same_regular_chart_jets :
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
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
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
      CovariantSobolev.SmoothTensor ad cR ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E)
        (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
        let ΔA := scalarNativeDeltaCore E J g A.val.val DA;
        let force : ASDAdjoint.CovariantTensor E 0 := fun q => (S.weight q)⁻¹ • ΔA cR q;
        ∀ a : P,
          let V := Model 4;
          let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
          let W := fun k : ℕ => EuclideanSpace ℝ (I k);
          let c := extChartAt (𝓡 4) a;
          let U := AdjointTensorChartReadout.chartDomain E J a;
          let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          let bF := stdOrthonormalBasis ℝ ad;
          let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
          IsOpen U ∧ ContDiffOn ℝ ∞ (read0 force) U ∧
          let F := EuclideanSpace ℝ (Fin (Fintype.card (I 0)));
          ∀ (L : V ≃L[ℝ] V) (R : W 0 ≃ₗᵢ[ℝ] F) (Uhat : Set V),
            let coord := fun x : V => c a + L x;
            IsOpen Uhat → Set.MapsTo coord Uhat U →
            let f := fun x : V => R (read0 force (coord x));
            ContDiffOn ℝ ∞ f Uhat ∧
            ∀ (x₀ : V) (r : ℝ), 0 < r → Metric.closedBall x₀ r ⊆ Uhat →
              let B := Metric.ball x₀ r;
              let flat := (volume : Measure V).restrict B;
              let δ := fun (i : Fin 4) (v : V → F) x => fderiv ℝ v x (d i);
              let iter := fun (word : List (Fin 4)) (v : V → F) => word.foldr δ v;
              ∃ jets : List (Fin 4) → Lp F 2 flat,
                (∀ word, (fun x : V => jets word x) =ᵐ[flat] iter word f) ∧
                (∀ (word : List (Fin 4)) (i : Fin 4) (v : V → F),
                  ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                  (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                    -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) ∧
                ∀ (word : List (Fin 4)) (M : ℝ),
                  0 ≤ M → (∀ x ∈ B, ‖iter word f x‖ ≤ M) →
                  ‖jets word‖ ≤ (measureUnivNNReal flat : ℝ) ^ ((2 : ℝ)⁻¹) * M := by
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
  intro E J g Dref ad hGeom hWeight hWeightPos cyl em off
    region readTime hOpen hDisj hRegion hTime ζ hζSmooth hζ χ cR
  obtain ⟨steps, _, hProfiles, hCut, _, _, _, hCartan⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region readTime hOpen hDisj hRegion hTime
  let Λ : Completion.Ambient disk → ℝ := steps false 2
  have hTwo : (1 : ℝ) < 2 := by norm_num
  have hCutSupport : tsupport (fun q : P => Λ q.val) ⊆ region false :=
    (hCut false 2 hTwo).2.1
  have hΛRead (q : P) : Λ q.val = χ q := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,hzt,hVal⟩ := (hRegion false q).mp hq
      have hqVal : em false z = q.val := congrArg Subtype.val hVal
      have ht : readTime false q = z.2.val := hVal ▸ hTime false z hz hzt
      change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_left hq, ht, ← hqVal]
      exact (hProfiles false 2 hTwo).2.1 z
    · change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_right hq]
      exact image_eq_zero_of_notMem_tsupport (f := fun p : P => Λ p.val)
        (fun hs => hq (hCutSupport hs))
  have hPar (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    have hvec : ![CovariantSobolev.tangentFrame q i] =
        (fun _ : Fin 1 => CovariantSobolev.tangentFrame q i) := by
      funext j
      fin_cases j
      rfl
    exact (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q vs) hvec).trans ((hζ q hq).2 _)
  have hCR : CovariantSobolev.SmoothTensor ad cR := by
    have hs : CovariantSobolev.SmoothTensor ad (fun q : P => Λ q.val • ζ q) :=
      (hCartan ζ hζSmooth hPar).1
    rw [show (fun q : P => Λ q.val • ζ q) = cR by
      funext q
      change Λ q.val • ζ q = χ q • ζ q
      rw [hΛRead]] at hs
    exact hs
  let T : ASDAdjoint.CovariantTensor E 0 := fun q => (S.weight q)⁻¹ • cR q
  have hTSmooth : CovariantSobolev.SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E J (fun q => (S.weight q)⁻¹)
      (hWeight.inv₀ fun q => (hWeightPos q).ne') 0 cR hCR
  have hRecover : (fun q : P => S.weight q • T q) = cR := by
    funext q
    change S.weight q • (S.weight q)⁻¹ • cR q = cR q
    rw [smul_smul, mul_inv_cancel₀ (hWeightPos q).ne', one_smul]
  run_tac liftM (recordBoundary "SAME_INCOMING_CARTAN_AND_RECIPROCAL_WEIGHT")
  refine ⟨hCR, ?_⟩
  intro A DA ΔA force a V I Wd c U d bF read0
  obtain ⟨hU, _, _, _, hK, _, hNative, lower, zero, hLower, hZero, hExpansion⟩ :=
    OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator.the_same_actual_scalar_connection_has_its_conjugate_regular_coordinate_normal_form
      S hGeom A DA S.weight hWeight hWeightPos a
  let fT : V → Wd 0 := read0 T
  have hFT : ContDiffOn ℝ ∞ fT U :=
    AdjointTensorChartReadout.localReadout_smooth E J g a bF T hTSmooth
  run_tac liftM (recordBoundary "ACTUAL_REGULAR_OPERATOR_AND_SMOOTH_COEFFICIENTS")
  let Kmat (x : V) : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => ∑ l : Fin 4, (ChartSmoothMetricFrame.frameCoeff g a x l).ofLp i *
      (ChartSmoothMetricFrame.frameCoeff g a x l).ofLp j
  have hKentry (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => Kmat x i j) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hK i) j
  let first (i : Fin 4) (x : V) := fderiv ℝ fT x (d i)
  have hFirst (i : Fin 4) : ContDiffOn ℝ ∞ (first i) U :=
    (hFT.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let second (i j : Fin 4) (x : V) := fderiv ℝ (first j) x (d i)
  have hSecond (i j : Fin 4) : ContDiffOn ℝ ∞ (second i j) U :=
    ((hFirst j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  let normal (x : V) : Wd 0 :=
    -(∑ i : Fin 4, ∑ j : Fin 4, Kmat x i j • second i j x) +
      (∑ i : Fin 4, lower i x (first i x)) + zero x (fT x)
  have hNormal : ContDiffOn ℝ ∞ normal U := by
    have hPrincipal : ContDiffOn ℝ ∞
        (fun x => ∑ i : Fin 4, ∑ j : Fin 4, Kmat x i j • second i j x) U :=
      ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hKentry i j).smul (hSecond i j)
    have hLowerTerm : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, lower i x (first i x)) U :=
      ContDiffOn.sum fun i _ => (hLower i).clm_apply (hFirst i)
    exact (hPrincipal.neg.add hLowerTerm).add (hZero.clm_apply hFT)
  run_tac liftM (recordBoundary "SIGNED_NORMAL_FORM_SMOOTH")
  have hReadValue (z : V) :
      read0 force z = (S.weight (c.symm z))⁻¹ • read0 (ΔA cR) z := by
    let κ := (S.weight (c.symm z))⁻¹
    let Fz : ASDAdjoint.CovariantTensor E 0 := κ • ΔA cR
    have hRead := AdjointTensorChartReadout.localReadout_full_value E J (p := 0) g a bF
    have hHere : read0 force z = read0 Fz z := by
      have hForce := congrFun (congrFun hRead force) z
      have hConstant := congrFun (congrFun hRead Fz) z
      exact hForce.trans hConstant.symm
    exact hHere.trans (congrFun (read0.map_smul κ (ΔA cR)) z)
  run_tac liftM (recordBoundary "ORIGINAL_RANK_ZERO_READ_POINTWISE_SCALAR")
  have hReadSmooth : ContDiffOn ℝ ∞ (read0 force) U := by
    refine hNormal.congr ?_
    intro z hz
    have hN := hNative T hTSmooth z hz
    change _ = (S.weight (c.symm z))⁻¹ • read0 (ΔA (fun q => S.weight q • T q)) z at hN
    have hW := congrArg (fun Q : ASDAdjoint.CovariantTensor E 0 =>
      (S.weight (c.symm z))⁻¹ • read0 (ΔA Q) z) hRecover
    exact (hReadValue z).trans ((hN.trans hW).symm.trans (hExpansion fT hFT z hz))
  run_tac liftM (recordBoundary "SAME_NORMALIZED_CARTAN_COLUMN_REGULAR_SMOOTH")
  refine ⟨hU, hReadSmooth, ?_⟩
  intro F L R Uhat coord hOpenUhat hMaps f
  have hCoord : ContDiff ℝ ∞ coord :=
    contDiff_const.add L.toContinuousLinearMap.contDiff
  have hF : ContDiffOn ℝ ∞ f Uhat :=
    R.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hReadSmooth.comp hCoord.contDiffOn hMaps)
  refine ⟨hF, ?_⟩
  intro x₀ r hr hBall B flat δ iter
  exact OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets.every_smooth_field_on_the_original_full_cover_ball_has_its_own_ordered_L2_weak_jets
    (Fintype.card (I 0)) Uhat x₀ r hOpenUhat hr hBall f hF

run_cmd recordBoundary "SAME_AFFINE_READ_ORDERED_WEAK_JETS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsSameOrdinaryWeakJets
