import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactBodyWeightHasAllItsNormalizedPhysicalJetBounds
import KnotHolonomy.ProofExecution20261113.OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1498:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c7de03ae7114_B1498_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

section Locality

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem covariant_germ_zero
    (A : CovariantDerivative (𝓡 n) F V) (σ : (x : M) → V x) {x : M}
    (hσ : ∀ᶠ y in 𝓝 x, σ y = 0) : A σ x = 0 := by
  have hd₀ : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ,F)) (Bundle.zeroSection F V) x :=
    Bundle.mdifferentiableAt_zeroSection (IB := 𝓡 n) ℝ V
  have hsec : (fun y => (⟨y,σ y⟩ : TotalSpace F V)) =ᶠ[𝓝 x] Bundle.zeroSection F V := by
    filter_upwards [hσ] with y hy
    change (⟨y,σ y⟩ : TotalSpace F V) = ⟨y,0⟩
    rw [hy]
  have hd := hd₀.congr_of_eventuallyEq hsec
  have ha := A.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hd hd₀
    (Filter.univ_mem : Set.univ ∈ 𝓝 x) hσ
  change A σ x = A (0 : (y : M) → V y) x at ha
  rw [ha,CovariantDerivative.zero,Pi.zero_apply]

omit [IsManifold (𝓡 n) ∞ M] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem zero_iterated_step
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    {p : ℕ} (T : CovariantSobolev.Tensor (n := n) (V := V) p)
    {O : Set M} (hO : IsOpen O) (k : ℕ)
    (hk : ∀ (X : Fin (CovariantSobolev.tensorRank p k) →
      CovariantSobolev.VectorField (n := n) (M := M)) (x : M), x ∈ O →
        CovariantSobolev.iteratedCovariantJet F g A T k X x = 0)
    (X : Fin (CovariantSobolev.tensorRank p (k+1)) →
      CovariantSobolev.VectorField (n := n) (M := M)) (x : M) (hx : x ∈ O) :
    CovariantSobolev.iteratedCovariantJet F g A T (k+1) X x = 0 := by
  let Y := fun i : Fin (CovariantSobolev.tensorRank p k) => X i.succ
  let σ := CovariantSobolev.iteratedCovariantJet F g A T k Y
  have hσ : ∀ᶠ y in 𝓝 x, σ y = 0 :=
    Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy => hk Y y hy
  have ha := covariant_germ_zero A σ hσ
  let z₀ : Fin (CovariantSobolev.tensorRank p (k+1)) := (0 : Fin (CovariantSobolev.tensorRank p k+1))
  change A σ x (X z₀ x) - (∑ i,
    CovariantSobolev.iteratedCovariantJet F g A T k
      (Function.update Y i (CovariantSobolev.leviCivitaFormula g (Y i) (X z₀))) x) = 0
  rw [ha,zero_apply,Finset.sum_eq_zero (fun _ _ => hk _ x hx),sub_zero]

omit [IsManifold (𝓡 n) ∞ M] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
private theorem scalar_first_field_value
    (g : SmoothMetric (n := n) M) (A : CovariantDerivative (𝓡 n) F V)
    (T : CovariantSobolev.Tensor (n := n) (V := V) 0)
    (X : Fin 1 → CovariantSobolev.VectorField (n := n) (M := M)) (q : M) :
    CovariantSobolev.iteratedCovariantJet F g A T 1 X q = A (fun x => T x 0) q (X 0 q) := by
  simp only [CovariantSobolev.iteratedCovariantJet,CovariantSobolev.covariantStep,CovariantSobolev.tensorRank]
  rw [Finset.sum_of_isEmpty,sub_zero]
  apply congrArg (fun σ : (x : M) → V x => A σ q (X 0 q))
  funext x
  exact congrArg (T x) (Subsingleton.elim _ _)

end Locality

run_cmd recordBoundary "NATIVE_ORDER_SUCCESSOR_ZERO_ON_OPEN_SET"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_incoming_cartan_and_normalized_reference_shell_are_orbifold_smooth_with_exact_higher_support :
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
      let Δref := scalarNativeDeltaCore E S.adjoint g S.reference.val.val Dref;
      let fR := fun q : P => (S.weight q)⁻¹ • Δref cR q;
      let outside := fun q : P => q.val ∉ originalCompletionCompactBody disk 3;
      CovariantSobolev.SmoothTensor ad cR ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR ∧
      CovariantSobolev.SmoothTensor ad fR ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 fR ∧
      (∀ q : P, ‖cR q 0‖ ≤ 1) ∧
      (∀ q ∉ region false, ∀ᶠ y in 𝓝 q, cR y = 0) ∧
      (∀ (q : P), outside q → ∀ (j : ℕ)
        (v : Fin (CovariantSobolev.tensorRank 0 (j+1)) → TangentSpace (𝓡 4) q),
          CovariantSobolev.jetAt ad g Dref.val cR (j+1) q v = 0) ∧
      ∀ (q : P), outside q → ∀ (j : ℕ)
        (v : Fin (CovariantSobolev.tensorRank 0 j) → TangentSpace (𝓡 4) q),
          CovariantSobolev.jetAt ad g Dref.val fR j q v = 0 := by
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
  intro E g Dref ad hGeom hRegular cyl em off region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar χ cR Δref fR outside
  let J := S.adjoint
  let Aref := S.reference.val.val
  obtain ⟨Λ,_,hAmbient,hCut,_,_,_,hCartan⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region readTime hOpen hDis hRegion hTimeRead
  let cut : P → ℝ := fun q => Λ false 2 q.val
  have hTwo : (1 : ℝ) < 2 := by norm_num
  obtain ⟨_,hAmbientValue,_⟩ := hAmbient false 2 hTwo
  obtain ⟨_,hCutSupp,hCutBounds,_,_,hCutDerivative⟩ := hCut false 2 hTwo
  have hCutVal (q : P) : cut q = χ q := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,hzt,hVal⟩ := (hRegion false q).mp hq
      have hqVal : em false z = q.val := congrArg Subtype.val hVal
      have ht : readTime false q = z.2.val := hVal ▸ hTimeRead false z hz hzt
      change Λ false 2 q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_left hq,ht,← hqVal]
      exact hAmbientValue z
    · change cut q = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_right hq]
      exact image_eq_zero_of_notMem_tsupport (f := cut) (fun hs => hq (hCutSupp hs))
  have hCutCartan : (fun q : P => cut q • ζ q) = cR :=
    funext fun q => congrArg (fun t : ℝ => t • ζ q) (hCutVal q)
  have hPar (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    have he : (![CovariantSobolev.tangentFrame q i] : Fin 1 → TangentSpace (𝓡 4) q) =
        fun _ => CovariantSobolev.tangentFrame q i := by
      funext j
      rw [Fin.eq_zero j]
      rfl
    exact (congrArg (fun xs : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q xs) he).trans ((hζPar q hq).2 _)
  have hCartan' := hCartan ζ hζ hPar
  change CovariantSobolev.SmoothTensor ad (fun q : P => cut q • ζ q) ∧
    (∀ q ∉ region false, ∀ᶠ x in 𝓝 q, (fun p : P => cut p • ζ p) x = 0) ∧
    (∀ q ∈ region false, 3 ≤ readTime false q → (fun p : P => cut p • ζ p) q = ζ q) ∧
    ∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
      CovariantSobolev.jetAt ad g Dref.val (fun p : P => cut p • ζ p) 1 q ![v] =
        mvfderiv (𝓡 4) cut q v • ζ q 0 at hCartan'
  rw [hCutCartan] at hCartan'
  obtain ⟨hcSmooth,hcGerm,_,hcFirst⟩ := hCartan'
  have hcBound (q : P) : ‖cR q 0‖ ≤ 1 := by
    by_cases hq : q ∈ region false
    · change ‖χ q • ζ q 0‖ ≤ 1
      rw [← hCutVal q,norm_smul,Real.norm_of_nonneg (hCutBounds q).1,(hζPar q hq).1,mul_one]
      exact (hCutBounds q).2
    · change ‖χ q • ζ q 0‖ ≤ 1
      have hzero : χ q = 0 := if_neg hq
      rw [hzero,zero_smul,norm_zero]
      exact zero_le_one
  obtain ⟨_,_,_,_,_,hCover⟩ :=
    OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead.the_original_cutoff_cartan_and_its_weighted_normalization_lift_smoothly_on_the_same_cover
      S hGeom region readTime hOpen hDis hRegion hTimeRead ζ hζ hζPar
  have hcOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR := by
    intro s
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource G ν C.chart
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad))
    let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr
    let pack := (continuousMultilinearCurryFin0 ℝ (Model 4) ad).symm.toContinuousLinearEquiv.toContinuousLinearMap
    obtain ⟨u,hu,hRead,_,_,hDeck,_⟩ := hCover s
    have hUnpack : ContDiffOn ℝ ∞ (fun x : Model 4 => e.symm (u x)) U :=
      e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hu
    have hs : ContDiffOn ℝ ∞ (fun x : Model 4 => pack (e.symm (u x))) U := by
      set_option backward.isDefEq.respectTransparency false in
        exact (ContinuousLinearMap.contDiff (F := ContinuousMultilinearMap ℝ
          (fun _ : Fin 0 => Model 4) ad) pack).comp_contDiffOn hUnpack
    refine ⟨fun x => pack (e.symm (u x)),hs,?_,?_⟩
    · intro z v
      change e.symm (u z.val) =
        C.fiberIsometry z (cR (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))
      have hz : u z.val = e (C.fiberIsometry z (cR (ASDAdjoint.coverPoint ν C.chart z) 0)) := hRead z
      rw [hz,e.symm_apply_apply]
      exact congrArg (fun x => C.fiberIsometry z (cR (ASDAdjoint.coverPoint ν C.chart z) x))
        (Subsingleton.elim _ _)
    · intro k x hx v
      change e.symm (u (ASDAdjoint.deckCoordinates ν k x)) = C.isotropy k (e.symm (u x))
      have hxD : u (ASDAdjoint.deckCoordinates ν k x) = e (C.isotropy k (e.symm (u x))) := hDeck k x hx
      rw [hxD,e.symm_apply_apply]
  run_tac liftM (recordBoundary "ORIGINAL_CARTAN_CUTOFF_HAS_NATIVE_AND_FULL_AXIS_SMOOTHNESS")
  let O : Set P := {q | outside q}
  have hO : IsOpen O := by
    change IsOpen (((Subtype.val : P → Completion.Ambient disk) ⁻¹'
      (originalCompletionCompactBody disk 3))ᶜ)
    exact ((original_completion_compact_body_isCompact disk 3).isClosed.preimage continuous_subtype_val).isOpen_compl
  have hProfile : tsupport (deriv Real.smoothTransition) ⊆ Icc (0 : ℝ) 1 := by
    let p := KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff
    have hp : p 0 = Real.smoothTransition := by
      funext t
      simp [p,KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff]
    have hs := KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay.tailCutoff_deriv_tsupport 0
    change tsupport (deriv (p 0)) ⊆ Icc (0 : ℝ) (0+1) at hs
    rw [hp,zero_add] at hs
    exact hs
  have hcFirstOutside (q : P) (hq : q ∈ O) (v : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g Dref.val cR 1 q ![v] = 0 := by
    rw [hcFirst]
    suffices h : mvfderiv (𝓡 4) cut q v = 0 by rw [h,zero_smul]
    by_cases hf : q ∈ region false
    · obtain ⟨e,he,ht⟩ := original_two_end_regions_cover_outside_actual_compact_body
        G region readTime hRegion hTimeRead 3 (by norm_num) q hq
      have heq : e = false := by
        cases e with
        | false => rfl
        | true => exact False.elim (Set.disjoint_left.mp hDis hf he)
      subst e
      obtain ⟨z,hz,hzt,rfl⟩ := (hRegion false q).mp hf
      rw [hTimeRead false z hz hzt] at ht
      obtain ⟨L,hL⟩ := original_actual_endVector_is_continuous_linear_equivalence G false z hz
      have hv : ASDGeometry.endVector G false z hz (L.symm v) = v :=
        (hL _).symm.trans (L.apply_symm_apply v)
      have hDerivZero : deriv Real.smoothTransition (z.2.val - 2) = 0 := by
        apply notMem_support.mp
        intro hs
        have hp := hProfile (subset_tsupport _ hs)
        exact (not_le_of_gt (by linarith : (1 : ℝ) < z.2.val - 2)) hp.2
      rw [← hv,hCutDerivative z hz hzt,hDerivZero,zero_mul]
    · have hCutZero : cut =ᶠ[𝓝 q] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs => hf (hCutSupp hs))
      have hEq := hCutZero.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
      have hDv : mvfderiv (𝓡 4) cut q =
          mvfderiv (𝓡 4) (fun _ : P => (0 : ℝ)) q := by
        ext w
        exact DFunLike.congr_fun hEq w
      rw [hDv,mvfderiv_const,zero_apply]
  have hcAll (j : ℕ) :
      ∀ (X : Fin (CovariantSobolev.tensorRank 0 (j+1)) →
        CovariantSobolev.VectorField (n := 4) (M := P)) (q : P), q ∈ O →
        CovariantSobolev.iteratedCovariantJet ad g Dref.val cR (j+1) X q = 0 := by
    induction j with
    | zero =>
      intro X q hq
      let Y : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := P) := X
      let v := Y 0 q
      have he : (![v] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => v := by
        funext i
        rw [Fin.eq_zero i]
        rfl
      have h := (congrArg (fun xs : Fin 1 → TangentSpace (𝓡 4) q =>
        CovariantSobolev.jetAt ad g Dref.val cR 1 q xs) he).symm.trans (hcFirstOutside q hq v)
      exact (scalar_first_field_value g Dref.val cR Y q).trans
        ((original_adjoint_scalar_first_native_jet_value E J g Dref.val cR q v).symm.trans h)
    | succ j ih =>
      exact zero_iterated_step g Dref.val cR hO (j+1) ih
  have hcJets (q : P) (hq : outside q) (j : ℕ)
      (v : Fin (CovariantSobolev.tensorRank 0 (j+1)) → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g Dref.val cR (j+1) q v = 0 :=
    hcAll j _ q hq
  run_tac liftM (recordBoundary "ALL_POSITIVE_CARTAN_JETS_ZERO_OUTSIDE_THE_TRUE_BODY")
  obtain ⟨hDs,hDOrb,_⟩ :=
    OriginalASDNativeReferenceLaplacianCommutesWithItsHigherTrace.the_actual_unweighted_reference_laplacian_has_the_covariant_negative_trace_at_every_order
      S hGeom cR hcSmooth
  obtain ⟨_,hw,hwBounds,hWeightCover⟩ :=
    OriginalASDFullAxisWeightHasAllItsExactNormalizedCovariantJets.the_same_positive_full_axis_weight_and_reciprocal_have_exact_normalized_covariant_jets
      S hGeom (fun e : Bool => e = false) hRegular
  let invW : P → ℝ := fun q => (S.weight q)⁻¹
  let a := originalRealScalarTensor invW
  have hInvW : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ invW :=
    hw.inv₀ (fun q => (hwBounds q).1.ne')
  obtain ⟨c,hcs,hco,hcVal,_⟩ :=
    OriginalASDRealAndAdjointTensorProductHasLiteralFirstCovariantRule.the_actual_real_adjoint_tensor_product_has_native_smoothness_and_exact_first_leibniz_rule
      S hGeom 0 0 a (Δref cR) (original_real_scalar_tensor_smooth invW hInvW) hDs
  have hfEq : c = fR := by
    funext q
    apply ContinuousMultilinearMap.ext
    intro v
    let z : Fin 0 → TangentSpace (𝓡 4) q := 0
    have hv : (Fin.append z z : Fin 0 → TangentSpace (𝓡 4) q) = v := by
      funext i
      exact Fin.elim0 i
    change c q v = invW q • Δref cR q v
    exact (congrArg (fun w : Fin 0 → TangentSpace (𝓡 4) q => c q w) hv.symm).trans
      ((hcVal q z z).trans (congrArg (fun w => invW q • Δref cR q w) (Subsingleton.elim z v)))
  have hfSmooth : CovariantSobolev.SmoothTensor ad fR := hfEq ▸ hcs
  have hfOrb : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 fR := by
    rw [← hfEq]
    apply hco _ (hDOrb hcOrb)
    intro s
    obtain ⟨w,hws,hwr,_,hwPos,_,_⟩ := hWeightCover s
    let pack := (continuousMultilinearCurryFin0 ℝ (Model 4) ℝ).symm
    refine ⟨fun x => pack ((w x)⁻¹),?_,?_⟩
    · exact pack.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (hws.inv (fun x hx => (hwPos x hx).ne'))
    · intro z v
      exact congrArg Inv.inv (hwr z)
  have hfZero (q : P) (hq : q ∈ O) : fR q = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    change invW q • (Δref cR q v) = (0 : ASDAdjoint.Fiber E q)
    have hz : Δref cR q v = 0 := by
      let H (i j : Fin 4) : ASDAdjoint.Fiber E q :=
        (CovariantSobolev.metricGram g q)⁻¹ i j •
          CovariantSobolev.jetAt ad g Dref.val cR 2 q ![CovariantSobolev.tangentFrame q i,
            CovariantSobolev.tangentFrame q j]
      have hTrace : ∑ i : Fin 4, ∑ j : Fin 4, H i j = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        apply Finset.sum_eq_zero
        intro j _
        exact (congrArg (fun z : ASDAdjoint.Fiber E q =>
          (CovariantSobolev.metricGram g q)⁻¹ i j • z) (hcJets q hq 1 _)).trans (smul_zero _)
      exact (congrArg (fun z : ASDAdjoint.Fiber E q => -z) hTrace).trans neg_zero
    exact (congrArg (fun z : ASDAdjoint.Fiber E q => invW q • z) hz).trans (smul_zero _)
  have hfAll (j : ℕ) :
      ∀ (X : Fin (CovariantSobolev.tensorRank 0 j) →
        CovariantSobolev.VectorField (n := 4) (M := P)) (q : P), q ∈ O →
        CovariantSobolev.iteratedCovariantJet ad g Dref.val fR j X q = 0 := by
    induction j with
    | zero =>
      intro X q hq
      simp [CovariantSobolev.iteratedCovariantJet,hfZero q hq]
    | succ j ih => exact zero_iterated_step g Dref.val fR hO j ih
  exact ⟨hcSmooth,hcOrb,hfSmooth,hfOrb,hcBound,hcGerm,hcJets,fun q hq j _ => hfAll j _ q hq⟩

run_cmd recordBoundary "TRUE_WEIGHTED_REFERENCE_SHELL_HAS_ALL_NATIVE_JETS_ON_THE_SAME_BODY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCartanCutoffAndReferenceShellHaveTheirActualAllOrderSupport
