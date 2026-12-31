import KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition
import KnotHolonomy.ProofExecution20261113.OriginalASDActualAngularGraphHasBoundedArclengthH1TimeProfiles

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1289:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0a383820706a_B1289_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (K : Representative) (n : ℕ), n ≠ 0 →
  ∀ (b : Complement K) (c : Circle) (R : ℝ), R ≤ innerRadius K →
    let Ω := tubeArclengthSpatialRegion K c R ∩
      {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0};
    let p := fun y : Spatial =>
      regularCoveredParam K n b ((tubeArclengthSpatialChart K c).symm y);
    IsOpen Ω ∧
      ∀ (y : Spatial), y ∈ Ω → ∀ a : Complement K,
        let old := extChartAt (𝓡 3) a;
        p y ∈ old.source →
        ∃ σ : OpenPartialHomeomorph Spatial Spatial,
          old (p y) ∈ σ.source ∧ σ (old (p y)) = y ∧
          σ.source ⊆ old.target ∧ σ.target ⊆ Ω ∧
          ContDiffOn ℝ ∞ σ σ.source ∧ ContDiffOn ℝ ∞ σ.symm σ.target ∧
          (∀ v ∈ σ.target, p v ∈ old.source ∧ old (p v) = σ.symm v) ∧
          (∀ x ∈ σ.source, p (σ x) = old.symm x)

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev spatialModel := 𝓘(ℝ, Spatial)

private abbrev puncturedArclength (K : Representative) (c : Circle) (R : ℝ) : Set Spatial :=
  tubeArclengthSpatialRegion K c R ∩ {y : Spatial | (arclengthSpatialCoordinates.symm y).2 ≠ 0}

private abbrev arclengthParam (K : Representative) (n : ℕ) (b : Complement K) (c : Circle)
    (y : Spatial) : Complement K :=
  regularCoveredParam K n b ((tubeArclengthSpatialChart K c).symm y)

private theorem punctured_arclength_open (K : Representative) (c : Circle) (R : ℝ) :
    IsOpen (puncturedArclength K c R) :=
  (tubeArclengthSpatialRegion_isOpen K c R).inter
    (isOpen_ne_fun (continuous_snd.comp arclengthSpatialCoordinates.symm.continuous) continuous_const)

private theorem arclength_target_mem (K : Representative) (c : Circle) {R : ℝ} {y : Spatial}
    (hy : y ∈ puncturedArclength K c R) : y ∈ (tubeArclengthSpatialChart K c).target := by
  have h : (arclengthSpatialCoordinates.symm y).1 ∈ (tubeArclengthChart K c).target := hy.1.1
  rw [tubeArclengthSpatialChart_target]
  simpa only [arclengthSpatialCoordinates_symm_apply, Set.mem_ofPred_eq] using h

private theorem arclength_normal (K : Representative) (c : Circle) (y : Spatial) :
    ((tubeArclengthSpatialChart K c).symm y).2 = (arclengthSpatialCoordinates.symm y).2 := by
  rw [tubeArclengthSpatialChart_symm_apply, arclengthSpatialCoordinates_symm_apply]

private theorem arclength_native_source (K : Representative) (c : Circle) {R : ℝ}
    (hR : R ≤ innerRadius K) {y : Spatial} (hy : y ∈ puncturedArclength K c R) :
    (tubeArclengthSpatialChart K c).symm y ∈ nativeTubeSourceOpen K ∧
      ‖((tubeArclengthSpatialChart K c).symm y).2‖ ≤ innerRadius K := by
  have hBall : (arclengthSpatialCoordinates.symm y).2 ∈ Metric.ball (0 : E2) R := hy.1.2
  have hNorm : ‖((tubeArclengthSpatialChart K c).symm y).2‖ < R := by
    rw [arclength_normal]
    simpa only [Metric.mem_ball, dist_zero_right] using hBall
  have hTube : R ≤ tubeRadius K :=
    hR.trans ((innerRadius_lt_outerRadius K).trans (outerRadius_lt_tubeRadius K)).le
  have hNe : ((tubeArclengthSpatialChart K c).symm y).2 ≠ 0 :=
    (arclength_normal K c y) ▸ hy.2
  exact ⟨⟨hNorm.trans_le hTube,hNe⟩,hNorm.le.trans hR⟩

private theorem arclength_inverse_deriv_inj (K : Representative) (c : Circle)
    {y : Spatial} (hy : y ∈ (tubeArclengthSpatialChart K c).target) :
    Function.Injective
      (mfderiv spatialModel sourceModel (fun z : Spatial => (tubeArclengthSpatialChart K c).symm z) y) := by
  let e := tubeArclengthSpatialChart K c
  let L := mfderiv spatialModel sourceModel (fun z : Spatial => e.symm z) y
  let J := mfderiv sourceModel spatialModel (fun z : Source => e z) (e.symm y)
  have hI := (tubeArclengthSpatialChart_symm_contMDiff K c).mdifferentiable (by simp) y
  have hE := (tubeArclengthSpatialChart_contMDiffAt K c (e.map_target hy)).mdifferentiableAt (by simp)
  have he : (fun z : Source => e z) ∘ (fun z : Spatial => e.symm z) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have hEq : J.comp L = ContinuousLinearMap.id ℝ (TangentSpace spatialModel y) := by
    have h := he.mfderiv_eq (I := spatialModel) (I' := spatialModel)
    rw [mfderiv_comp y hE hI, mfderiv_id] at h
    exact h
  have hLeft : Function.LeftInverse J L :=
    fun v => congrArg (fun T : TangentSpace spatialModel y →L[ℝ] TangentSpace spatialModel y => T v) hEq
  exact hLeft.injective

private theorem native_covered_deriv_inj (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    Function.Injective (mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x) := by
  let D := mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) x
  intro u v huv
  by_contra hne
  have hzero : D (u - v) = 0 := by rw [map_sub,huv,sub_self]
  have hne' : nativeTubeSourceDerivativeEquiv K x (u - v) ≠ 0 := by
    intro hh
    apply hne
    exact sub_eq_zero.mp ((nativeTubeSourceDerivativeEquiv K x).injective (hh.trans (map_zero _).symm))
  have hpos := tubeProductConeTensor_self_pos K (one_ne_zero : (1 : ℝ) ≠ 0) x.property.2 _ hne'
  have he := patchedConeInner_coveredParam K hn x hx (u - v) (u - v)
  change
    patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n x) (D (u - v)) (D (u - v)) =
      tubeProductConeTensor K 1 (x : Source)
        (nativeTubeSourceDerivativeEquiv K x (u - v)) (nativeTubeSourceDerivativeEquiv K x (u - v)) at he
  rw [hzero] at he
  have hz : patchedConeInner K (n : ℝ) (nativeTubeCoveredParam K n x) 0 0 = 0 := by
    simpa only [zero_smul, zero_mul] using patchedConeInner_smul_left K (n : ℝ) 0 (nativeTubeCoveredParam K n x) 0 0
  exact hpos.ne' (he.symm.trans hz)

run_cmd recordBoundary "EXACT_PUNCTURED_REGION_AND_NATIVE_POSITIVE_COVER_DIFFERENTIAL"


private theorem arclength_param_derivative (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (b : Complement K) (c : Circle) {R : ℝ} (hR : R ≤ innerRadius K)
    {y : Spatial} (hy : y ∈ puncturedArclength K c R) :
    ContMDiffAt spatialModel (𝓡 3) ∞ (arclengthParam K n b c) y ∧
      Function.Injective (mfderiv spatialModel (𝓡 3) (arclengthParam K n b c) y) := by
  classical
  let e := tubeArclengthSpatialChart K c
  let U := puncturedArclength K c R
  let q : nativeTubeSourceOpen K := ⟨e.symm y, (arclength_native_source K c hR hy).1⟩
  let lift (z : Spatial) : nativeTubeSourceOpen K :=
    if hz : z ∈ U then ⟨e.symm z, (arclength_native_source K c hR hz).1⟩ else q
  let inc : nativeTubeSourceOpen K → Source := Subtype.val
  have hLift {z : Spatial} (hz : z ∈ U) : inc (lift z) = e.symm z := by
    simp [lift, hz, inc]
  have hOpen : IsOpen U := punctured_arclength_open K c R
  have hGerm : inc ∘ lift =ᶠ[𝓝 y] (fun z : Spatial => e.symm z) := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact hLift hz
  have hs : ContMDiffAt spatialModel sourceModel ∞ (inc ∘ lift) y :=
    ((tubeArclengthSpatialChart_symm_contMDiff K c).contMDiffAt).congr_of_eventuallyEq hGerm
  have hLiftMD : ContMDiffAt spatialModel sourceModel ∞ lift y :=
    (ContMDiffAt.subtypeVal_comp_iff (nativeTubeSourceOpen K) lift y).mp hs
  have hIncMD : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
  have hD :=
    hGerm.mfderiv_eq (I := spatialModel) (I' := sourceModel)
  rw [mfderiv_comp y (hIncMD.mdifferentiable (by simp) (lift y)) (hLiftMD.mdifferentiableAt (by simp))] at hD
  have hArc := arclength_inverse_deriv_inj K c (arclength_target_mem K c hy)
  have hLInj : Function.Injective (mfderiv spatialModel sourceModel lift y) := by
    intro u v huv
    apply hArc
    let L := mfderiv spatialModel sourceModel (fun z : Spatial => e.symm z) y
    let J := tangentSpaceCast sourceModel (e.symm y) ((inc ∘ lift) y)
    apply J.injective
    change (J.toContinuousLinearMap.comp L) u = (J.toContinuousLinearMap.comp L) v
    rw [← hD]
    exact congrArg (mfderiv sourceModel sourceModel inc (lift y)) huv
  have hRadius : ‖(lift y).1.2‖ ≤ innerRadius K := by
    change ‖(inc (lift y)).2‖ ≤ innerRadius K
    rw [hLift hy]
    exact (arclength_native_source K c hR hy).2
  have hNativeMD := nativeTubeCoveredParam_contMDiff K n
  have hNativeGerm : nativeTubeCoveredParam K n ∘ lift =ᶠ[𝓝 y] arclengthParam K n b c := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    change nativeTubeCoveredParam K n (lift z) = regularCoveredParam K n b (e.symm z)
    rw [← hLift hz]
    exact (regularCoveredParam_apply K n b (lift z)).symm
  have hMD : ContMDiffAt spatialModel (𝓡 3) ∞ (arclengthParam K n b c) y :=
    (hNativeMD.contMDiffAt.comp y hLiftMD).congr_of_eventuallyEq hNativeGerm.symm
  have he := hNativeGerm.mfderiv_eq (I := spatialModel) (I' := (𝓡 3))
  rw [mfderiv_comp y (hNativeMD.mdifferentiable (by simp) (lift y))
    (hLiftMD.mdifferentiableAt (by simp))] at he
  refine ⟨hMD, ?_⟩
  have hComp := (native_covered_deriv_inj K hn (lift y) hRadius).comp hLInj
  intro u v huv
  apply hComp
  change ((mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) (lift y)).comp
    (mfderiv spatialModel sourceModel lift y)) u = _ 
  change _ = ((mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) (lift y)).comp
    (mfderiv spatialModel sourceModel lift y)) v
  rw [he]
  exact congrArg (tangentSpaceCast (𝓡 3) (arclengthParam K n b c y)
    ((nativeTubeCoveredParam K n ∘ lift) y)) huv

private theorem charted_arclength_derivative (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (b : Complement K) (c : Circle) {R : ℝ} (hR : R ≤ innerRadius K)
    {y : Spatial} (hy : y ∈ puncturedArclength K c R)
    (a : Complement K) (ha : arclengthParam K n b c y ∈ (extChartAt (𝓡 3) a).source) :
    let f := fun z : Spatial => extChartAt (𝓡 3) a (arclengthParam K n b c z)
    ContDiffAt ℝ ∞ f y ∧ Function.Injective (fderiv ℝ f y) := by
  let old := extChartAt (𝓡 3) a
  let p := arclengthParam K n b c
  let f := (old : Complement K → Spatial) ∘ p
  obtain ⟨hP,hPD⟩ := arclength_param_derivative K hn b c hR hy
  have hC : ContMDiffAt (𝓡 3) spatialModel ∞ (old : Complement K → Spatial) (p y) :=
    contMDiffAt_extChartAt' (I := (𝓡 3)) (n := ∞) (x := a) (by
      rw [← extChartAt_source (I := (𝓡 3)) a]
      exact ha)
  have hF : ContMDiffAt spatialModel spatialModel ∞ f y := hC.comp y hP
  have hCI : Function.Injective (mfderiv (𝓡 3) spatialModel (old : Complement K → Spatial) (p y)) :=
    (isInvertible_mfderiv_extChartAt (I := (𝓡 3)) ha).injective
  have hD := mfderiv_comp y (hC.mdifferentiableAt (by simp)) (hP.mdifferentiableAt (by simp))
  change mfderiv spatialModel spatialModel f y = _ at hD
  rw [mfderiv_eq_fderiv] at hD
  change ContDiffAt ℝ ∞ f y ∧ Function.Injective (fderiv ℝ f y)
  let src : TangentSpace spatialModel y ≃L[ℝ] Spatial := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  let dst : TangentSpace spatialModel (f y) ≃L[ℝ] Spatial := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
  let comp := (mfderiv (𝓡 3) spatialModel (old : Complement K → Spatial) (p y)).comp
    (mfderiv spatialModel (𝓡 3) p y)
  have hInj : Function.Injective comp := hCI.comp hPD
  have hVal (w : Spatial) : comp (src.symm w) = dst.symm (fderiv ℝ f y w) := by
    have he := congrArg (fun L : TangentSpace spatialModel y →L[ℝ] TangentSpace spatialModel (f y) =>
      L (src.symm w)) hD.symm
    change comp (src.symm w) = dst.symm (fderiv ℝ f y (src (src.symm w))) at he
    rw [src.apply_symm_apply] at he
    exact he
  refine ⟨hF.contDiffAt,?_⟩
  intro u v huv
  apply src.symm.injective
  apply hInj
  exact (hVal u).trans ((congrArg dst.symm huv).trans (hVal v).symm)

run_cmd recordBoundary "SAME_ARCLENGTH_PARAMETER_AND_TRUE_ORIGINAL_EXTCHART_DIFFERENTIAL"


private theorem literal_smooth_inverse_branch (f : Spatial → Spatial) {U T : Set Spatial}
    (hU : IsOpen U) (hMap : MapsTo f U T)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ f x)
    (hD : ∀ x ∈ U, Function.Injective (fderiv ℝ f x)) {y : Spatial} (hy : y ∈ U) :
    ∃ σ : OpenPartialHomeomorph Spatial Spatial,
      f y ∈ σ.source ∧ σ (f y) = y ∧ σ.source ⊆ T ∧ σ.target ⊆ U ∧
      ContDiffOn ℝ ∞ σ σ.source ∧ ContDiffOn ℝ ∞ σ.symm σ.target ∧
      (∀ v ∈ σ.target, f v = σ.symm v) := by
  let D (x : Spatial) (hx : x ∈ U) : Spatial ≃L[ℝ] Spatial :=
    (LinearMap.linearEquivOfInjective (fderiv ℝ f x).toLinearMap (hD x hx) rfl).toContinuousLinearEquiv
  have hDer (x : Spatial) (hx : x ∈ U) : HasFDerivAt f (D x hx : Spatial →L[ℝ] Spatial) x :=
    ((hF x hx).differentiableAt (by simp)).hasFDerivAt
  let τ := (hF y hy).toOpenPartialHomeomorph f (hDer y hy) (by simp)
  let t := τ.restr U
  have hT : (t : Spatial → Spatial) = f := rfl
  have hSrc : t.source ⊆ U := by
    change (τ.restr U).source ⊆ U
    rw [τ.restr_source' U hU]
    exact inter_subset_right
  have hyT : y ∈ t.source := by
    change y ∈ (τ.restr U).source
    rw [τ.restr_source' U hU]
    exact ⟨(hF y hy).mem_toOpenPartialHomeomorph_source (hDer y hy) (by simp),hy⟩
  have hTar : t.target ⊆ T := by
    intro z hz
    have hmem := hSrc (t.map_target hz)
    have he : f (t.symm z) = z := by rw [← hT]; exact t.right_inv hz
    exact he ▸ (hMap hmem)
  have hTC : ContDiffOn ℝ ∞ (t : Spatial → Spatial) t.source := by
    rw [hT]
    exact fun x hx => (hF x (hSrc hx)).contDiffWithinAt
  have hInvC : ContDiffOn ℝ ∞ (t.symm : Spatial → Spatial) t.target := by
    intro z hz
    have hx := hSrc (t.map_target hz)
    have htAt : ContDiffAt ℝ ∞ (t : Spatial → Spatial) (t.symm z) := by rw [hT]; exact hF _ hx
    have htD : HasFDerivAt (t : Spatial → Spatial)
        (D (t.symm z) hx : Spatial →L[ℝ] Spatial) (t.symm z) := by
      rw [hT]
      exact hDer _ hx
    exact (t.contDiffAt_symm hz htD htAt).contDiffWithinAt
  have hyMap : f y ∈ t.target := by rw [← hT]; exact t.map_source hyT
  have hyInv : t.symm (f y) = y := by rw [← hT]; exact t.left_inv hyT
  refine ⟨t.symm,hyMap,hyInv,hTar,hSrc,hInvC,hTC,?_⟩
  intro v _
  exact (congrFun hT v).symm

run_cmd recordBoundary "SMOOTH_LOCAL_INVERSE_OF_THE_LITERAL_EUCLIDEAN_MAP"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_actual_punctured_arclength_cover_has_the_local_inverse_in_each_original_chart : literalOriginalJudgment := by

  unfold literalOriginalJudgment
  intro K n hn b c R hR Ω p
  have hΩ : IsOpen Ω := punctured_arclength_open K c R
  refine ⟨hΩ,?_⟩
  intro y hy a old ha
  let U := Ω ∩ p ⁻¹' old.source
  let f (z : Spatial) := old (p z)
  have hOld : IsOpen old.source := isOpen_extChartAt_source (I := (𝓡 3)) a
  have hP : ContinuousOn p Ω := by
    intro x hx
    exact (arclength_param_derivative K hn b c hR hx).1.continuousAt.continuousWithinAt
  have hU : IsOpen U := hP.isOpen_inter_preimage hΩ hOld
  have hfMaps : MapsTo f U old.target := fun _ hz => old.map_source hz.2
  have hFAt (z : Spatial) (hz : z ∈ U) : ContDiffAt ℝ ∞ f z ∧ Function.Injective (fderiv ℝ f z) :=
    charted_arclength_derivative K hn b c hR hz.1 a hz.2
  obtain ⟨σ,hys,hyv,hs,ht,hsmooth,his,hσ⟩ :=
    literal_smooth_inverse_branch f hU hfMaps (fun z hz => (hFAt z hz).1)
      (fun z hz => (hFAt z hz).2) (show y ∈ U from ⟨hy,ha⟩)
  refine ⟨σ,hys,hyv,hs,ht.trans inter_subset_left,hsmooth,his,?_,?_⟩
  · intro z hz
    exact ⟨(ht hz).2,hσ z hz⟩
  · intro x hx
    have hz : σ x ∈ σ.target := σ.map_source hx
    have hOldmem : p (σ x) ∈ old.source := (ht hz).2
    have he : old (p (σ x)) = x := (hσ (σ x) hz).trans (σ.left_inv hx)
    exact (old.left_inv hOldmem).symm.trans (congrArg old.symm he)

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_actual_punctured_arclength_cover_has_the_local_inverse_in_each_original_chart

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndCoverHasItsActualLocalInverse
