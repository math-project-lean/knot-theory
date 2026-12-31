import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped InnerProductSpace _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanShellHasItsActualSmoothWeightedCoverJets

universe u

open _root_.Topology KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1454:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_4b1a949615be_B1454_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem det_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem inverse_entry_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

private abbrev axis (i : Fin 4) : X4 := EuclideanSpace.single i (1 : ℝ)

private def reference_cover_expression (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd)
    (zeroth : X4 → EndAd) (θ : X4 → Ad) (x : X4) : Ad :=
  -(∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
        fderiv ℝ (fun y => fderiv ℝ θ y (axis j)) x (axis i)) +
    (∑ i : Fin 4, lower i x (fderiv ℝ θ x (axis i))) + zeroth x (θ x)

private theorem reference_cover_expression_smooth {U : Set X4} (hU : IsOpen U)
    (gram : X4 → Mat4) (lower : Fin 4 → X4 → EndAd) (zeroth : X4 → EndAd) (θ : X4 → Ad)
    (hGram : ContDiffOn ℝ ∞ gram U) (hPos : ∀ x ∈ U, Matrix.PosDef (gram x))
    (hLower : ∀ i, ContDiffOn ℝ ∞ (lower i) U) (hZero : ContDiffOn ℝ ∞ zeroth U)
    (hθ : ContDiffOn ℝ ∞ θ U) :
    ContDiffOn ℝ ∞ (reference_cover_expression gram lower zeroth θ) U := by
  have hEntry (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gram x i j) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hGram i) j
  have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => (@Inv.inv Mat4 Matrix.inv (gram x)) i j) U := by
    apply inverse_entry_smooth hEntry
    intro x hx
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hPos x hx).isUnit)
  have hFirst (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ θ x (axis j)) U :=
    (hθ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hSecond (i j : Fin 4) :
      ContDiffOn ℝ ∞ (fun x => fderiv ℝ (fun y => fderiv ℝ θ y (axis j)) x (axis i)) U :=
    ((hFirst j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hPrincipal : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, ∑ j : Fin 4,
      ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
        fderiv ℝ (fun y => fderiv ℝ θ y (axis j)) x (axis i)) U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hInv i j).smul (hSecond i j)
  have hLinear : ContDiffOn ℝ ∞ (fun x => ∑ i : Fin 4, lower i x (fderiv ℝ θ x (axis i))) U :=
    ContDiffOn.sum fun i _ => (hLower i).clm_apply (hFirst i)
  exact (hPrincipal.neg.add hLinear).add (hZero.clm_apply hθ)

run_cmd recordBoundary "EXACT_INVERSE_GRAM_AND_SMOOTH_SIGNED_COVER_EXPRESSION"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_reference_cartan_column_has_its_literal_shell_and_all_local_weak_jets :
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
  S.EndWeightConditions (fun e : Bool => e = false) →
  let Adj := ASDAdjoint.AdjointModel;
  let AdjV := ASDAdjoint.Fiber S.bundle;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let AdjMap := Adj →L[ℝ] Adj;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let preferredAdj := fun a q : P =>
    ((trivializationAt Adj AdjV q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV a).symmL ℝ q);
  let fixedAdj := fun a q : P =>
    ((trivializationAt Adj AdjV a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt Adj AdjV q).symmL ℝ q);
  let preferredTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan a).symmL ℝ q);
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
    (∀ a : P,
      @Measurable P AdjMap (borel P) (borel AdjMap) (preferredAdj a) ∧
      @Measurable P AdjMap (borel P) (borel AdjMap) (fixedAdj a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (preferredTan a) ∧
      @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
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
      (∀ q ∉ region false, Δref cR q 0 = 0) ∧
      (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
        let q := ASDGeometry.endPoint G false z hz;
        Δref cR q 0 = (-deriv (deriv Real.smoothTransition) (z.2.val-2)) • ζ q 0) ∧
      MemLp (CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun q => (S.weight q)⁻¹) (Δref cR)) 2 S.measure ∧
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Ω => ASDAdjoint.coverPoint ν C.chart z;
        let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Ω, w z.val = S.weight (pc z)) →
          ∃ f : V → F,
            ContDiffOn ℝ ∞ f U ∧
            (∀ z : Ω, f z.val =
              e (C.fiberIsometry z (((S.weight (pc z))⁻¹) • Δref cR (pc z) 0))) ∧
            ∀ (x₀ : V) (R : ℝ), 0 < R → Metric.closedBall x₀ R ⊆ U →
              let B := Metric.ball x₀ R;
              let flat := (volume : Measure V).restrict B;
              let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
              let δ := fun (i : Fin 4) (h : V → F) x => fderiv ℝ h x (dir i);
              let iter := fun (word : List (Fin 4)) (h : V → F) => word.foldr δ h;
              ∃ jets : List (Fin 4) → Lp F 2 flat,
                (∀ word : List (Fin 4), (fun x : V => jets word x) =ᵐ[flat] iter word f) ∧
                (∀ (word : List (Fin 4)) (i : Fin 4) (v : V → F),
                  ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
                  (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂flat) =
                    -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂flat)) ∧
                ∀ (word : List (Fin 4)) (M : ℝ),
                  0 ≤ M → (∀ x ∈ B, ‖iter word f x‖ ≤ M) →
                  ‖jets word‖ ≤ (measureUnivNNReal flat : ℝ) ^ ((2 : ℝ)⁻¹) * M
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
  intro E g Dref ad hGeom hWeight Adj AdjV Tan AdjMap TanMap preferredAdj fixedAdj preferredTan fixedTan hFrames
    cyl em off region readTime hOpen hDisjoint hRegion hTimeRead ζ hζ hζPar χ cR Δref
  obtain ⟨cut,_,hCutSupport,hCutRead,hPhysical⟩ :=
    OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm.same_original_cartan_time_cutoff_has_its_actual_reference_laplacian_and_bounds
      S hGeom hWeight hFrames region readTime hOpen hDisjoint hRegion hTimeRead
  have hCutEq : cut = χ := by
    funext q
    change cut q = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,ht,hP⟩ := (hRegion false q).mp hq
      rw [ite_eq_left hq,← hP,hTimeRead false z hz ht]
      exact hCutRead z hz ht
    · rw [ite_eq_right hq]
      exact image_eq_zero_of_notMem_tsupport (fun hs => hq (hCutSupport hs))
  have hBasis (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    let v := CovariantSobolev.tangentFrame q i
    have hArg : (![v] : Fin 1 → TangentSpace (𝓡 4) q) = fun _ => v := by
      funext j
      have hj := Fin.eq_zero j
      subst j
      rfl
    change CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![v] = 0
    rw [hArg]
    exact (hζPar q hq).2 v
  obtain ⟨hCR,_,_,hOff,hShell,hLp⟩ := hPhysical ζ hζ hBasis (fun q hq => (hζPar q hq).1)
  have hSameCutTensor : (fun q : P => cut q • ζ q) = cR := by
    funext q
    change cut q • ζ q = χ q • ζ q
    rw [hCutEq]
  rw [hSameCutTensor] at hCR hOff hShell hLp
  refine ⟨hOff,hShell,hLp,?_⟩
  run_tac liftM (recordBoundary "SAME_PHYSICAL_CARTAN_CUTOFF_SHELL_AND_WEIGHTED_L2")
  have hWeightSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hWeight.1.1
  have hWeightNonzero (q : P) : S.weight q ≠ 0 := (hWeight.1.2.1 q).1.ne'
  have hInvWeight : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => (S.weight q)⁻¹) :=
    hWeightSmooth.inv₀ hWeightNonzero
  let T : ASDAdjoint.CovariantTensor E 0 := fun q => (S.weight q)⁻¹ • cR q
  have hT : CovariantSobolev.SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E S.adjoint (fun q => (S.weight q)⁻¹) hInvWeight 0 cR hCR
  have hRecover : (fun q : P => S.weight q • T q) = cR := by
    funext q
    change S.weight q • ((S.weight q)⁻¹ • cR q) = cR q
    rw [smul_smul,mul_inv_cancel₀ (hWeightNonzero q),one_smul]
  obtain ⟨_,_,_,_,_,hCutCover⟩ :=
    OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead.the_original_cutoff_cartan_and_its_weighted_normalization_lift_smoothly_on_the_same_cover
      S hGeom region readTime hOpen hDisjoint hRegion hTimeRead ζ hζ hζPar
  intro s C V U Ω pc F e w hw hwPos hwRead
  obtain ⟨cutCover,_,_,_,_,_,hNormalize⟩ := hCutCover s
  let θE : V → F := fun x => (w x)⁻¹ • cutCover x
  obtain ⟨hθE,hθERead⟩ := hNormalize w hw hwPos hwRead
  let θ : V → ad := e.symm ∘ θE
  have hBack : ContDiff ℝ ∞ (e.symm : F → ad) :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hθ : ContDiffOn ℝ ∞ θ U := hBack.comp_contDiffOn hθE
  have hθRead (z : Ω) : θ z.val = C.fiberIsometry z (T (pc z) 0) := by
    have hRead : θE z.val = e (C.fiberIsometry z (T (pc z) 0)) := hθERead z
    exact (congrArg (fun y : F => e.symm y) hRead).trans
      (LinearIsometryEquiv.symm_apply_apply e _)
  run_tac liftM (recordBoundary "SAME_INVERSE_WEIGHT_TENSOR_AND_NORMALIZED_COVER_VALUE")
  obtain ⟨gc,B,_,_,hGram,hPos,hLower,hZero,hFormula⟩ :=
    OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients.the_actual_normalized_reference_scalar_laplacian_has_its_same_full_cover_principal_and_lower_fields
      S hGeom hWeightSmooth s w hw hwPos hwRead
  let gram : V → Mat4 := fun x i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (axis j))
  let Γ (i j k : Fin 4) (x : V) : ℝ :=
    (originalCoverChristoffelLinear gc x (axis i) (axis j)).ofLp k
  let I := ContinuousLinearMap.id ℝ ad
  let Bφ (i : Fin 4) (x : V) : EndAd :=
    B x (axis i) + ((w x)⁻¹ * fderiv ℝ w x (axis i)) • I
  let lower (k : Fin 4) (x : V) : EndAd :=
    -∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      (((if j = k then Bφ i x else 0) + (if i = k then Bφ j x else 0)) - (Γ i j k x) • I)
  let zeroth (x : V) : EndAd :=
    -∑ i : Fin 4, ∑ j : Fin 4, ((@Inv.inv Mat4 Matrix.inv (gram x)) i j) •
      (fderiv ℝ (Bφ j) x (axis i) + (Bφ i x).comp (Bφ j x) -
        ∑ k : Fin 4, (Γ i j k x) • Bφ k x)
  let falg := reference_cover_expression gram lower zeroth θ
  let f : V → F := e ∘ falg
  have hU : IsOpen U := C.uniformizing_open
  have hFalg : ContDiffOn ℝ ∞ falg U :=
    reference_cover_expression_smooth hU gram lower zeroth θ hGram hPos hLower hZero hθ
  have hForward : ContDiff ℝ ∞ (e : ad → F) :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hf : ContDiffOn ℝ ∞ f U := hForward.comp_contDiffOn hFalg
  have hRead (z : Ω) : f z.val =
      e (C.fiberIsometry z ((S.weight (pc z))⁻¹ • Δref cR (pc z) 0)) := by
    have hh :
        C.fiberIsometry z ((S.weight (pc z))⁻¹ •
          Δref (fun q => S.weight q • T q) (pc z) 0) = falg z.val :=
      hFormula T θ hT hθ hθRead z
    rw [hRecover] at hh
    exact congrArg e hh.symm
  run_tac liftM (recordBoundary "ACTUAL_SIGNED_WEIGHTED_REFERENCE_FIELD_HAS_THE_LITERAL_PHYSICAL_READ")
  refine ⟨f,hf,hRead,?_⟩
  intro x₀ R hR hClosed
  exact OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets.every_smooth_field_on_the_original_full_cover_ball_has_its_own_ordered_L2_weak_jets
    (Module.finrank ℝ ad) U x₀ R hU hR hClosed f hf

run_cmd recordBoundary "SAME_REFERENCE_SHELL_AND_EVERY_LOCAL_ORDERED_WEAK_JET"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceCartanShellHasItsActualSmoothWeightedCoverJets
