import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenAndFirstJetsNormalizeToThePeriodicCell
import KnotHolonomy.ProofExecution20261113.OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1322:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  let path ← IO.getEnv "B1322_AUTHOR_BOUNDARIES"
  let path := path.orElse fun _ =>
    if cwd.fileName == some "s" then some ".lake/build/log_bb8f57d3039f_B1322_BOUNDARIES.log" else none
  if let some path := path then
    IO.FS.withFile path .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private abbrev V4 := Model 4

private def openCell : Set V4 :=

  {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi}

private theorem openCell_open : IsOpen openCell := by
  have he : openCell = ⋂ i : Fin 4, (fun z : V4 => z.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [openCell, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem openCell_zero : (0 : V4) ∈ openCell := by
  intro i
  change (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

private theorem density_one {X : Type} [MeasurableSpace X] (m : Measure X) :
    m.withDensity (fun _ => ENNReal.ofReal (1 : ℝ)) = m := by
  simp only [ENNReal.ofReal_one, withDensity_const, one_smul]

private theorem pairing_congr_left {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (m : Measure V4) {f g : V4 → F} (h : f =ᵐ[m] g) (q : V4 → F) :
    (∫ x, inner ℝ (f x) (q x) ∂m) = ∫ x, inner ℝ (g x) (q x) ∂m :=
  integral_congr_ae (h.mono fun x hx => congrArg (fun z => inner ℝ z (q x)) hx)

private theorem inverse_read_ae {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} {g : B → A} {m : Measure A} {n : Measure B} {W : Set A} {c : ℝ≥0∞}
    (hEmb : MeasurableEmbedding f) (hMap : MeasurePreserving f (m.restrict W) (c • n))
    (hc : c ≠ 0) (hInv : LeftInverse g f) {p : A → Prop} (hp : ∀ᵐ x ∂m, p x) :
    ∀ᵐ y ∂n, p (g y) := by
  have hpW : ∀ᵐ x ∂m.restrict W, p (g (f x)) := by
    filter_upwards [ae_mono Measure.restrict_le_self hp] with x hx
    simpa only [hInv x] using hx
  have hBack := (hEmb.ae_map_iff (p := fun y => p (g y))).mpr hpW
  rwa [hMap.map_eq, Measure.ae_ennreal_smul_measure_eq hc] at hBack

run_cmd recordBoundary "ACTUAL_AFFINE_AND_INVERSE_MEASURE_HELPERS"

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 28000000 in
set_option synthInstance.maxHeartbeats 380000 in
theorem same_regular_physical_green_solution_returns_to_the_actual_localized_h2_domain :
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
  S.GeometryConditions →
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
  ∀ a : P,
    let V := Model 4;
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
    let W0 := EuclideanSpace ℝ I0;
    let bF := stdOrthonormalBasis ℝ ad;
    let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF;
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let mi := fun A : Mat => @Inv.inv Mat Matrix.inv A;
    let D := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let delta := fun (i : Fin 4) (u : V → W0) x => fderiv ℝ u x (D i);
    let vol := (volume : Measure V);
    ∀ (x₀ : V) (W : Set V), IsOpen W → x₀ ∈ W → W ⊆ U →
    ∀ (X : Submodule ℝ Jnative), (X : Set Jnative) = Xnative →
    ∀ (gLoc : V → Mat) (bLoc : Fin 4 → V → W0 →L[ℝ] W0) (cLoc : V → W0 →L[ℝ] W0),
      ContDiffOn ℝ ∞ gLoc W → (∀ x ∈ W, (gLoc x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (bLoc i) W) → ContDiffOn ℝ ∞ cLoc W →
      let mW := vol.restrict W;
      let LW := Lp W0 2 mW;
      let Test := fun (v : V → W0) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W;
      let Qflat := fun (v : V → W0) x =>
        -(∑ j : Fin 4, ∑ i : Fin 4, delta j (delta i (fun y => mi (gLoc y) i j • v y)) x) -
          (∑ i : Fin 4, delta i (fun y => (bLoc i y).adjoint (v y)) x) + (cLoc x).adjoint (v x);
      ∃ (r R : ℝ) (χ η : V → ℝ),
        let Q := Metric.closedBall x₀ R;
        let mQ := vol.restrict Q;
        let Pq := c.source ∩ c ⁻¹' Q;
        let LQ := Lp W0 2 mQ;
        let Z := LQ × ((Fin 4 → LQ) × (Fin 4 → Fin 4 → LQ));
        0 < r ∧ r < R ∧ IsCompact Q ∧ Q ⊆ W ∧
        ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
        (∀ x ∈ Metric.ball x₀ r, χ x = 1) ∧
        tsupport χ ⊆ interior {x | η x = 1} ∧
        tsupport χ ⊆ interior Q ∧ tsupport η ⊆ interior Q ∧
        ∃ (read : X →L[ℝ] Z) (Rloc : (LW × (LW × (Fin 4 → LW))) →L[ℝ] X),
          (∀ (s : Core) (x : X),
            x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 s →
            let f0 := read0 (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref
              s.val.val s.val.property.1 0);
            (fun z : V => (read x).1 z) =ᵐ[mQ] f0 ∧
            (∀ i : Fin 4, (fun z : V => (read x).2.1 i z) =ᵐ[mQ]
              (fun z => fderiv ℝ f0 z (D i))) ∧
            ∀ i j : Fin 4, (fun z : V => (read x).2.2 i j z) =ᵐ[mQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ f0 y (D j)) z (D i))) ∧
          (∀ (z : LW × (LW × (Fin 4 → LW))) (k : Fin 3),
            (fun p : P => (Rloc z).val k p) =ᵐ[μ.restrict Pqᶜ] fun _ => 0) ∧
          ∀ (u y : LW) (du : Fin 4 → LW),
            (∀ v, Test v →
              (∫ x : V, inner ℝ (u x) (Qflat v x) ∂mW) =
                ∫ x : V, inner ℝ (y x) (v x) ∂mW) →
            (∀ i v, Test v →
              (∫ x : V, inner ℝ (du i x) (v x) ∂mW) =
                -(∫ x : V, inner ℝ (u x) (delta i v x) ∂mW)) →
            (fun z : V => (read (Rloc (u,y,du))).1 z) =ᵐ[mQ]
              fun z => χ z • u z := by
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
  intro E J g Aref Dref ad μ hGeom Adj Tan AdjMap TanMap hAdj hTan a
  intro V c U I0 W0 bF read0 Core Xnative Jnative Mat mi D delta vol
  intro x₀ W hW hxW hWU X hX gLoc bLoc cLoc hg hPos hb hc
  intro mW LW Test Qflat
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let rColor := Fintype.card I0
  let Color := EuclideanSpace ℝ (Fin rColor)
  let iso : W0 ≃ₗᵢ[ℝ] Color :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I0)
  let ads : Color ≃ₗᵢ[ℝ] W0 := iso.symm
  let deck : ℤ → V ≃ₗᵢ[ℝ] V := fun _ => LinearIsometryEquiv.refl ℝ V
  have hDeck (k : ℤ) : deck k x₀ = x₀ := rfl
  let eps : ℝ := 1 / 32
  have heps : 0 < eps := by norm_num [eps]
  have hEpsSmall : eps < 1 / 16 := by norm_num [eps]
  obtain ⟨L,hUhat,h0,hNorm,hGhat,hGPos,hBhat,hChat,hJac,hVol,_,hSmall⟩ :=
    OriginalASDSamePhysicalGreenAndFirstJetsNormalizeToThePeriodicCell.the_same_physical_weak_data_normalize_affinely_with_the_literal_operator_and_first_jets
      W0 Color iso W x₀ hW hxW gLoc bLoc cLoc hg hPos hb hc deck hDeck eps heps hEpsSmall
  let coord (x : V) := x₀ + L x
  let back (x : V) := L.symm (x - x₀)
  let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|
  let Uhat := coord ⁻¹' W
  let ghat (x : V) : Mat := fun i j =>
    ∑ k : Fin 4, ∑ l : Fin 4, (L (D i)).ofLp k * gLoc (coord x) k l * (L (D j)).ofLp l
  let bhat (i : Fin 4) (x : V) : Color →L[ℝ] Color := ∑ j : Fin 4, (L.symm (D j)).ofLp i •
    (iso.toContinuousLinearMap.comp ((bLoc j (coord x)).comp ads.toContinuousLinearMap))
  let chat (x : V) : Color →L[ℝ] Color :=
    iso.toContinuousLinearMap.comp ((cLoc (coord x)).comp ads.toContinuousLinearMap)
  let Qhat (v : V → Color) (x : V) : Color :=
    iso (Qflat (fun y => ads (v (back y))) (coord x))
  let cellRegion := Uhat ∩ openCell
  have hRegion : IsOpen cellRegion := hUhat.inter openCell_open
  have hCenter : (0 : V) ∈ cellRegion := ⟨h0,openCell_zero⟩
  obtain ⟨Vnear,hVnear,hNear0,_,_,_,hSolveK⟩ :=
    OriginalASDNormalizedPhysicalWeakBodyHasItsActualLocalizedPeriodicH2Solution.same_actual_normalized_physical_weak_input_has_periodic_H2_value_and_forcing
      rColor cellRegion 0 hRegion hCenter inter_subset_right ghat bhat chat
      (hGhat.mono inter_subset_left) (fun x hx => hGPos x hx.1) hNorm
      (fun i => (hBhat i).mono inter_subset_left) (hChat.mono inter_subset_left) eps heps hEpsSmall
  obtain ⟨Vsmall,r,R,χ,η,_,_,_,hSmallSub,_,hr,hrR,hQcompact,hQW,hQboxOpen,hKsmall,_,
    hχ,hη,hχOne,hNested,hχQ,hηQ,_,hχNorm,hχK,hχO,hQcont,hGreen,hWeakNorm⟩ :=
    hSmall Vnear hVnear hNear0
  let Q := Metric.closedBall x₀ R
  let Kcell := back '' Q
  let O := interior Kcell
  let mK := vol.restrict Kcell
  let mO := vol.restrict O
  let mQ := vol.restrict Q
  let LQ := Lp W0 2 mQ
  let Local := LQ × ((Fin 4 → LQ) × (Fin 4 → Fin 4 → LQ))
  have hQMeas : MeasurableSet Q := hQcompact.isClosed.measurableSet
  have hKcompact : IsCompact Kcell :=
    hQcompact.image (L.symm.continuous.comp (continuous_id.sub continuous_const))
  have hKnear : Kcell ⊆ Vnear := hKsmall.trans (subset_closure.trans (hSmallSub.trans inter_subset_right))
  have hOopen : IsOpen O := isOpen_interior
  have hOsub : O ⊆ Kcell := interior_subset
  obtain ⟨_,_,_,_,_,_,aPer,bPer,cPer,_,_,_,_,_,_,_,hPphys,
    _Au,_Bu,_Bs,_Cu,_Cs,_hAu,_hAuRead,_hBuRead,_hBsRead,_hCuRead,_hCsRead,
    J0,D0,T0,hJ0,hD0,hT0,hSolveO⟩ := hSolveK Kcell hKcompact hKnear
  obtain ⟨ret,Mχ,_,_,Solve,hRet,hMχ,_,_,_,_,hSolve⟩ :=
    hSolveO O (χ ∘ coord) hOopen hOsub hχNorm hχK hχO
  obtain ⟨_,_,hBackPres,_,_,Transfer,_,_,_,_,_,_,hInput⟩ :=
    OriginalASDAffineH2InputUsesTheSameBoundedSixSlotTransfer.the_literal_affine_restriction_is_linear_on_the_same_six_actual_L2_inputs
      W0 Color iso x₀ L hJac hVol W Q hW.measurableSet hQMeas hQW
  run_tac liftM (recordBoundary "SAME_AFFINE_AND_PERIODIC_SOLVER")
  have hQU : Q ⊆ U := hQW.trans hWU
  let S₁ : ASDSetup.Raw.{u} disk ν omega := { S with weight := fun _ => 1 }
  have hGeom₁ : S₁.GeometryConditions :=
    ⟨hGeom.order_admissible,hGeom.metric,hGeom.volume,hGeom.ambient_smooth,
      hGeom.ambient_su2,hGeom.parallelReduction,hGeom.angular,hGeom.normalReference,
      hGeom.ends,hGeom.atlasReduction,hGeom.coverConnection⟩
  obtain ⟨read,hRead,_⟩ :=
    OriginalASDRegularPeriodicEntranceAndReturnGiveItsActualPhysicalCutoffSquare.the_same_regular_periodic_entrance_and_return_compose_to_the_literal_cutoff_square
      S₁ hGeom₁ contMDiff_const (fun _ => zero_lt_one) hAdj hTan a Q hQcompact hQU X hX
  obtain ⟨_,jetRead,RetNative,hJet0,_,_,hSmoothReturn,Rnative,hNativeComp,_,hNativeSupport⟩ :=
    OriginalASDRegularPeriodicH2ReturnsByItsSamePhysicalCutoff.the_same_regular_periodic_H2_solution_returns_through_its_actual_compact_cutoff
      S hGeom hAdj hTan a Q hQcompact hQU rColor ads x₀ L hJac hVol hQboxOpen
      η hη (hηQ.trans interior_subset) J0 D0 T0 hJ0 hD0 hT0
  obtain ⟨Ret,hRetNative,hExactRead,_⟩ :=
    OriginalASDRegularCompactJetReturnPreservesItsExactReadAndOperatorSupport.the_same_regular_compact_jet_return_is_read_exactly_and_preserves_target_support
      S hGeom a Q hQcompact hQU X hX read hRead RetNative hSmoothReturn
  let Rloc := Ret.comp (jetRead.comp (Solve.comp Transfer))
  refine ⟨r,R,χ,η,hr,hrR,hQcompact,hQW,hχ,hη,hχOne,hNested,hχQ,hηQ,
    read,Rloc,hRead,?_,?_⟩
  · intro z k
    let f := Solve (Transfer z)
    have hVal : (Rloc z).val = Rnative f := by
      change (Ret (jetRead f)).val = Rnative f
      rw [hRetNative, hNativeComp]
      rfl
    rw [hVal]
    exact hNativeSupport f k
  run_tac liftM (recordBoundary "EXACT_ORDINARY_NATIVE_RETURN")
  intro u y du hWeak hJet
  let tile := Transfer (u,y,du)
  let f := Solve tile
  let TestO (v : V → Color) : Prop := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O
  let mPhys := mO.withDensity (fun _ => ENNReal.ofReal (1 : ℝ))
  have hmPhys : mPhys = mO := density_one mO
  have hmOK : mO ≤ mK := Measure.restrict_mono hOsub le_rfl
  have hURaw := hWeakNorm (fun x => u x) (fun x => y x) (fun i x => du i x)
    (Lp.memLp u) (Lp.memLp y) (fun i => Lp.memLp (du i)) hWeak hJet
  have hReadU : (fun x : V => tile.1 x) =ᵐ[mO] (fun x => iso (u (coord x))) :=
    (hInput u y du).1.filter_mono (ae_mono hmOK)
  have hReadG : (fun x : V => tile.2.1 x) =ᵐ[mO] (fun x => iso (y (coord x))) :=
    (hInput u y du).2.1.filter_mono (ae_mono hmOK)
  have hReadD (i : Fin 4) : (fun x : V => tile.2.2 i x) =ᵐ[mO]
      (fun x => iso (∑ j : Fin 4, (L (D i)).ofLp j • du j (coord x))) :=
    ((hInput u y du).2.2 i).filter_mono (ae_mono hmOK)
  have hUP : MemLp (fun x : V => tile.1 x) 2 mPhys := by
    rw [hmPhys]
    exact (Lp.memLp tile.1).mono_measure hmOK
  have hGP : MemLp (fun x : V => tile.2.1 x) 2 mPhys := by
    rw [hmPhys]
    exact (Lp.memLp tile.2.1).mono_measure hmOK
  let df (i : Fin 4) (f : V → Color) (x : V) := fderiv ℝ f x (D i)
  let Pper (f : V → Color) (x : V) :=
    -(∑ i : Fin 4, df i (df i f) x) +
      (∑ i : Fin 4, ∑ j : Fin 4, aPer i j x • df i (df j f) x) +
      (∑ i : Fin 4, bPer i x (df i f x)) + cPer x (f x)
  let Phat (f : V → Color) (x : V) :=
    -(∑ i : Fin 4, ∑ j : Fin 4, mi (ghat x) i j • df i (df j f) x) +
      (∑ i : Fin 4, bhat i x (df i f x)) + chat x (f x)
  have hPrimalGreen (f v : V → Color) (hf : TestO f) (hv : TestO v) :
      (∫ x : V, inner ℝ (Pper f x) (v x) ∂mPhys) = ∫ x : V, inner ℝ (f x) (Qhat v x) ∂mPhys := by
    rw [hmPhys]
    have hPair : Pper f =ᵐ[mO] Phat f :=
      (ae_restrict_mem hOopen.measurableSet).mono fun x hx => hPphys f x (hOsub hx)
    exact (pairing_congr_left mO hPair v).trans (hGreen f v hf hv)
  have hWeakP (v : V → Color) (hv : TestO v) :
      (∫ x : V, inner ℝ (tile.1 x) (Qhat v x) ∂mPhys) = ∫ x, inner ℝ (tile.2.1 x) (v x) ∂mPhys := by
    rw [hmPhys]
    exact (pairing_congr_left mO hReadU (Qhat v)).trans
      ((hURaw.2.2.2.1 v hv).trans (pairing_congr_left mO hReadG v).symm)
  have hWeakD (i : Fin 4) (v : V → Color) (hv : TestO v) :
      (∫ x : V, inner ℝ (tile.2.2 i x) (v x) ∂mO) =
        -(∫ x : V, inner ℝ (tile.1 x) (fderiv ℝ v x (D i)) ∂mO) :=
    (pairing_congr_left mO (hReadD i) v).trans
      ((hURaw.2.2.2.2 i v hv).trans (congrArg Neg.neg
        (pairing_congr_left mO hReadU (fun x => fderiv ℝ v x (D i))).symm))
  have hSolved := hSolve (fun _ => (1 : ℝ)) contDiffOn_const (fun _ _ => zero_lt_one) Qhat
    hQcont hPrimalGreen tile.1 tile.2.1 tile.2.2 hUP hGP hWeakP hWeakD
  let Tor := UnitAddTorus (Fin 4)
  let muT := (volume : Measure Tor)
  let physRead (z : Tor) : V := WithLp.toLp 2
    ((2 * Real.pi) • (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1/2 : ℝ)) z).val)
  let tau (x : V) (i : Fin 4) : UnitAddCircle := (((back x).ofLp i / (2 * Real.pi) : ℝ) : UnitAddCircle)
  let mass := ((2 * Real.pi)^4)⁻¹ * jac⁻¹
  let boxHalf : Set V := {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi}
  have hQbox : Q ⊆ coord '' boxHalf :=
    hQboxOpen.trans (image_mono fun x hx i => ⟨(hx i).1,(hx i).2.le⟩)
  obtain ⟨hChart,hChartMap,hTauLeft,hTauRight,_⟩ :=
    OriginalASDScalarSameAffineHaarChartReadsAndReturnsItsPhysicalL2.the_same_affine_physical_Haar_chart_has_its_exact_measured_read_and_return
      Color x₀ L hJac hVol Q hQcompact hQbox
  have hMass : 0 < mass :=
    mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)) (inv_pos.mpr hJac)
  let Ktor := physRead ⁻¹' Kcell
  have hJvalue : (fun z : Tor => J0 f z) =ᵐ[muT]
      fun z => χ (coord (physRead z)) • Ktor.indicator (fun z => tile.1 (physRead z)) z := by
    filter_upwards [hMχ (ret tile.1),hRet tile.1] with z hz hRetz
    change J0 f z = _
    rw [show J0 f = Mχ (ret tile.1) from hSolved.1]
    exact hz.trans (congrArg (χ (coord (physRead z)) • ·) hRetz)
  have hInverse : LeftInverse tau (coord ∘ physRead) := hTauLeft
  have hHaarMeasure : MeasurePreserving (coord ∘ physRead)
      (muT.restrict ((coord ∘ physRead) ⁻¹' Q)) (ENNReal.ofReal mass • mQ) := hChartMap
  have hJT := inverse_read_ae (g := tau) hChart hHaarMeasure
    (ENNReal.ofReal_pos.mpr hMass).ne' hInverse hJvalue
  have hUT := hBackPres.quasiMeasurePreserving.ae ((hInput u y du).1)
  rw [Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJac)).ne'] at hUT
  have hCoordInj : Injective coord := fun a b hab => L.injective (add_left_cancel hab)
  have hCB (x : V) : coord (back x) = x := by
    change x₀ + L (L.symm (x - x₀)) = _
    rw [L.apply_symm_apply]
    abel
  have hRound (x : V) (hx : x ∈ Q) : physRead (tau x) = back x :=
    hCoordInj ((hTauRight x hx).trans (hCB x).symm)
  have hEtaChi (x : V) : η x * χ x = χ x := by
    by_cases hx : χ x = 0
    · simp only [hx,mul_zero]
    · have hPlateau : x ∈ interior {y : V | η y = 1} := hNested (subset_tsupport χ hx)
      have hEta : x ∈ {y : V | η y = 1} := interior_subset hPlateau
      change η x = 1 at hEta
      rw [hEta,one_mul]
  have hVal : (fun x : V => η x • ads (J0 f (tau x))) =ᵐ[mQ] fun x => χ x • u x := by
    filter_upwards [ae_restrict_mem hQMeas,hJT,hUT] with x hx hJx hUx
    have hKx : physRead (tau x) ∈ Kcell := (hRound x hx).symm ▸ mem_image_of_mem back hx
    have hJx' : J0 f (tau x) = χ x • tile.1 (back x) := by
      change J0 f (tau x) = χ (coord (physRead (tau x))) •
        Set.indicator Ktor (fun z => tile.1 (physRead z)) (tau x) at hJx
      rw [Set.indicator_of_mem (show tau x ∈ Ktor from hKx), hRound x hx, hCB] at hJx
      exact hJx
    have huBack : tile.1 (back x) = iso (u x) := by
      change tile.1 (back x) = iso (u (coord (back x))) at hUx
      rwa [hCB] at hUx
    rw [hJx',huBack,map_smul,iso.symm_apply_apply,smul_smul,hEtaChi]
  have hReadValue : read (Rloc (u,y,du)) = (jetRead f).val := hExactRead (jetRead f)
  rw [hReadValue]
  exact (hJet0 f).trans hVal

run_cmd recordBoundary "SAME_NATIVE_REGULAR_H2_RETURN_AND_GLOBAL_SUPPORT"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularGreenSolutionHasItsNativeLocalizedH2Return
