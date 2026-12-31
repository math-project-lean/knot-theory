import KnotHolonomy.ProofExecution20261113.OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1285:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_06bf39450208_B1285_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem spatialDerivativeEquiv
    (sigma : OpenPartialHomeomorph (Model 3) (Model 3))
    (hSigma : ContDiffOn ℝ ∞ (fun w : Model 3 => sigma w) sigma.source)
    (hInv : ContDiffOn ℝ ∞ (fun w : Model 3 => sigma.symm w) sigma.target)
    {a : Model 3} (ha : a ∈ sigma.source) :
    ∃ L : Model 3 ≃L[ℝ] Model 3,
      HasFDerivAt (fun w : Model 3 => sigma w) (L : Model 3 →L[ℝ] Model 3) a := by
  let A := fderiv ℝ (fun w : Model 3 => sigma w) a
  let B := fderiv ℝ (fun w : Model 3 => sigma.symm w) (sigma a)
  have hA : HasFDerivAt (fun w : Model 3 => sigma w) A a :=
    ((hSigma.contDiffAt (sigma.open_source.mem_nhds ha)).differentiableAt
      (by simp)).hasFDerivAt
  have hB : HasFDerivAt (fun w : Model 3 => sigma.symm w) B (sigma a) :=
    ((hInv.contDiffAt (sigma.open_target.mem_nhds (sigma.map_source ha))).differentiableAt
      (by simp)).hasFDerivAt
  have hGerm : ((fun w : Model 3 => sigma.symm w) ∘ fun w => sigma w) =ᶠ[𝓝 a] id := by
    filter_upwards [sigma.open_source.mem_nhds ha] with w hw
    exact sigma.left_inv hw
  have hLeft : B.comp A = ContinuousLinearMap.id ℝ (Model 3) :=
    (hB.comp a hA).fderiv.symm.trans (hGerm.fderiv_eq.trans fderiv_id)
  have hInj : Injective A := by
    intro x y hxy
    have hAt (w : Model 3) : B (A w) = w :=
      congrArg (fun f : Model 3 →L[ℝ] Model 3 => f w) hLeft
    rw [← hAt x, ← hAt y, hxy]
  have hSurj : Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hInj
  let L := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hInj) (LinearMap.range_eq_top.mpr hSurj)
  exact ⟨L, by simpa only [L, ContinuousLinearEquiv.coe_ofBijective] using hA⟩

run_cmd recordBoundary "SPATIAL_DERIVATIVE_EQUIV"

private theorem smoothInverseOnOpen
    (f : Model 4 → Model 4) (D : Set (Model 4)) (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ f D) {z : Model 4} (hz : z ∈ D)
    (hRegular : ∀ x ∈ D, ∃ L : Model 4 ≃L[ℝ] Model 4,
      HasFDerivAt f (L : Model 4 →L[ℝ] Model 4) x) :
    ∃ h : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ h.source ∧ h.source ⊆ D ∧ (h : Model 4 → Model 4) = f ∧
      ContDiffOn ℝ ∞ (fun x : Model 4 => h x) h.source ∧
      ContDiffOn ℝ ∞ (fun y : Model 4 => h.symm y) h.target := by
  obtain ⟨L, hL⟩ := hRegular z hz
  have hzSmooth := hf.contDiffAt (hD.mem_nhds hz)
  have hOrder : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hzSmooth.toOpenPartialHomeomorph f hL hOrder
  let h := e.restrOpen D hD
  have hzSource : z ∈ h.source := ⟨hzSmooth.mem_toOpenPartialHomeomorph_source hL hOrder, hz⟩
  have hSub : h.source ⊆ D := inter_subset_right
  have hValue : (h : Model 4 → Model 4) = f := rfl
  have hForward : ContDiffOn ℝ ∞ (fun x : Model 4 => h x) h.source := by
    change ContDiffOn ℝ ∞ (h : Model 4 → Model 4) h.source
    rw [hValue]
    exact hf.mono hSub
  refine ⟨h, hzSource, hSub, hValue, hForward, ?_⟩
  intro y hy
  have hyD := hSub (h.map_target hy)
  obtain ⟨M, hM⟩ := hRegular (h.symm y) hyD
  exact (h.contDiffAt_symm hy hM (hf.contDiffAt (hD.mem_nhds hyD))).contDiffWithinAt

run_cmd recordBoundary "OPEN_RESTRICTION_SMOOTH_INVERSE"

private theorem timeFirstTransition
    (pack : (Model 3 × ℝ) ≃L[ℝ] Model 4)
    (hPack : ∀ v : Model 3 × ℝ,
      (pack v).ofLp 0 = v.2 ∧ ∀ j : Fin 3, (pack v).ofLp j.succ = v.1.ofLp j)
    (split : Model 4 → Model 3 × ℝ) (height : Model 4 → ℝ)
    (O : Set (Model 4)) (hO : IsOpen O) {z : Model 4} (hz : z ∈ O)
    (hSplit : ContDiffOn ℝ ∞ split O)
    (hBij : ∀ x ∈ O, Bijective (fderiv ℝ split x))
    (hHeight : ∀ x ∈ O, height x = (split x).2)
    (sigma : OpenPartialHomeomorph (Model 3) (Model 3))
    (hSigma : ContDiffOn ℝ ∞ (fun w : Model 3 => sigma w) sigma.source)
    (hInv : ContDiffOn ℝ ∞ (fun w : Model 3 => sigma.symm w) sigma.target)
    (hzSigma : (split z).1 ∈ sigma.source) :
    ∃ h : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ h.source ∧ h.source ⊆ O ∧
      (∀ x ∈ h.source, (split x).1 ∈ sigma.source) ∧
      ContDiffOn ℝ ∞ (fun x : Model 4 => h x) h.source ∧
      ContDiffOn ℝ ∞ (fun y : Model 4 => h.symm y) h.target ∧
      (∀ x ∈ h.source,
        (h x).ofLp 0 = (split x).2 ∧
        ∀ j : Fin 3, (h x).ofLp j.succ = (sigma (split x).1).ofLp j) ∧
      ∀ x ∈ h.source, ∀ v : Model 4,
        (fderiv ℝ (fun y : Model 4 => h y) x v).ofLp 0 = fderiv ℝ height x v ∧
        ∀ j : Fin 3, (fderiv ℝ (fun y : Model 4 => h y) x v).ofLp j.succ =
          (fderiv ℝ (fun y : Model 4 => sigma (split y).1) x v).ofLp j := by
  let D := O ∩ (fun x : Model 4 => (split x).1) ⁻¹' sigma.source
  have hD : IsOpen D := hSplit.continuousOn.fst.isOpen_inter_preimage hO sigma.open_source
  let spatial := fun x : Model 4 => sigma (split x).1
  let f := fun x : Model 4 => pack (spatial x, (split x).2)
  have hSplitD : ContDiffOn ℝ ∞ split D := hSplit.mono inter_subset_left
  have hSpatial : ContDiffOn ℝ ∞ spatial D :=
    hSigma.comp hSplitD.fst (fun _ hx => hx.2)
  have hf : ContDiffOn ℝ ∞ f D :=
    pack.toContinuousLinearMap.contDiff.comp_contDiffOn (hSpatial.prodMk hSplitD.snd)
  have hRegular (x : Model 4) (hx : x ∈ D) : ∃ L : Model 4 ≃L[ℝ] Model 4,
      HasFDerivAt f (L : Model 4 →L[ℝ] Model 4) x := by
    obtain ⟨M, hM⟩ := spatialDerivativeEquiv sigma hSigma hInv hx.2
    let A := fderiv ℝ split x
    have hA : HasFDerivAt split A x :=
      ((hSplit.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
    have hAij := hBij x hx.1
    let B := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hAij.1) (LinearMap.range_eq_top.mpr hAij.2)
    have hB : HasFDerivAt split (B : Model 4 →L[ℝ] Model 3 × ℝ) x := by
      simpa only [B, ContinuousLinearEquiv.coe_ofBijective] using hA
    let L := (B.trans (M.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).trans pack
    refine ⟨L, ?_⟩
    have hProduct := (hM.comp x hB.fst).prodMk hB.snd
    have hComposed := pack.toContinuousLinearMap.hasFDerivAt.comp x hProduct
    have hLinear : (L : Model 4 →L[ℝ] Model 4) =
        pack.toContinuousLinearMap.comp
          (((M : Model 3 →L[ℝ] Model 3).comp
            ((ContinuousLinearMap.fst ℝ (Model 3) ℝ).comp B.toContinuousLinearMap)).prod
              ((ContinuousLinearMap.snd ℝ (Model 3) ℝ).comp B.toContinuousLinearMap)) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hLinear]
    exact hComposed
  obtain ⟨h, hSource, hSub, hValue, hForward, hInverse⟩ :=
    smoothInverseOnOpen f D hD hf ⟨hz, hzSigma⟩ hRegular
  have hValues (x : Model 4) (hx : x ∈ h.source) :
      (h x).ofLp 0 = (split x).2 ∧
        ∀ j : Fin 3, (h x).ofLp j.succ = (spatial x).ofLp j := by
    change ((h : Model 4 → Model 4) x).ofLp 0 = (split x).2 ∧ _
    rw [hValue]
    exact hPack (spatial x, (split x).2)
  refine ⟨h, hSource, fun _ hx => (hSub hx).1, fun _ hx => (hSub hx).2,
    hForward, hInverse, hValues, ?_⟩
  intro x hx v
  have hN := h.open_source.mem_nhds hx
  have hhDx := ((hForward.contDiffAt hN).differentiableAt (by simp)).hasFDerivAt
  have hsDx := ((hSpatial.contDiffAt (hD.mem_nhds (hSub hx))).differentiableAt
    (by simp)).hasFDerivAt
  constructor
  · let proj : Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0
    have hEq : (proj ∘ fun y : Model 4 => h y) =ᶠ[𝓝 x] height := by
      filter_upwards [hN] with y hy
      exact (hValues y hy).1.trans (hHeight y (hSub hy).1).symm
    have hDeriv : proj.comp (fderiv ℝ (fun y : Model 4 => h y) x) = fderiv ℝ height x :=
      (proj.hasFDerivAt.comp x hhDx).fderiv.symm.trans hEq.fderiv_eq
    exact congrArg (fun A : Model 4 →L[ℝ] ℝ => A v) hDeriv
  · intro j
    let proj4 : Model 4 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) j.succ
    let proj3 : Model 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
    have hEq : (proj4 ∘ fun y : Model 4 => h y) =ᶠ[𝓝 x] proj3 ∘ spatial := by
      filter_upwards [hN] with y hy
      exact (hValues y hy).2 j
    have hDeriv :
        proj4.comp (fderiv ℝ (fun y : Model 4 => h y) x) =
        proj3.comp (fderiv ℝ spatial x) :=
      (proj4.hasFDerivAt.comp x hhDx).fderiv.symm.trans
        (hEq.fderiv_eq.trans (proj3.hasFDerivAt.comp x hsDx).fderiv)
    exact congrArg (fun A : Model 4 →L[ℝ] ℝ => A v) hDeriv

run_cmd recordBoundary "TIME_FIRST_TRANSITION_AND_DERIVATIVES"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_off_axis_end_chart_has_a_smooth_time_first_inverse :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (s : Completion.Surface disk),
  let G := S.completion;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let C := S.atlas.charts s;
  let V := Model 4;
  let W := Model 3;
  let Ω := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
  let F := ASDGeometry.uniformizingMap G ν C.chart;
  let height := actualCompletedHeight disk ∘ F;
  ∀ (e : Bool) (z : V), z ∈ Ω →
    let B := KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
    let em := ASDGeometry.openEndMap (d := disk) e;
    ∀ (p : B × Completion.PositiveTime), 1 < p.2.val →
      F z = em (p.1.val,p.2) →
      ∃ (O : Set V) (b : V → B) (t : V → Completion.PositiveTime) (a : B),
        let c := extChartAt (𝓡 3) a;
        let split := fun x : V => (c (b x),(t x).val);
        let ep := fun x : V => ((b x).val,t x);
        IsOpen O ∧ z ∈ O ∧ O ⊆ Ω ∧ b z = p.1 ∧ t z = p.2 ∧
        (∀ x ∈ O, 1 < (t x).val ∧ em (ep x) = F x ∧ b x ∈ c.source ∧ height x = (t x).val) ∧
        ContMDiffOn 𝓘(ℝ,V) (𝓡 3) ∞ b O ∧
        ContDiffOn ℝ ∞ split O ∧
        (∀ x ∈ O, Function.Bijective (fderiv ℝ split x)) ∧
        (∀ x ∈ O, ∀ v : V,
          let v₀ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v;
          let sb := mfderiv 𝓘(ℝ,V) (𝓡 3) b x v₀;
          let st := fderiv ℝ height x v;
          let u : TangentSpace Completion.ambientEndModel (ep x) :=
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : B → UnitS3) (b x) sb,st);
          (fderiv ℝ split x v).1 = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c (b x)))
            (mfderiv (𝓡 3) 𝓘(ℝ,W) c (b x) sb) ∧
          (fderiv ℝ split x v).2 = st ∧
          ∃ h : em (ep x) = F x,
            Eq.mp (congrArg (fun q : Completion.Ambient disk => TangentSpace (𝓡 4) q) h)
              (mfderiv Completion.ambientEndModel (𝓡 4) em (ep x) u) =
            ASDGeometry.uniformizingDerivative G ν C.chart x v₀) ∧
        (∀ (σ : OpenPartialHomeomorph W W),
          ContDiffOn ℝ ∞ (fun y : W => σ y) σ.source →
          ContDiffOn ℝ ∞ (fun y : W => σ.symm y) σ.target →
          c (b z) ∈ σ.source →
          ∃ h : OpenPartialHomeomorph V V,
            z ∈ h.source ∧ h.source ⊆ O ∧
            (∀ x ∈ h.source, c (b x) ∈ σ.source) ∧
            ContDiffOn ℝ ∞ (fun x : V => h x) h.source ∧
            ContDiffOn ℝ ∞ (fun y : V => h.symm y) h.target ∧
            (∀ x ∈ h.source,
              (h x).ofLp 0 = (t x).val ∧
              ∀ j : Fin 3, (h x).ofLp j.succ = (σ (c (b x))).ofLp j) ∧
            ∀ x ∈ h.source, ∀ v : V,
              (fderiv ℝ (fun y : V => h y) x v).ofLp 0 = fderiv ℝ height x v ∧
              ∀ j : Fin 3, (fderiv ℝ (fun y : V => h y) x v).ofLp j.succ =
                (fderiv ℝ (fun y : V => σ (c (b y))) x v).ofLp j) := by
  intro K disk ν omega S s G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro C V W Ω F height e z hz B em p hpt hp
  obtain ⟨O,b,t,a,hO,hzO,hOΩ,hbz,htz,hData,hb,hSplit,hBij,hD⟩ :=
    OriginalASDUniformizingEndHasTheActualOffAxisProductCoordinates.same_actual_off_axis_end_uses_the_literal_boundary_chart_and_outward_time
      S s e z hz p hpt hp
  refine ⟨O,b,t,a,?_⟩
  intro c split ep
  refine ⟨hO,hzO,hOΩ,hbz,htz,hData,hb,hSplit,hBij,hD,?_⟩
  run_tac liftM (recordBoundary "ORIGINAL_B1207_WITNESS_RETAINED")
  intro sigma hSigma hInv hzSigma
  obtain ⟨_,E,hCoor,_,_,_,_,_⟩ :=
    OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates.the_actual_arclength_time_product_is_the_same_ambient_weak_jet_chart.{0}
  let pack : (Model 3 × ℝ) ≃L[ℝ] Model 4 :=
    ((ContinuousLinearEquiv.prodComm ℝ (Model 3) ℝ).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Model 3)).symm).trans E.toContinuousLinearEquiv
  have hPack (v : Model 3 × ℝ) :
      (pack v).ofLp 0 = v.2 ∧ ∀ j : Fin 3, (pack v).ofLp j.succ = v.1.ofLp j :=
    hCoor (WithLp.toLp 2 (v.2,v.1))
  run_tac liftM (recordBoundary "ORIGINAL_B1267_COORDINATE_PACKING")
  exact timeFirstTransition pack hPack split height O hO hzO hSplit hBij
    (fun x hx => (hData x hx).2.2.2) sigma hSigma hInv hzSigma
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisEndHasItsActualSmoothTimeFirstChartTransition
