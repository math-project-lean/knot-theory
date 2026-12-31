import KnotHolonomy.ProofExecution20261113.OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart
import KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDTransportedReferenceEquationCrossesItsActualDeletedAxis
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls

noncomputable section
open Filter Set Manifold KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry Bundle KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm MeasureTheory Function KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped ContDiff Manifold _root_.Topology BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 26000000
open scoped InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.OriginalASDTransportedFullAxisReferencePairGivesItsSameH2OnTheAnchor

universe u


open scoped ENNReal

private abbrev E4 := Model 4
private abbrev A := ASDAdjoint.AdjointModel
private abbrev Color := EuclideanSpace ℝ (Fin (Module.finrank ℝ A))
private abbrev Fvol (W : Set E4) : Measure E4 := (volume : Measure E4).restrict W

private def boundary (stage : String) : IO Unit := do
  let line := s!"B1508:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let dir ← IO.Process.getCurrentDir
  if dir.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c8372be03d76_B1508_BOUNDARIES.log" .append fun f => do
      f.putStrLn line
      f.flush

run_cmd boundary "IMPORTS_READY"

private theorem flat_le_actual_density {W : Set E4} (hW : IsOpen W)
    {ρ : E4 → ℝ} {c : ℝ} (hc : 0 < c) (hFloor : ∀ x ∈ W, c ≤ ρ x) :
    Fvol W ≤ (ENNReal.ofReal c)⁻¹ •
      (Fvol W).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  let d := ENNReal.ofReal c
  have hd0 : d ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hdTop : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have h : d • Fvol W ≤ (Fvol W).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    rw [← withDensity_const d]
    apply withDensity_mono
    exact (ae_restrict_mem hW.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal (hFloor x hx)
  calc
    Fvol W = d⁻¹ • (d • Fvol W) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hd0 hdTop, one_smul]
    _ ≤ _ := by gcongr

private theorem read_on_fixed_flat_measure {μ ν : Measure E4} {c : ℝ≥0∞}
    (hc : c ≠ ⊤) (hMeasure : ν ≤ c • μ) (I : A ≃ₗᵢ[ℝ] Color) :
    ∃ D > (0 : ℝ), ∀ u : Lp A 2 μ, ∃ v : Lp Color 2 ν,
      ((fun x : E4 => v x) =ᵐ[ν] fun x => I (u x)) ∧ ‖v‖ ≤ D * ‖u‖ := by
  let α : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal
  have hα : α ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc
  let D := α.toReal + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro u
  let raw := fun x : E4 => u x
  let color := fun x : E4 => I (raw x)
  have hμ : MemLp raw 2 μ := Lp.memLp u
  have hν : MemLp raw 2 ν := hμ.of_measure_le_smul hc hMeasure
  have hcolor : MemLp color 2 ν :=
    I.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hν
  refine ⟨hcolor.toLp color, hcolor.coeFn_toLp, ?_⟩
  have he : eLpNorm color 2 ν = eLpNorm raw 2 ν :=
    eLpNorm_congr_norm_ae hcolor.aestronglyMeasurable hν.aestronglyMeasurable
      (ae_of_all _ fun x => I.norm_map (raw x))
  have hle : eLpNorm raw 2 ν ≤ α * eLpNorm raw 2 μ := by
    simpa only [α, smul_eq_mul] using
      (eLpNorm_le_of_measure_le_smul hMeasure (f := raw) (p := (2 : ℝ≥0∞)))
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hα hμ.eLpNorm_lt_top.ne) hle
  rw [Lp.norm_toLp,he]
  calc
    _ ≤ α.toReal * (eLpNorm raw 2 μ).toReal := by simpa only [ENNReal.toReal_mul] using hReal
    _ = α.toReal * ‖u‖ := by rw [Lp.norm_def]
    _ ≤ D * ‖u‖ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

private abbrev direction (i : Fin 4) : E4 := EuclideanSpace.single i 1
private abbrev diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E4 → F) (i : Fin 4) (x : E4) := fderiv ℝ v x (direction i)

private abbrev Test (W : Set E4) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E4 → F) := ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ W

private abbrev Weak (W : Set E4) (k : ℕ) (jet : List (Fin 4) → Lp Color 2 (Fvol W)) :=
  ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
    ∀ v : E4 → Color, Test W v →
      (∫ x : E4, inner ℝ (jet (i :: word) x) (v x) ∂(Fvol W)) =
        -(∫ x : E4, inner ℝ (jet word x) (diff v i x) ∂(Fvol W))

private def firstArray {W : Set E4} (u : Lp Color 2 (Fvol W)) (du : Fin 4 → Lp Color 2 (Fvol W)) :
    List (Fin 4) → Lp Color 2 (Fvol W)
  | [] => u
  | [i] => du i
  | _ :: _ :: _ => 0

private theorem first_array_is_same_weak_jet {W : Set E4} (I : A ≃ₗᵢ[ℝ] Color)
    (u : E4 → A) (du : Fin 4 → Lp A 2 (Fvol W))
    (u₀ : Lp Color 2 (Fvol W)) (du₀ : Fin 4 → Lp Color 2 (Fvol W))
    (hu : (fun x : E4 => u₀ x) =ᵐ[Fvol W] fun x => I (u x))
    (hdu : ∀ i : Fin 4, (fun x : E4 => du₀ i x) =ᵐ[Fvol W] fun x => I (du i x))
    (hWeak : ∀ (i : Fin 4) (v : E4 → A), Test W v →
      (∫ x : E4, inner ℝ (du i x) (v x) ∂(Fvol W)) =
        -(∫ x : E4, inner ℝ (u x) (diff v i x) ∂(Fvol W))) :
    Weak W 1 (firstArray u₀ du₀) := by
  intro word i hi v hv₀
  obtain ⟨hv,hcv,hsv⟩ := hv₀
  have hword : word = [] := List.length_eq_zero_iff.mp (by omega)
  subst word
  let L := I.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let vA := fun x : E4 => L (v x)
  have hSmooth : ContDiff ℝ ∞ vA := L.contDiff.comp hv
  have hSupp : tsupport vA ⊆ tsupport v := by
    refine closure_minimal ?_ (isClosed_tsupport v)
    intro x hx
    by_contra h
    exact hx (by dsimp [vA]; rw [image_eq_zero_of_notMem_tsupport h,map_zero])
  have hTest : Test W vA :=
    ⟨hSmooth,hcv.of_isClosed_subset (isClosed_tsupport vA) hSupp,hSupp.trans hsv⟩
  have hd (x : E4) : diff vA i x = I.symm (diff v i x) := by
    have h := (L.hasFDerivAt.comp x ((hv.differentiable (by simp)) x).hasFDerivAt).fderiv
    exact congrArg (fun D : E4 →L[ℝ] A => D (direction i)) h
  have hl : (fun x : E4 => inner ℝ (du₀ i x) (v x)) =ᵐ[Fvol W]
      fun x => inner ℝ (du i x) (vA x) := by
    filter_upwards [hdu i] with x hx
    rw [hx]
    simpa only [vA,L,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, I.apply_symm_apply] using
        I.inner_map_map (du i x) (I.symm (v x))
  have hr : (fun x : E4 => inner ℝ (u₀ x) (diff v i x)) =ᵐ[Fvol W]
      fun x => inner ℝ (u x) (diff vA i x) := by
    filter_upwards [hu] with x hx
    rw [hx,hd x]
    simpa only [I.apply_symm_apply] using I.inner_map_map (u x) (I.symm (diff v i x))
  change (∫ x : E4, inner ℝ (du₀ i x) (v x) ∂(Fvol W)) =
    -(∫ x : E4, inner ℝ (u₀ x) (diff v i x) ∂(Fvol W))
  rw [integral_congr_ae hl, integral_congr_ae hr]
  exact hWeak i vA hTest

run_cmd boundary "FLAT_DENSITY_AND_SAME_FIRST_ORDER_ARRAY"

private def originalJudgment : Prop :=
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
  0 < ν →
  let J := S.adjoint;
  let V := Model 4;
  let Mat := Matrix (Fin 4) (Fin 4) ℝ;
  let vol := (volume : Measure V);
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let AX : Set V := {x | ASDGeometry.normalProjection x = 0};
  let Diff := fun (v : V → ad) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
  let Test := fun (O : Set V) (v : V → ad) =>
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Δref := scalarNativeDeltaCore E J g S.reference.val.val Dref;
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
    let ρ := originalConeVolumeDensity ν (S.metricData.surfaceMetrics s);
    ∀ (W : Set V), IsOpen W → IsCompact (closure W) → closure W ⊆ U →
    ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
      (∀ z : Off, w z.val = S.weight (pc z)) →
    ∀ (gram : V → Mat) (lower : Fin 4 → V → ad →L[ℝ] ad) (zero : V → ad →L[ℝ] ad),
      ContDiffOn ℝ ∞ gram U → (∀ x ∈ U, (gram x).PosDef) →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      let ginv := fun x : V => @Inv.inv Mat Matrix.inv (gram x);
      let Pcover := fun (v : V → ad) (x : V) =>
        -(∑ i : Fin 4, ∑ j : Fin 4, (ginv x i j) •
          fderiv ℝ (fun y => Diff v j y) x (d i)) +
        (∑ i : Fin 4, lower i x (Diff v i x)) + zero x (v x);
      (∀ (a : Tensor) (v : V → ad), CovariantSobolev.SmoothTensor ad a → ContDiffOn ℝ ∞ v U →
        (∀ z : Off, v z.val = C.fiberIsometry z (a (pc z) 0)) →
        ∀ z : Off, Pcover v z.val =
          C.fiberIsometry z (((S.weight (pc z))⁻¹) • Δref (fun q => S.weight q • a q) (pc z) 0)) →
      let Qstar := fun (v : V → ad) (x : V) =>
        (w x)^2 • Pcover (fun y => ((w y)⁻¹)^2 • v y) x;
      let flat := vol.restrict W;
      let phys := flat.withDensity (fun x => ENNReal.ofReal (ρ x));
      let τ := fun x : V => ρ x * (w x)^2;
      let physShift := flat.withDensity (fun x => ENNReal.ofReal (τ x));
      let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
      let lith := (stdOrthonormalBasis ℝ ad).repr;
      let δ := fun (v : V → F) (i : Fin 4) (x : V) => fderiv ℝ v x (d i);
      let Weak := fun (B : Set V) (k : ℕ) (jet : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
        ∀ (word : List (Fin 4)) (i : Fin 4), word.length < k →
          ∀ v : V → F, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ B →
            (∫ x : V, inner ℝ (jet (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jet word x) (δ v i x) ∂(vol.restrict B));
      ∀ x₀ ∈ W,
        ∃ R η D : ℝ, 0 < R ∧ 0 < η ∧ η < 1 ∧ 0 < D ∧ Metric.closedBall x₀ R ⊆ W ∧
          let outer := Metric.ball x₀ R;
          let innerBall := Metric.ball x₀ (η * R);
          ∀ (u f : Lp ad 2 phys) (du : Fin 4 → Lp ad 2 flat),
            (∀ (i : Fin 4) (v : V → ad), Test (W \ AX) v →
              (∫ x : V, inner ℝ (du i x) (v x) ∂flat) =
                -(∫ x : V, inner ℝ (u x) (Diff v i x) ∂flat)) →
            (∀ v : V → ad, Test (W \ AX) v →
              (∫ x : V, inner ℝ (u x) (Qstar v x) ∂phys) =
                ∫ x : V, inner ℝ (f x) (v x) ∂phys) →
            ∃ uShift fShift : Lp ad 2 physShift,
              ((fun x : V => uShift x) =ᵐ[flat] fun x => u x) ∧
              ((fun x : V => fShift x) =ᵐ[flat] fun x => f x) ∧
              ‖uShift‖ ≤ D * ‖u‖ ∧ ‖fShift‖ ≤ D * ‖f‖ ∧
              (∀ v : V → ad, Test W v →
                (∫ x : V, inner ℝ (uShift x) (Pcover v x) ∂physShift) =
                  ∫ x : V, inner ℝ (fShift x) (v x) ∂physShift) ∧
              ∃ f₀ : Lp F 2 (vol.restrict outer),
                ((fun x : V => f₀ x) =ᵐ[vol.restrict outer] fun x => lith (f x)) ∧
                ‖f₀‖ ≤ D * ‖f‖ ∧
                ∃ jets : List (Fin 4) → Lp F 2 (vol.restrict innerBall),
                  Weak innerBall 2 jets ∧
                  ((fun x : V => jets [] x) =ᵐ[vol.restrict innerBall] fun x => lith (u x)) ∧
                  (∀ i : Fin 4, (fun x : V => jets [i] x) =ᵐ[vol.restrict innerBall]
                    fun x => lith (du i x)) ∧
                  ∀ word : List (Fin 4), word.length ≤ 2 →
                    ‖jets word‖ ≤ D * (‖u‖ + ‖f‖)


run_cmd boundary "EXACT_CONTRACT_TYPE"

set_option linter.style.haveILetI false in
theorem the_actual_transported_full_axis_pair_supplies_the_same_two_order_anchor_seed : originalJudgment.{u} := by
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
  intro E g Dref ad hGeom hν J V Mat vol d AX Diff TestV Tensor Δref s C U Off pc ρ
    W hW hC hCU w hw hwPos hwRead gram lower zero hg hp hl hz ginv Pcover hPcover
    Qstar flat phys τ physShift F lith δ WeakV x₀ hx₀
  have hWU : W ⊆ U := subset_closure.trans hCU
  have hAll :=
    OriginalASDTransportedReferenceEquationCrossesItsActualDeletedAxis.the_same_measured_reference_solution_and_source_supply_the_full_axis_weak_equation
      S hGeom hν s W hW hC hCU w hw hwPos hwRead gram lower zero hg hp hl hz hPcover
  have hτ : ContDiffOn ℝ ∞ τ U := hAll.1
  have hτPos : ∀ x ∈ U, 0 < τ x := hAll.2.1
  obtain ⟨Cs,hCs,hAllData⟩ := hAll.2.2
  obtain ⟨c,hc,hFloor⟩ :=
    original_cone_volume_density_compact_lower_bound hν (S.metricData.surfaceMetrics s) (closure W) hC
  have hDensity : flat ≤ (ENNReal.ofReal c)⁻¹ • phys :=
    flat_le_actual_density hW hc (fun x hx => hFloor x (subset_closure hx))
  have hcInv : (ENNReal.ofReal c)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.mpr hc).ne'
  obtain ⟨Cf,hCf,hRead⟩ := read_on_fixed_flat_measure hcInv hDensity lith
  have hLocal :=
    OriginalASDReferenceEquationReturnsTheSameOrderedJetsOnShrunkenPhysicalBalls.the_same_original_reference_pair_has_two_more_jet_orders_on_each_shrunken_physical_ball
      W x₀ hW hx₀ gram lower zero τ (hg.mono hWU) (fun x hx => hp x (hWU hx))
      (fun i => (hl i).mono hWU) (hz.mono hWU) (hτ.mono hWU) (fun x hx => hτPos x (hWU hx))
  obtain ⟨R,η,hR,hη,hη1,hInside,hRadii⟩ := hLocal
  obtain ⟨Dh,hDh,hH2⟩ := hRadii R hR le_rfl 0
  let O := Metric.ball x₀ R
  let B := Metric.ball x₀ (η*R)
  have hO : O ⊆ W := Metric.ball_subset_closedBall.trans hInside
  have hRad : η*R ≤ R := by nlinarith
  have hB : B ⊆ W := (Metric.ball_subset_ball hRad).trans hO
  obtain ⟨RO,hRO,hROread,_,_⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      (Module.finrank ℝ ad) W O hW Metric.isOpen_ball hO
  obtain ⟨RB,_,hRBread,_,hUnique⟩ :=
    OriginalASDOrderedWeakJetsRestrictUniquelyToTheSameSmallerChart.the_same_ordered_weak_jets_restrict_contractively_and_are_determined_by_the_same_zero_slot
      (Module.finrank ℝ ad) W B hW Metric.isOpen_ball hB
  let D := Cs + Cf + Dh * (Cs+Cf)
  have hD : 0 < D := by dsimp [D]; positivity
  have hsD : Cs ≤ D := by dsimp [D]; nlinarith
  have hfD : Cf ≤ D := by dsimp [D]; nlinarith
  have hhD : Dh * (Cs+Cf) ≤ D := by dsimp [D]; linarith
  refine ⟨R,η,D,hR,hη,hη1,hD,hInside,?_⟩
  run_tac liftM (boundary "FIXED_ANCHOR_RADII_AND_ACTUAL_DENSITY")
  intro outer innerBall u f du hu hf
  have hData := hAllData u f du hu hf
  have hFirst := hData.2.2.1
  obtain ⟨us,fs,huSame,hfSame,huNorm,hfNorm,hShift⟩ := hData.2.2.2.2.2
  run_tac liftM (boundary "SAME_SHIFTED_L2_PAIR_AND_FULL_AXIS_TESTS")
  obtain ⟨uW,huRead,_⟩ := hRead u
  obtain ⟨fW,hfRead,hfBound⟩ := hRead f
  have hOmeasure : Fvol O ≤ Fvol W := Measure.restrict_mono hO le_rfl
  have hBmeasure : Fvol B ≤ Fvol W := Measure.restrict_mono hB le_rfl
  let f₀ := RO fW
  have hf₀ : (fun x : E4 => f₀ x) =ᵐ[Fvol O] fun x => lith (f x) :=
    (hROread fW).trans (hOmeasure.absolutelyContinuous.ae_le hfRead)
  have hf₀Bound : ‖f₀‖ ≤ Cf * ‖f‖ := (hRO fW).trans hfBound
  let rhs : List (Fin 4) → Lp Color 2 (Fvol O)
    | [] => f₀
    | _ :: _ => 0
  have hRhs : (fun x : E4 => rhs [] x) =ᵐ[Fvol O] fun x => lith (fs x) := by
    refine hf₀.trans ?_
    have hfRestrict : (fun x : E4 => fs x) =ᵐ[Fvol O] fun x => f x :=
      hOmeasure.absolutelyContinuous.ae_le hfSame
    filter_upwards [hfRestrict] with x hx using congrArg lith hx.symm
  have hRhsWeak : Weak O 0 rhs := by
    intro word i hlen
    omega
  run_tac liftM (boundary "SAME_MEASURED_RECTILINEAR_SOURCE_ZERO")
  obtain ⟨jets,hjZero,hjWeak,hjBound⟩ :=
    hH2 us fs (fun v h1 h2 h3 => hShift v ⟨h1,h2,h3⟩) rhs hRhs hRhsWeak
  have huRestrict : (fun x : E4 => us x) =ᵐ[Fvol B] fun x => u x :=
    hBmeasure.absolutelyContinuous.ae_le huSame
  have hjU : (fun x : E4 => jets [] x) =ᵐ[Fvol B] fun x => lith (u x) := by
    filter_upwards [hjZero,huRestrict] with x hx hy using hx.trans (congrArg lith hy)
  let L := lith.toContinuousLinearEquiv.toContinuousLinearMap
  let duW := fun i : Fin 4 => L.compLpL 2 flat (du i)
  have hduRead (i : Fin 4) : (fun x : E4 => duW i x) =ᵐ[Fvol W] fun x => lith (du i x) :=
    L.coeFn_compLpL (du i)
  let j1 := firstArray uW duW
  have hj1 : Weak W 1 j1 := first_array_is_same_weak_jet lith u du uW duW huRead hduRead hFirst
  have hZeroEq : RB (j1 []) = jets [] := by
    apply Lp.ext
    exact ((hRBread uW).trans (hBmeasure.absolutelyContinuous.ae_le huRead)).trans hjU.symm
  have hFirstEq (i : Fin 4) : (fun x : E4 => jets [i] x) =ᵐ[Fvol B] fun x => lith (du i x) := by
    have he := hUnique 1 2 j1 jets hj1 hjWeak hZeroEq [i] (by simp) (by simp)
    rw [← he]
    exact (hRBread (duW i)).trans (hBmeasure.absolutelyContinuous.ae_le (hduRead i))
  run_tac liftM (boundary "SAME_FORCING_ZERO_AND_ORIGINAL_FOUR_FIRST_SLOTS")
  refine ⟨us,fs,huSame,hfSame,huNorm.trans (mul_le_mul_of_nonneg_right hsD (norm_nonneg _)),
    hfNorm.trans (mul_le_mul_of_nonneg_right hsD (norm_nonneg _)),hShift,
    f₀,hf₀,hf₀Bound.trans (mul_le_mul_of_nonneg_right hfD (norm_nonneg _)),
    jets,(fun word i hi v hv hcv hsv => hjWeak word i hi v ⟨hv,hcv,hsv⟩),hjU,hFirstEq,?_⟩
  intro word hwlen
  have hList : List.ofFn (fun i : Fin word.length => word[i.val]) = word := List.ofFn_getElem
  have hBound := hjBound word.length (fun i => word[i.val]) hwlen
  have hSum : (∑ j : Fin (0+1), ∑ i : Fin j.val → Fin 4, ‖rhs (List.ofFn i)‖) = ‖f₀‖ := by
    rw [Fintype.sum_eq_single (0 : Fin (0+1))]
    · change (∑ i : Fin 0 → Fin 4, ‖rhs (List.ofFn i)‖) = ‖f₀‖
      let z : Fin 0 → Fin 4 := Fin.elim0
      calc
        _ = ‖rhs (List.ofFn z)‖ :=
          Fintype.sum_eq_single z (fun i hi => (hi (Subsingleton.elim i z)).elim)
        _ = _ := rfl
    · intro j hj
      exact (hj (Fin.eq_zero j)).elim
  rw [hSum,hList] at hBound
  calc
    ‖jets word‖ ≤ Dh * (‖us‖ + ‖fs‖ + ‖f₀‖) := hBound
    _ ≤ Dh * ((Cs+Cf) * (‖u‖ + ‖f‖)) := by
      apply mul_le_mul_of_nonneg_left _ hDh.le
      calc
        _ ≤ Cs * ‖u‖ + Cs * ‖f‖ + Cf * ‖f‖ := add_le_add (add_le_add huNorm hfNorm) hf₀Bound
        _ ≤ (Cs+Cf) * (‖u‖+‖f‖) := by nlinarith [mul_nonneg hCf.le (norm_nonneg u)]
    _ = (Dh*(Cs+Cf)) * (‖u‖+‖f‖) := by ring
    _ ≤ D * (‖u‖+‖f‖) := mul_le_mul_of_nonneg_right hhD (by positivity)

run_cmd boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDTransportedFullAxisReferencePairGivesItsSameH2OnTheAnchor
