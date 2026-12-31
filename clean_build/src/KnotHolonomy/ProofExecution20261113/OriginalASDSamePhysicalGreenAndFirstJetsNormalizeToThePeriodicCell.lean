import KnotHolonomy.ProofExecution20261113.OriginalASDScalarChartsGiveActualNestedBodySupports
import KnotHolonomy.ProofExecution20261113.OriginalASDSecondOrderChartHasItsExactDensityGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDSameSpectralColorsSatisfyTheActualFlatEndAdjointLaw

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenAndFirstJetsNormalizeToThePeriodicCell

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1309:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_58230313f51e_B1309_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
let V := Model 4;
let Mat := Matrix (Fin 4) (Fin 4) ℝ;
let mi := fun A : Mat => @Inv.inv Mat Matrix.inv A;
let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
let vol := (volume : Measure V);
let box := {x : V | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
let Test := fun (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set V) (f : V → F) =>
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U;
∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F],
  ∀ (A : Type u) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (iso : F ≃ₗᵢ[ℝ] A),
    let D := fun {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (i : Fin 4) (f : V → B) x => fderiv ℝ f x (d i);
    let P := fun {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (g : V → Mat) (b : Fin 4 → V → B →L[ℝ] B) (c : V → B →L[ℝ] B) (f : V → B) x =>
      -(∑ i : Fin 4, ∑ j : Fin 4, mi (g x) i j • D i (D j f) x) +
        (∑ i : Fin 4, b i x (D i f x)) + c x (f x);
    ∀ (U : Set V) (x₀ : V), IsOpen U → x₀ ∈ U →
      ∀ (g : V → Mat) (b : Fin 4 → V → F →L[ℝ] F) (c : V → F →L[ℝ] F),
        ContDiffOn ℝ ∞ g U → (∀ x ∈ U, (g x).PosDef) →
        (∀ i, ContDiffOn ℝ ∞ (b i) U) → ContDiffOn ℝ ∞ c U →
        ∀ (deck : ℤ → V ≃ₗᵢ[ℝ] V), (∀ k, deck k x₀ = x₀) →
        ∀ eps : ℝ, 0 < eps → eps < 1/16 →
          let mu := vol.restrict U;
          let Qa := fun (v : V → F) x =>
            -(∑ j : Fin 4, ∑ i : Fin 4, D j (D i (fun y => mi (g y) i j • v y)) x) -
              (∑ i : Fin 4, D i (fun y => (b i y).adjoint (v y)) x) + (c x).adjoint (v x);
          ∃ L : V ≃L[ℝ] V,
            let coord := fun x : V => x₀ + L x;
            let back := fun x : V => L.symm (x-x₀);
            let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
            let Uhat := coord ⁻¹' U;
            let ghat : V → Mat := fun x i j =>
              ∑ k : Fin 4, ∑ l : Fin 4, (L (d i)).ofLp k * (g (coord x)) k l * (L (d j)).ofLp l;
            let bhat := fun (i : Fin 4) (x : V) => ∑ j : Fin 4, (L.symm (d j)).ofLp i •
              (iso.toContinuousLinearMap.comp ((b j (coord x)).comp iso.symm.toContinuousLinearMap));
            let chat := fun x : V => iso.toContinuousLinearMap.comp
              ((c (coord x)).comp iso.symm.toContinuousLinearMap);
            let Qhat := fun (v : V → A) x => iso (Qa (fun y => iso.symm (v (back y))) (coord x));
            IsOpen Uhat ∧ 0 ∈ Uhat ∧ ghat 0 = 1 ∧
            ContDiffOn ℝ ∞ ghat Uhat ∧ (∀ x ∈ Uhat, (ghat x).PosDef) ∧
            (∀ i, ContDiffOn ℝ ∞ (bhat i) Uhat) ∧ ContDiffOn ℝ ∞ chat Uhat ∧
            0 < jac ∧ Measure.map coord vol = ENNReal.ofReal jac⁻¹ • vol ∧
            (∀ (f : V → F), ContDiff ℝ ∞ f → ∀ x ∈ Uhat,
              P ghat bhat chat (fun y => iso (f (coord y))) x = iso (P g b c f (coord x))) ∧
            ∀ Vtarget : Set V, IsOpen Vtarget → 0 ∈ Vtarget →
            ∃ (Vsmall : Set V) (r R : ℝ) (χ η : V → ℝ),
              let Q := Metric.closedBall x₀ R;
              let K := back '' Q;
              let O := interior K;
              let mK := vol.restrict K;
              let mO := vol.restrict O;
              IsOpen Vsmall ∧ 0 ∈ Vsmall ∧ IsCompact (closure Vsmall) ∧
              closure Vsmall ⊆ (Uhat ∩ box) ∩ Vtarget ∧
              (∀ i j x, x ∈ Vsmall → |(if i = j then 1 else 0) - mi (ghat x) i j| ≤ eps) ∧
              0 < r ∧ r < R ∧ IsCompact Q ∧ Q ⊆ U ∧ Q ⊆ coord '' box ∧ K ⊆ Vsmall ∧
              (∀ k, MapsTo (deck k : V → V) Q Q) ∧
              ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
              (∀ x ∈ Metric.ball x₀ r, χ x = 1) ∧
              tsupport χ ⊆ interior {x | η x = 1} ∧
              tsupport χ ⊆ interior Q ∧ tsupport η ⊆ interior Q ∧
              (∀ k x, χ (deck k x) = χ x ∧ η (deck k x) = η x) ∧
              ContDiff ℝ ∞ (χ ∘ coord) ∧ HasCompactSupport (χ ∘ coord) ∧ tsupport (χ ∘ coord) ⊆ O ∧
              (∀ v : V → A, Test A O v → ContinuousOn (Qhat v) O) ∧
              (∀ f v : V → A, Test A O f → Test A O v →
                (∫ x : V, inner ℝ (P ghat bhat chat f x) (v x) ∂mO) =
                  ∫ x : V, inner ℝ (f x) (Qhat v x) ∂mO) ∧
              (∀ (u y : V → F) (du : Fin 4 → V → F), MemLp u 2 mu → MemLp y 2 mu →
                (∀ i, MemLp (du i) 2 mu) →
                (∀ v : V → F, Test F U v →
                  (∫ x : V, inner ℝ (u x) (Qa v x) ∂mu) =
                    ∫ x : V, inner ℝ (y x) (v x) ∂mu) →
                (∀ i (v : V → F), Test F U v →
                  (∫ x : V, inner ℝ (du i x) (v x) ∂mu) =
                    -(∫ x : V, inner ℝ (u x) (D i v x) ∂mu)) →
                let uh := fun x => iso (u (coord x));
                let yh := fun x => iso (y (coord x));
                let duh := fun (i : Fin 4) x =>
                  iso (∑ j : Fin 4, (L (d i)).ofLp j • du j (coord x));
                MemLp uh 2 mK ∧ MemLp yh 2 mK ∧ (∀ i, MemLp (duh i) 2 mK) ∧
                (∀ v : V → A, Test A O v →
                  (∫ x : V, inner ℝ (uh x) (Qhat v x) ∂mO) =
                    ∫ x : V, inner ℝ (yh x) (v x) ∂mO) ∧
                ∀ i (v : V → A), Test A O v →
                  (∫ x : V, inner ℝ (duh i x) (v x) ∂mO) =
                    -(∫ x : V, inner ℝ (uh x) (D i v x) ∂mO))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private def periodicBox : Set E4 :=
  {z | ∀ i : Fin 4, z.ofLp i ∈ Ioo (-Real.pi) Real.pi}

private theorem periodicBox_open : IsOpen periodicBox := by
  have hEq : periodicBox =
      ⋂ i : Fin 4, (fun z : E4 => z.ofLp i) ⁻¹' Ioo (-Real.pi) Real.pi := by
    ext z
    simp only [periodicBox, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private theorem zero_mem_periodicBox : (0 : E4) ∈ periodicBox := by
  intro i
  change (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi
  exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩

private def radialCut (center : E4) (r R : ℝ) (z : E4) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖z - center‖ ^ 2) / (R ^ 2 - r ^ 2))

private theorem radialCut_smooth (center : E4) (r R : ℝ) :
    ContDiff ℝ ∞ (radialCut center r R) := by
  have hSub : ContDiff ℝ ∞ (fun z : E4 => z - center) := contDiff_id.sub contDiff_const
  have hNorm : ContDiff ℝ ∞ (fun z : E4 => ‖z - center‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp hSub
  have hArg : ContDiff ℝ ∞ (fun z : E4 => (R ^ 2 - ‖z - center‖ ^ 2) / (R ^ 2 - r ^ 2)) :=
    (contDiff_const.sub hNorm).div_const _
  exact Real.smoothTransition.contDiff.comp hArg

private theorem radialCut_range (center z : E4) (r R : ℝ) :
    radialCut center r R z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem radial_den_pos {r R : ℝ} (hr : 0 ≤ r) (h : r < R) : 0 < R ^ 2 - r ^ 2 :=
  sub_pos.mpr ((sq_lt_sq₀ hr (hr.trans h.le)).2 h)

private theorem radialCut_one {center z : E4} {r R : ℝ} (hr : 0 ≤ r) (h : r < R)
    (hz : z ∈ Metric.closedBall center r) : radialCut center r R z = 1 := by
  have hd : ‖z - center‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hs := (sq_le_sq₀ (norm_nonneg (z - center)) hr).2 hd
  apply Real.smoothTransition.one_of_one_le
  apply (one_le_div (radial_den_pos hr h)).2
  linarith

private theorem radialCut_support (center : E4) {r R : ℝ} (hr : 0 ≤ r) (h : r < R) :
    tsupport (radialCut center r R) ⊆ Metric.closedBall center R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra habs
  have hd : R < ‖z - center‖ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, not_le] using habs
  have hs := (sq_le_sq₀ (hr.trans h.le) (norm_nonneg (z - center))).2 hd.le
  exact hz (Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (radial_den_pos hr h).le))

private theorem centered_norm (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (z : E4) : ‖D z - center‖ = ‖z - center‖ := by
  calc
    ‖D z - center‖ = ‖D z - D center‖ := congrArg (fun x : E4 => ‖D z - x‖) h.symm
    _ = ‖D (z - center)‖ := by rw [map_sub]
    _ = ‖z - center‖ := D.norm_map _

private theorem deck_closedBall (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (R : ℝ) : MapsTo (D : E4 → E4) (Metric.closedBall center R) (Metric.closedBall center R) := by
  intro z hz
  simpa only [Metric.mem_closedBall, dist_eq_norm, centered_norm D h z] using hz

private theorem radialCut_invariant (D : E4 ≃ₗᵢ[ℝ] E4) {center : E4} (h : D center = center)
    (r R : ℝ) (z : E4) : radialCut center r R (D z) = radialCut center r R z := by
  unfold radialCut
  rw [centered_norm D h]

private theorem nested_radial_cutoffs (center : E4) (R : ℝ) (hR : 0 < R)
    (D : ℤ → E4 ≃ₗᵢ[ℝ] E4) (hD : ∀ k, D k center = center) :
    ∃ (χ η : E4 → ℝ), ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η ∧
      (∀ z : E4, χ z ∈ Icc (0 : ℝ) 1 ∧ η z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Metric.ball center (R / 8), χ z = 1) ∧
      tsupport χ ⊆ interior {z | η z = 1} ∧
      tsupport η ⊆ interior (Metric.closedBall center R) ∧
      tsupport χ ⊆ interior (Metric.closedBall center R) ∧
      (∀ (k : ℤ) (z : E4), χ (D k z) = χ z ∧ η (D k z) = η z) := by
  let χ := radialCut center (R / 8) (R / 4)
  let η := radialCut center (R / 2) (3 * R / 4)
  have hχr : (0 : ℝ) ≤ R / 8 := by positivity
  have hηr : (0 : ℝ) ≤ R / 2 := by positivity
  have hχR : R / 8 < R / 4 := by linarith
  have hηR : R / 2 < 3 * R / 4 := by linarith
  have hχSupp : tsupport χ ⊆ Metric.closedBall center (R / 4) := radialCut_support center hχr hχR
  have hηSupp : tsupport η ⊆ Metric.closedBall center (3 * R / 4) := radialCut_support center hηr hηR
  have hPlateau : Metric.ball center (R / 2) ⊆ interior {z | η z = 1} := by
    apply interior_maximal _ Metric.isOpen_ball
    intro z hz
    exact radialCut_one hηr hηR (Metric.ball_subset_closedBall hz)
  have hQ : Metric.ball center R ⊆ interior (Metric.closedBall center R) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  refine ⟨χ, η, radialCut_smooth _ _ _, radialCut_smooth _ _ _,
    (fun z => ⟨radialCut_range center z _ _, radialCut_range center z _ _⟩),
    (fun _ hz => radialCut_one hχr hχR (Metric.ball_subset_closedBall hz)), ?_, ?_, ?_, ?_⟩
  · exact hχSupp.trans ((Metric.closedBall_subset_ball (by linarith : R / 4 < R / 2)).trans hPlateau)
  · exact hηSupp.trans ((Metric.closedBall_subset_ball (by linarith : 3 * R / 4 < R)).trans hQ)
  · exact hχSupp.trans ((Metric.closedBall_subset_ball (by linarith : R / 4 < R)).trans hQ)
  · exact fun k z => ⟨radialCut_invariant (D k) (hD k) _ _ z, radialCut_invariant (D k) (hD k) _ _ z⟩


run_cmd recordBoundary "EXACT_NESTED_RADIAL_CUTOFFS"

private abbrev dir (i : Fin 4) : E4 := EuclideanSpace.single i 1

private theorem sum_basis (v : E4) : (∑ i, v.ofLp i • dir i) = v := by
  simpa only [dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private def chartHomeomorph (x0 : E4) (L : E4 ≃L[ℝ] E4) : E4 ≃ₜ E4 where
  toFun := fun y => x0 + L y
  invFun := fun x => L.symm (x - x0)
  left_inv := fun y => by simp
  right_inv := fun x => by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    abel
  continuous_toFun := continuous_const.add L.continuous
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

section Tests

variable {C : Type u} [NormedAddCommGroup C] [InnerProductSpace ℝ C]

private abbrev CellTest (U : Set E4) (v : E4 → C) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

private theorem test_comp {U : Set E4} {v : E4 → C} (hv : CellTest U v)
    (e : E4 ≃ₜ E4) (he : ContDiff ℝ ∞ (e : E4 → E4)) :
    CellTest (e ⁻¹' U) (v ∘ e) := by
  have hs := tsupport_comp_eq_preimage v e
  refine ⟨hv.1.comp he, ?_, ?_⟩
  · change IsCompact (tsupport (v ∘ e))
    rw [hs]
    exact e.isCompact_preimage.mpr hv.2.1
  · rw [hs]
    exact preimage_mono hv.2.2

private theorem pull_integral (e : E4 ≃ₜ E4) (m n : Measure E4) (s : ℝ) (hs : 0 ≤ s)
    (h : Measure.map e m = ENNReal.ofReal s • n) (f : E4 → ℝ) :
    (∫ y, f (e y) ∂m) = s * ∫ x, f x ∂n := by
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  rw [← hEmb.integral_map f, h, integral_smul_measure,
    ENNReal.toReal_ofReal hs, smul_eq_mul]

omit [InnerProductSpace ℝ C] in
private theorem pull_memLp (e : E4 ≃ₜ E4) (m n : Measure E4) (s : ℝ) (hs : 0 < s)
    (h : Measure.map e m = ENNReal.ofReal s • n) (f : E4 → C) :
    MemLp f 2 n ↔ MemLp (f ∘ e) 2 m := by
  have hEmb : MeasurableEmbedding (e : E4 → E4) := e.toMeasurableEquiv.measurableEmbedding
  rw [← hEmb.memLp_map_measure_iff, h]
  constructor
  · exact fun hf => hf.smul_measure ENNReal.ofReal_ne_top
  · intro hf
    have hne := (ENNReal.ofReal_pos.mpr hs).ne'
    have hz := hf.smul_measure (c := (ENNReal.ofReal s)⁻¹) (ENNReal.inv_ne_top.mpr hne)
    rwa [smul_smul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] at hz


private def jetValue (du : Fin 4 → E4 → C) (w x : E4) : C :=
  ∑ i, w.ofLp i • du i x

private theorem inner_integrable {m : Measure E4} {f v : E4 → C}
    (hf : MemLp f 2 m) (hv : MemLp v 2 m) :
    Integrable (fun x => inner ℝ (f x) (v x)) m := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hv.toLp v)).congr
  filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem direction_weak {m : Measure E4} [IsFiniteMeasureOnCompacts m]
    {u : E4 → C} {du : Fin 4 → E4 → C}
    (hu : MemLp u 2 m) (hd : ∀ i, MemLp (du i) 2 m)
    {v : E4 → C} (hv : ContDiff ℝ ∞ v) (hvk : HasCompactSupport v)
    (h : ∀ i : Fin 4, (∫ x, inner ℝ (du i x) (v x) ∂m) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ v x (dir i)) ∂m))
    (w : E4) :
    (∫ x, inner ℝ (jetValue du w x) (v x) ∂m) =
      -(∫ x, inner ℝ (u x) (fderiv ℝ v x w) ∂m) := by
  have hvLp : MemLp v 2 m := hv.continuous.memLp_of_hasCompactSupport hvk
  have hDerLp (i : Fin 4) : MemLp (fun x => fderiv ℝ v x (dir i)) 2 m :=
    (((hv.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hvk.fderiv_apply ℝ (dir i)))
  have hLeft i : Integrable (fun x => w.ofLp i * inner ℝ (du i x) (v x)) m :=
    (inner_integrable (hd i) hvLp).const_mul _
  have hRight i : Integrable (fun x => w.ofLp i * inner ℝ (u x) (fderiv ℝ v x (dir i))) m :=
    (inner_integrable hu (hDerLp i)).const_mul _
  have eLeft : (fun x => inner ℝ (jetValue du w x) (v x)) =
      fun x => ∑ i, w.ofLp i * inner ℝ (du i x) (v x) := by
    funext x
    simp only [jetValue, sum_inner, real_inner_smul_left]
  have eRight : (fun x => inner ℝ (u x) (fderiv ℝ v x w)) =
      fun x => ∑ i, w.ofLp i * inner ℝ (u x) (fderiv ℝ v x (dir i)) := by
    funext x
    conv_lhs => rw [← sum_basis w]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]
  rw [eLeft, eRight, integral_finsetSum _ (fun i _ => hLeft i),
    integral_finsetSum _ (fun i _ => hRight i)]
  simp_rw [integral_const_mul, h, mul_neg, Finset.sum_neg_distrib]

private theorem backward_deriv (x0 : E4) (L : E4 ≃L[ℝ] E4) {v : E4 → C}
    (hv : Differentiable ℝ v) (x w : E4) :
    fderiv ℝ (v ∘ (chartHomeomorph x0 L).symm) x w =
      fderiv ℝ v ((chartHomeomorph x0 L).symm x) (L.symm w) := by
  have hL : HasFDerivAt (chartHomeomorph x0 L).symm L.symm.toContinuousLinearMap x := by
    have hSub : HasFDerivAt (fun y : E4 => y - x0) (ContinuousLinearMap.id ℝ E4) x :=
      (hasFDerivAt_id x).sub_const x0
    change HasFDerivAt ((L.symm.toContinuousLinearMap : E4 → E4) ∘ fun y : E4 => y - x0) _ x
    simpa only [ContinuousLinearMap.comp_id] using L.symm.toContinuousLinearMap.hasFDerivAt.comp x hSub
  rw [((hv _).hasFDerivAt.comp x hL).fderiv]
  rfl

end Tests

run_cmd recordBoundary "ACTUAL_FORWARD_AND_INVERSE_DIRECTIONAL_JETS"


private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private theorem det_smooth {U : Set E4} {G : E4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem inverse_entry_smooth {U : Set E4} {G : E4 → Mat4}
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

private abbrev inverse4 (G : Mat4) := @Inv.inv Mat4 Matrix.inv G

private abbrev directionDeriv {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (dir i)

private abbrev primalOperator {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E4 → Mat4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) (x : E4) : F :=
  -(∑ i : Fin 4, ∑ j : Fin 4, inverse4 (g x) i j • directionDeriv i (directionDeriv j f) x) +
    (∑ i : Fin 4, b i x (directionDeriv i f x)) + c x (f x)

private abbrev flatAdjoint {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (g : E4 → Mat4) (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (v : E4 → F) (x : E4) : F :=
  -(∑ j : Fin 4, ∑ i : Fin 4,
    directionDeriv j (directionDeriv i (fun y => inverse4 (g y) i j • v y)) x) -
    (∑ i : Fin 4, directionDeriv i (fun y => (b i y).adjoint (v y)) x) + (c x).adjoint (v x)

private theorem flat_green_pairing {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {U : Set E4} (hU : IsOpen U) (g : E4 → Mat4)
    (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (hG : ContDiffOn ℝ ∞ g U) (hPos : ∀ x ∈ U, (g x).PosDef)
    (hB : ∀ i, ContDiffOn ℝ ∞ (b i) U) (hC : ContDiffOn ℝ ∞ c U) :
    ∀ f v : E4 → F, CellTest U f → CellTest U v →
      ContinuousOn (flatAdjoint g b c v) U ∧ tsupport (flatAdjoint g b c v) ⊆ tsupport v ∧
      (∫ x, inner ℝ (primalOperator g b c f x) (v x) ∂(volume : Measure E4).restrict U) =
        ∫ x, inner ℝ (f x) (flatAdjoint g b c v x) ∂(volume : Measure E4).restrict U := by
  have hEntry (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => g x i j) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j
  have hDet (x : E4) (hx : x ∈ U) : (g x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hPos x hx).isUnit)
  have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => inverse4 (g x) i j) U :=
    inverse_entry_smooth hEntry hDet i j
  intro f v hf hv
  obtain ⟨_,hAdj,_,hSupp,_,_,_,hEq⟩ :=
    OriginalASDSecondOrderChartHasItsExactDensityGreenPairing.the_second_order_green_pairing_is_the_exact_density_formal_adjoint
      F U hU (fun _ => 1) (fun i j x => inverse4 (g x) i j) b c
      contDiffOn_const (fun _ _ => zero_lt_one) hInv hB hC f v hf hv
  simp only [one_mul,one_smul,inv_one] at hAdj hSupp hEq
  exact ⟨hAdj,hSupp,hEq⟩

section Color

variable {F A : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ F] [FiniteDimensional ℝ A]

private def conjugateCLM (iso : F ≃ₗᵢ[ℝ] A) : (F →L[ℝ] F) →L[ℝ] (A →L[ℝ] A) :=
  ((ContinuousLinearMap.compL ℝ A F A) iso.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ A F F).flip iso.symm.toContinuousLinearMap)

private theorem conjugateCLM_apply (iso : F ≃ₗᵢ[ℝ] A) (B : F →L[ℝ] F) (x : A) :
    conjugateCLM iso B x = iso (B (iso.symm x)) := rfl

omit [FiniteDimensional ℝ A] in
private theorem iso_deriv (iso : F ≃ₗᵢ[ℝ] A) {f : E4 → F} {x : E4}
    (hf : DifferentiableAt ℝ f x) (v : E4) :
    fderiv ℝ (fun y => iso (f y)) x v = iso (fderiv ℝ f x v) :=
  congrArg (fun d : E4 →L[ℝ] A => d v)
    (iso.toContinuousLinearMap.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private theorem primal_conjugates (iso : F ≃ₗᵢ[ℝ] A) (g : E4 → Mat4)
    (b : Fin 4 → E4 → F →L[ℝ] F) (c : E4 → F →L[ℝ] F)
    (f : E4 → F) (hf : ContDiff ℝ ∞ f) (x : E4) :
    primalOperator g (fun i y => conjugateCLM iso (b i y))
      (fun y => conjugateCLM iso (c y)) (fun y => iso (f y)) x =
        iso (primalOperator g b c f x) := by
  have hD (i : Fin 4) (y : E4) :
      directionDeriv i (fun z => iso (f z)) y = iso (directionDeriv i f y) :=
    iso_deriv iso (hf.differentiable (by simp) y) (dir i)
  have hDD (i j : Fin 4) :
      directionDeriv i (directionDeriv j (fun y => iso (f y))) x =
        iso (directionDeriv i (directionDeriv j f) x) := by
    rw [show directionDeriv j (fun y => iso (f y)) =
      (fun z => iso (directionDeriv j f z)) from funext (hD j)]
    have hs : ContDiff ℝ ∞ (directionDeriv j f) :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact iso_deriv iso (hs.differentiable (by simp) x) (dir i)
  simp only [primalOperator, hDD, hD, conjugateCLM_apply, iso.symm_apply_apply,
    map_add,map_neg,map_sum,map_smul]

omit [FiniteDimensional ℝ F] in
private theorem test_color {U : Set E4} {v : E4 → A} (iso : F ≃ₗᵢ[ℝ] A)
    (hv : ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U) :
    ContDiff ℝ ∞ (fun x => iso.symm (v x)) ∧
      HasCompactSupport (fun x => iso.symm (v x)) ∧ tsupport (fun x => iso.symm (v x)) ⊆ U := by
  have hSupp : tsupport (fun x => iso.symm (v x)) = tsupport v := by
    apply congrArg closure
    ext x
    change iso.symm (v x) ≠ 0 ↔ v x ≠ 0
    exact not_congr iso.symm.toLinearEquiv.map_eq_zero_iff
  refine ⟨iso.symm.toContinuousLinearMap.contDiff.comp hv.1, ?_, ?_⟩
  · change IsCompact (tsupport (fun x => iso.symm (v x)))
    rw [hSupp]
    exact hv.2.1
  · rw [hSupp]
    exact hv.2.2

end Color

run_cmd recordBoundary "SAME_FLAT_GREEN_AND_REAL_FIBER_CONJUGATION"

private theorem region_integral {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [CompleteSpace A] (iso : F ≃ₗᵢ[ℝ] A) (coord : E4 ≃ₜ E4)
    {O T U : Set E4} (hTU : T ⊆ U) (s : ℝ) (hs : 0 ≤ s)
    (hMap : Measure.map coord ((volume : Measure E4).restrict O) =
      ENNReal.ofReal s • (volume : Measure E4).restrict T)
    (a b : E4 → F) (hSupport : tsupport a ⊆ T ∨ tsupport b ⊆ T) :
    (∫ x, inner ℝ (iso (a (coord x))) (iso (b (coord x))) ∂(volume : Measure E4).restrict O) =
      s * ∫ y, inner ℝ (a y) (b y) ∂(volume : Measure E4).restrict U := by
  let p (y : E4) := inner ℝ (a y) (b y)
  have hp (y : E4) (hy : y ∉ T) : p y = 0 := by
    rcases hSupport with ha | hb
    · exact (congrArg (fun a' : F => inner ℝ a' (b y))
        (image_eq_zero_of_notMem_tsupport (fun h => hy (ha h)))).trans (inner_zero_left _)
    · exact (congrArg (fun b' : F => inner ℝ (a y) b')
        (image_eq_zero_of_notMem_tsupport (fun h => hy (hb h)))).trans (inner_zero_right _)
  calc
    _ = ∫ x, p (coord x) ∂(volume : Measure E4).restrict O :=
      integral_congr_ae (Eventually.of_forall fun x => iso.inner_map_map (a (coord x)) (b (coord x)))
    _ = s * ∫ y, p y ∂(volume : Measure E4).restrict T :=
      pull_integral coord _ _ s hs hMap p
    _ = _ := congrArg (s * ·) ((setIntegral_eq_integral_of_forall_compl_eq_zero hp).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => hp y (fun h => hy (hTU h)))).symm)

run_cmd recordBoundary "EXACT_COMMON_JACOBIAN_ON_SUPPORTED_PAIRINGS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_physical_weak_data_normalize_affinely_with_the_literal_operator_and_first_jets : literalOriginalJudgment.{u} := by
  unfold literalOriginalJudgment
  intro V Mat mi d vol box Test F _ _ _ _ A _ _ _ _ iso D P U x₀ hU hx₀
  intro g b c hg hPos hb hc deck hDeck eps heps hEpsSmall mu Qa
  let b₀ (i : Fin 4) (x : V) := conjugateCLM iso (b i x)
  let c₀ (x : V) := conjugateCLM iso (c x)
  have hb₀ (i : Fin 4) : ContDiffOn ℝ ∞ (b₀ i) U :=
    (conjugateCLM iso).contDiff.comp_contDiffOn (hb i)
  have hc₀ : ContDiffOn ℝ ∞ c₀ U :=
    (conjugateCLM iso).contDiff.comp_contDiffOn hc
  obtain ⟨L,hOpen,hZero,hOne,hGhat,hPosHat,hBhat,hChat,hJac,hVol,hOp,_,hSmall⟩ :=
    OriginalASDScalarChartsGiveActualNestedBodySupports.same_normalized_body_chart_has_nested_physical_cutoffs_in_its_small_cell
      A U x₀ hU hx₀ g b₀ c₀ hg hPos hb₀ hc₀ deck hDeck eps heps hEpsSmall
  refine ⟨L,?_⟩
  intro coord back jac Uhat ghat bhat chat Qhat
  have hOne' : ghat 0 = 1 := hOne.trans (Matrix.ext fun i j => Matrix.one_apply.symm)
  have hPrimal (f : V → F) (hf : ContDiff ℝ ∞ f) (x : V) (hx : x ∈ Uhat) :
      P ghat bhat chat (fun y => iso (f (coord y))) x = iso (P g b c f (coord x)) := by
    have hfColor : ContDiff ℝ ∞ (fun y => iso (f y)) := iso.toContinuousLinearMap.contDiff.comp hf
    exact (hOp (fun y => iso (f y)) hfColor x hx).trans
      (primal_conjugates iso g b c f hf (coord x))
  refine ⟨hOpen,hZero,hOne',hGhat,hPosHat,hBhat,hChat,hJac,hVol,hPrimal,?_⟩
  run_tac liftM (recordBoundary "ONE_SAME_B1205_AFFINE_NORMALIZATION_AND_REAL_COLOR_OPERATOR")
  intro Vtarget hTarget hTarget0
  obtain ⟨Vold,hOld,hOld0,_,hOldSub,hSmallErr,_⟩ := hSmall
  let newRegion := Vold ∩ Vtarget
  have hRegionOpen : IsOpen newRegion := hOld.inter hTarget
  have hRegion0 : (0 : V) ∈ newRegion := ⟨hOld0,hTarget0⟩
  obtain ⟨s,hs,hBall⟩ := Metric.mem_nhds_iff.mp (hRegionOpen.mem_nhds hRegion0)
  let Vsmall := Metric.ball (0 : V) (s / 2)
  have hVopen : IsOpen Vsmall := Metric.isOpen_ball
  have hV0 : (0 : V) ∈ Vsmall := Metric.mem_ball_self (half_pos hs)
  have hVclosed : closure Vsmall ⊆ Metric.closedBall (0 : V) (s / 2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hVcompact : IsCompact (closure Vsmall) :=
    (isCompact_closedBall (0 : V) (s / 2)).of_isClosed_subset isClosed_closure hVclosed
  have hVnew : closure Vsmall ⊆ newRegion :=
    hVclosed.trans ((Metric.closedBall_subset_ball (half_lt_self hs)).trans hBall)
  have hVsub : closure Vsmall ⊆ (Uhat ∩ box) ∩ Vtarget :=
    fun x hx => ⟨hOldSub (subset_closure (hVnew hx).1),(hVnew hx).2⟩
  have hErr (i j : Fin 4) (x : V) (hx : x ∈ Vsmall) :
      |(if i = j then 1 else 0) - mi (ghat x) i j| ≤ eps :=
    hSmallErr i j x (hVnew (subset_closure hx)).1
  let E := chartHomeomorph x₀ L
  have hBC (x : V) : back (coord x) = x := E.symm_apply_apply x
  have hCB (x : V) : coord (back x) = x := E.apply_symm_apply x
  have hBack0 : back x₀ = 0 := by
    change L.symm (x₀ - x₀) = 0
    rw [sub_self,map_zero]
  let phys := U ∩ back ⁻¹' Vsmall
  have hPhysOpen : IsOpen phys := hU.inter (hVopen.preimage E.symm.continuous)
  have hxPhys : x₀ ∈ phys := ⟨hx₀, by change back x₀ ∈ Vsmall; rwa [hBack0]⟩
  obtain ⟨s₀,hs₀,hPhysBall⟩ := Metric.mem_nhds_iff.mp (hPhysOpen.mem_nhds hxPhys)
  let R := s₀ / 2
  have hR : 0 < R := half_pos hs₀
  obtain ⟨χ,η,hχ,hη,_,hχOne,hNested,hηQ,hχQ,hInv⟩ := nested_radial_cutoffs x₀ R hR deck hDeck
  refine ⟨Vsmall,R / 8,R,χ,η,?_⟩
  intro Q K O mK mO
  have hQphys : Q ⊆ phys := (Metric.closedBall_subset_ball (half_lt_self hs₀)).trans hPhysBall
  have hQU := hQphys.trans inter_subset_left
  have hKsmall : K ⊆ Vsmall := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hQphys hx).2
  have hQbox : Q ⊆ coord '' box := by
    intro x hx
    exact ⟨back x,(hVsub (subset_closure (hQphys hx).2)).1.2,hCB x⟩
  have hGenuineK : K = (E : V → V) ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change coord (back y) ∈ Q
      rwa [hCB]
    · intro hx
      exact ⟨coord x,hx,hBC x⟩
  have hGenuineO : O = (E : V → V) ⁻¹' interior Q :=
    (congrArg interior hGenuineK).trans (E.preimage_interior Q).symm
  have hCoordCD : ContDiff ℝ ∞ coord := contDiff_const.add L.toContinuousLinearMap.contDiff
  have hBackCD : ContDiff ℝ ∞ back :=
    L.symm.toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)
  have hχSupp : tsupport (χ ∘ coord) = (E : V → V) ⁻¹' tsupport χ :=
    tsupport_comp_eq_preimage χ E
  have hχK : HasCompactSupport (χ ∘ coord) := by
    change IsCompact (tsupport (χ ∘ coord))
    rw [hχSupp]
    exact E.isCompact_preimage.mpr
      ((isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport _) (hχQ.trans interior_subset))
  have hχO : tsupport (χ ∘ coord) ⊆ O := by
    rw [hχSupp,hGenuineO]
    exact preimage_mono hχQ
  run_tac liftM (recordBoundary "SUPPORTS_INSIDE_ACTUAL_VTARGET_ON_THE_SAME_AFFINE_CHART")
  let T := interior Q
  have hTU : T ⊆ U := interior_subset.trans hQU
  have hOmap : MapsTo coord O T := fun x hx => by
    change x ∈ (E : V → V) ⁻¹' T
    exact hGenuineO ▸ hx
  have hBackPre : back ⁻¹' O = T := by
    ext x
    change back x ∈ O ↔ x ∈ T
    rw [hGenuineO]
    change coord (back x) ∈ T ↔ x ∈ T
    rw [hCB]
  let pull (v : V → A) (x : V) : F := iso.symm (v (back x))
  have hPullT (v : V → A) (hv : Test A O v) : CellTest T (pull v) := by
    have ht : CellTest (back ⁻¹' O) (pull v) := test_comp (test_color iso hv) E.symm hBackCD
    rwa [hBackPre] at ht
  have hPullU (v : V → A) (hv : Test A O v) : CellTest U (pull v) :=
    ⟨(hPullT v hv).1,(hPullT v hv).2.1,(hPullT v hv).2.2.trans hTU⟩
  have hRebuild (v : V → A) (x : V) : iso (pull v (coord x)) = v x := by
    change iso (iso.symm (v (back (coord x)))) = _
    rw [hBC,iso.apply_symm_apply]
  have hGreen := flat_green_pairing hU g b c hg hPos hb hc
  have hZeroTest : CellTest U (0 : V → F) := by
    exact ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩
  have hScale : 0 < jac⁻¹ := inv_pos.mpr hJac
  have hEmb : MeasurableEmbedding coord := E.toMeasurableEquiv.measurableEmbedding
  have hVolCoord : Measure.map coord vol = ENNReal.ofReal (jac⁻¹) • vol := hVol
  have hPush (S : Set V) :
      Measure.map coord (vol.restrict (coord ⁻¹' S)) = ENNReal.ofReal (jac⁻¹) • vol.restrict S := by
    rw [← hEmb.restrict_map, hVolCoord, Measure.restrict_smul]
  have hPushO : Measure.map coord mO = ENNReal.ofReal (jac⁻¹) • vol.restrict T := by
    change Measure.map coord (vol.restrict O) = _
    rw [hGenuineO]
    exact hPush T
  have hPair := region_integral iso E hTU jac⁻¹ hScale.le hPushO
  refine ⟨hVopen,hV0,hVcompact,hVsub,hErr,by positivity,by linarith,
    isCompact_closedBall x₀ R,hQU,hQbox,hKsmall,(fun k => deck_closedBall (deck k) (hDeck k) R),
    hχ,hη,hχOne,hNested,hχQ,hηQ,hInv,hχ.comp hCoordCD,hχK,hχO,?_,?_,?_⟩
  · intro v hv
    have hAdj := (hGreen 0 (pull v) hZeroTest (hPullU v hv)).1
    exact iso.continuous.comp_continuousOn (hAdj.comp hCoordCD.continuous.continuousOn
      (fun x hx => hTU (hOmap hx)))
  · intro f v hf hv
    have hPrimalPull (x : V) (hx : x ∈ O) :
        P ghat bhat chat f x = iso (P g b c (pull f) (coord x)) := by
      have hp := hPrimal (pull f) (hPullU f hf).1 x (hTU (hOmap hx))
      rw [show (fun y => iso (pull f (coord y))) = f from funext (hRebuild f)] at hp
      exact hp
    have hEq := (hGreen (pull f) (pull v) (hPullU f hf) (hPullU v hv)).2.2
    calc
      _ = ∫ x, inner ℝ (iso (P g b c (pull f) (coord x))) (iso (pull v (coord x))) ∂mO := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := vol) isOpen_interior.measurableSet] with x hx
        change inner ℝ (P ghat bhat chat f x) (v x) = _
        rw [hPrimalPull x hx,hRebuild]
      _ = jac⁻¹ * ∫ y, inner ℝ (P g b c (pull f) y) (pull v y) ∂mu :=
        hPair _ _ (Or.inr (hPullT v hv).2.2)
      _ = jac⁻¹ * ∫ y, inner ℝ (pull f y) (Qa (pull v) y) ∂mu := congrArg (jac⁻¹ * ·) hEq
      _ = ∫ x, inner ℝ (iso (pull f (coord x))) (Qhat v x) ∂mO :=
        (hPair _ _ (Or.inl (hPullT f hf).2.2)).symm
      _ = _ := by simp only [hRebuild]
  · have hPushK : Measure.map coord mK = ENNReal.ofReal (jac⁻¹) • vol.restrict Q := by
      change Measure.map coord (vol.restrict K) = _
      rw [hGenuineK]
      exact hPush Q
    have hMem (f : V → F) (hf : MemLp f 2 mu) : MemLp (fun x => iso (f (coord x))) 2 mK :=
      iso.toContinuousLinearMap.comp_memLp'
        ((pull_memLp E mK (vol.restrict Q) jac⁻¹ hScale hPushK f).mp
          (hf.mono_measure (Measure.restrict_mono hQU le_rfl)))
    intro u y du hu hy hdu hWeak hJet uh yh duh
    have hJetLp (i : Fin 4) : MemLp (jetValue du (L (d i))) 2 mu := by
      change MemLp (fun x => ∑ j : Fin 4, (L (d i)).ofLp j • du j x) 2 mu
      exact memLp_finsetSum Finset.univ (fun j _ => (hdu j).const_smul ((L (d i)).ofLp j))
    refine ⟨hMem u hu,hMem y hy,(fun i => hMem _ (hJetLp i)),?_,?_⟩
    · intro v hv
      have hAdjSupport : tsupport (Qa (pull v)) ⊆ T :=
        (hGreen 0 (pull v) hZeroTest (hPullU v hv)).2.1.trans (hPullT v hv).2.2
      calc
        _ = jac⁻¹ * ∫ x, inner ℝ (u x) (Qa (pull v) x) ∂mu := hPair _ _ (Or.inr hAdjSupport)
        _ = jac⁻¹ * ∫ x, inner ℝ (y x) (pull v x) ∂mu :=
          congrArg (jac⁻¹ * ·) (hWeak _ (hPullU v hv))
        _ = ∫ x, inner ℝ (yh x) (iso (pull v (coord x))) ∂mO :=
          (hPair _ _ (Or.inr (hPullT v hv).2.2)).symm
        _ = _ := by simp only [hRebuild]
    · intro i v hv
      have hTest := hPullU v hv
      have hPhysical := direction_weak hu hdu hTest.1 hTest.2.1
        (fun j => hJet j (pull v) hTest) (L (d i))
      have hDiffSupp : tsupport (fun x => fderiv ℝ (pull v) x (L (d i))) ⊆ T :=
        (tsupport_fderiv_apply_subset ℝ (L (d i))).trans (hPullT v hv).2.2
      have hRead (x : V) : iso (fderiv ℝ (pull v) (coord x) (L (d i))) = D i v x := by
        let color := fun y : V => iso.symm (v y)
        have hColor : ContDiff ℝ ∞ color := iso.symm.toContinuousLinearMap.contDiff.comp hv.1
        have hD : fderiv ℝ (pull v) (coord x) (L (d i)) = fderiv ℝ color x (d i) := by
          change fderiv ℝ (color ∘ E.symm) (coord x) (L (d i)) = _
          rw [backward_deriv x₀ L (hColor.differentiable (by simp))]
          change fderiv ℝ color (back (coord x)) (L.symm (L (d i))) = _
          rw [hBC,L.symm_apply_apply]
        rw [hD]
        exact (congrArg iso (iso_deriv iso.symm (hv.1.differentiable (by simp) x) (d i))).trans
          (iso.apply_symm_apply (D i v x))
      calc
        _ = ∫ x, inner ℝ (duh i x) (iso (pull v (coord x))) ∂mO := by simp only [hRebuild]
        _ = jac⁻¹ * ∫ x, inner ℝ (jetValue du (L (d i)) x) (pull v x) ∂mu :=
          hPair (jetValue du (L (d i))) (pull v) (Or.inr (hPullT v hv).2.2)
        _ = -(jac⁻¹ * ∫ x, inner ℝ (u x) (fderiv ℝ (pull v) x (L (d i))) ∂mu) := by
          rw [hPhysical,mul_neg]
        _ = -(∫ x, inner ℝ (uh x) (iso (fderiv ℝ (pull v) (coord x) (L (d i)))) ∂mO) :=
          congrArg Neg.neg (hPair _ _ (Or.inr hDiffSupp)).symm
        _ = _ := by simp only [hRead]

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_physical_weak_data_normalize_affinely_with_the_literal_operator_and_first_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalGreenAndFirstJetsNormalizeToThePeriodicCell
