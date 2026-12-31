import KnotHolonomy.ProofExecution20261113.OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant
import KnotHolonomy.ProofExecution20261113.OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition
import KnotHolonomy.ProofExecution20261113.S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive
import KnotHolonomy.ProofExecution20261113.S4OriginalRoundVolumeInItsTwoOrientedFourBalls
import KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential
import KnotHolonomy.ProofExecution20261113.OriginalChernSimonsGaugeTransitionTransgression
import KnotHolonomy.ProofExecution20261113.OriginalChernIntegralIsItsOrientedClutchCubic

noncomputable section
open Set Manifold Bundle MeasureTheory KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise Interval
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionHasItsPhysicalClutchChernFormula

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B808:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5d28454fc7bf_B808_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B808" then
    IO.FS.withFile "B808_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open S4StereographicMetric Filter
open scoped _root_.Topology

private abbrev M := S4StereographicMetric.S4
private abbrev X := S4StereographicMetric.E4
private abbrev F := ASDSectors.SU2Model
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Frame (E : ASDSectors.NativeSU2Bundle.{u} M) := Fin 2 → (p : M) → E.Fiber p
private abbrev AForm := Fin 4 → X → Mat
private abbrev q (c : Bool) := S4StereographicMetric.sphereMap c
private abbrev b := S4StereographicMetric.basis
private abbrev disk := Metric.closedBall (0 : X) 1
private abbrev ball := Metric.ball (0 : X) 2
private abbrev overlap : Set X := {x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
private abbrev W (c : Bool) := q c '' ball
private abbrev phi (x : X) : X := (‖x‖ ^ 2 : ℝ)⁻¹ • S4StereographicMetric.reflection x

private abbrev SmoothFrame (E : ASDSectors.NativeSU2Bundle.{u} M) (V : Set M) (s : Frame E) :=
  ∀ i, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) V

private abbrev UnitaryFrame (E : ASDSectors.NativeSU2Bundle.{u} M) (V : Set M) (s : Frame E) :=
  ∀ p ∈ V, Orthonormal ℂ (fun i => s i p) ∧ E.determinant p (fun i => s i p) = 1 ∧
    ∀ v : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) v • s i p) = v

private abbrev Good (E : ASDSectors.NativeSU2Bundle.{u} M) (V : Set M) (s : Frame E) :=
  IsOpen V ∧ SmoothFrame E V s ∧ UnitaryFrame E V s

private abbrev ComplexLeibniz (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber) :=
  ∀ (f : M → ℂ) (s : (p : M) → E.Fiber p),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p)) →
    ∀ (p : M) (v : TangentSpace (𝓡 4) p),
      A (fun t => f t • s t) p v = f p • A s p v + mvfderiv (𝓡 4) f p v • s p

private abbrev Γ {E : ASDSectors.NativeSU2Bundle.{u} M}
    (A : CovariantDerivative (𝓡 4) F E.Fiber) (s : Frame E) (p : M) (v : TangentSpace (𝓡 4) p) : Mat :=
  Matrix.of (fun i j => inner ℂ (s i p) (A (s j) p v))

private abbrev readFrame {E : ASDSectors.NativeSU2Bundle.{u} M} (t s : Frame E) (p : M) : Mat :=
  Matrix.of (fun i j => inner ℂ (t i p) (s j p))

private abbrev chartForm {E : ASDSectors.NativeSU2Bundle.{u} M}
    (A : CovariantDerivative (𝓡 4) F E.Fiber) (s : Frame E) (c : Bool) : AForm :=
  fun i x => Γ A s (q c x) (nativeTangent c x (b i))

private abbrev SmoothEntries (U : Set M) (A : M → Mat) :=
  ∀ i j : Fin 2, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => A p i j) U

private abbrev entryDeriv (A : M → Mat) (p : M) (v : TangentSpace (𝓡 4) p) : Mat :=
  Matrix.of (fun i j => mvfderiv (𝓡 4) (fun t => A t i j) p v)

private abbrev cartan (A : AForm) (i j : Fin 4) (x : X) : Mat :=
  fderiv ℝ (A j) x (b i) - fderiv ℝ (A i) x (b j)

private abbrev curvature (A : AForm) (i j : Fin 4) (x : X) : Mat :=
  cartan A i j x + A i x * A j x - A j x * A i x

private abbrev cubic (A : AForm) (i j k : Fin 4) (x : X) : Mat :=
  A i x * A j x * A k x + A j x * A k x * A i x + A k x * A i x * A j x -
    A i x * A k x * A j x - A k x * A j x * A i x - A j x * A i x * A k x

private abbrev cs (A : AForm) (i j k : Fin 4) (x : X) : ℂ :=
  Matrix.trace (A i x * cartan A j k x + A j x * cartan A k i x + A k x * cartan A i j x +
    (2 / 3 : ℂ) • cubic A i j k x)

private abbrev dcs (A : AForm) (x : X) : ℂ :=
  fderiv ℝ (cs A 1 2 3) x (b 0) - fderiv ℝ (cs A 0 2 3) x (b 1) +
    fderiv ℝ (cs A 0 1 3) x (b 2) - fderiv ℝ (cs A 0 1 2) x (b 3)

private abbrev traceSquare (A : AForm) (x : X) : ℂ :=
  (2 : ℂ) * Matrix.trace (curvature A 0 1 x * curvature A 2 3 x -
    curvature A 0 2 x * curvature A 1 3 x + curvature A 0 3 x * curvature A 1 2 x)

private abbrev pull (A : AForm) (i : Fin 4) (x : X) : Mat :=
  ∑ j : Fin 4, (fderiv ℝ phi x (b i)) j • A j (phi x)

private theorem exact_coefficients_smooth (V : Set X) (g : X → Mat)
    (hg : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x => g x i j) V) :
    ContDiffOn ℝ ∞ g V :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hg i)

private theorem exact_coefficients_fderiv (g : X → Mat) {x : X}
    (hg : DifferentiableAt ℝ g x) (v : X) (i j : Fin 2) :
    fderiv ℝ (fun y => g y i j) x v = fderiv ℝ g x v i j := by
  let row : Mat →L[ℝ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i
  let col : (Fin 2 → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j
  let L := col.comp row
  have h := (L.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact congrFun (congrArg DFunLike.coe h) v

private theorem chart_matrix_smooth {V : Set X} {U : Set M} {g : M → Mat} (c : Bool)
    (hg : SmoothEntries U g) (hV : MapsTo (q c) V U) :
    ContDiffOn ℝ ∞ (fun x => g (q c x)) V := by
  apply exact_coefficients_smooth
  intro i j
  exact ((hg i j).comp (sphereMap_smooth c ∞).contMDiffOn hV).contDiffOn

private theorem chart_matrix_deriv {V : Set X} {U : Set M} {g : M → Mat} (c : Bool)
    (hU : IsOpen U) (hg : SmoothEntries U g) (hV : IsOpen V)
    (hmap : MapsTo (q c) V U) {x : X} (hx : x ∈ V) (v : X) :
    fderiv ℝ (fun y => g (q c y)) x v = entryDeriv g (q c x) (nativeTangent c x v) := by
  ext i j
  have ha : DifferentiableAt ℝ (fun y => g (q c y)) x :=
    (((chart_matrix_smooth c hg hmap) x hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  rw [← exact_coefficients_fderiv _ ha]
  have hs := (sphereMap_smooth c ∞).mdifferentiableAt (by simp) (x := x)
  have ht := ((hg i j (q c x) (hmap hx)).contMDiffAt
    (hU.mem_nhds (hmap hx))).mdifferentiableAt (by simp)
  have hh := mvfderiv_comp_apply x ht hs ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  rw [mvfderiv_eq_fderiv] at hh
  exact hh

private theorem tangent_column_smooth (c : Bool) (v : X) :
    ContMDiff 𝓘(ℝ, X) (𝓡 4).tangent ∞
      (fun x => (⟨q c x, nativeTangent c x v⟩ : TangentBundle (𝓡 4) M)) := by
  let I := 𝓘(ℝ, X)
  have hs : ContMDiff I I.tangent ∞
      (fun x => (⟨x, (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v⟩ : TangentBundle I X)) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr
      (contDiff_const : ContDiff ℝ ∞ (fun _ : X => v))
  have hd := (sphereMap_smooth c ∞).contMDiff_tangentMap (m := ∞) (by simp)
  exact hd.comp hs

private theorem original_basis_sum (v : X) : (∑ j : Fin 4, v j • b j) = v := by
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, S4StereographicMetric.basis]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v

private theorem chart_form_eval (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber) (s : Frame E) (c : Bool) (x : X) (v : X) :
    (∑ j : Fin 4, v j • chartForm A s c j x) =
      Γ A s (q c x) (nativeTangent c x v) := by
  ext i k
  let L : X →L[ℝ] ℂ :=
    ((innerSL ℂ (s i (q c x))).restrictScalars ℝ).comp
      ((A (s k) (q c x)).comp
        ((mfderiv 𝓘(ℝ, X) (𝓡 4) (q c) x).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap))
  have h := congrArg L (original_basis_sum v)
  simp only [map_sum, map_smul] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, chartForm, Γ]
  exact h

private theorem reflection_actual (x : X) :
    RoundS4CyclicGeometry.reflectionIsometry x = S4StereographicMetric.reflection x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> simp [RoundS4CyclicGeometry.reflectionIsometry, RoundS4CyclicGeometry.reflectFirst,
    S4StereographicMetric.reflection, PiLp.toLp_apply]

private theorem phi_smooth_at {x : X} (hx : x ≠ 0) : ContDiffAt ℝ ∞ phi x := by
  have hN : ContDiff ℝ ∞ (fun x : X => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hR' : ContDiff ℝ ∞ (fun x : X => RoundS4CyclicGeometry.reflectionIsometry x) :=
    RoundS4CyclicGeometry.reflectionIsometry.toLinearIsometry.toContinuousLinearMap.contDiff
  have hR : ContDiff ℝ ∞ (fun x : X => S4StereographicMetric.reflection x) := by
    simpa only [reflection_actual] using hR'
  exact (hN.contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).smul hR.contDiffAt

private theorem phi_norm {x : X} (hx : x ≠ 0) : ‖phi x‖ = ‖x‖⁻¹ := by
  have hn := norm_pos_iff.mpr hx
  change ‖(‖x‖ ^ 2 : ℝ)⁻¹ • S4StereographicMetric.reflection x‖ = ‖x‖⁻¹
  rw [← reflection_actual, norm_smul, RoundS4CyclicGeometry.reflectionIsometry.norm_map, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (pow_pos hn 2))]
  field_simp

private theorem overlap_open : IsOpen overlap :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem phi_nonzero {x : X} (hx : x ∈ overlap) : x ≠ 0 := by
  intro h
  have := hx.1
  rw [h, norm_zero] at this
  norm_num at this

private theorem overlap_subset_ball : overlap ⊆ ball := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right]
  exact hx.2

private theorem phi_maps_ball : MapsTo phi overlap ball := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, phi_norm (phi_nonzero hx)]
  exact (inv_lt_iff_one_lt_mul₀ (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx.1)).mpr
    (by linarith [hx.1])

private theorem phi_chart (c : Bool) (x : X) (hx : x ≠ 0) :
    q (!c) (phi x) = q c x :=
  OriginalChernIntegralIsItsOrientedClutchCubic.the_original_oriented_chern_integral_is_its_clutch_cubic.1 c x hx

private theorem overlap_maps_frame_sets : MapsTo (q true) overlap (W true ∩ W false) := by
  intro x hx
  exact ⟨⟨x, overlap_subset_ball hx, rfl⟩,
    ⟨phi x, phi_maps_ball hx, phi_chart true x (phi_nonzero hx)⟩⟩

private theorem phi_tangent {x : X} (hx : x ≠ 0) (v : X) :
    (⟨q false (phi x), nativeTangent false (phi x) (fderiv ℝ phi x v)⟩ : TangentBundle (𝓡 4) M) =
      ⟨q true x, nativeTangent true x v⟩ := by
  have h0 : (fun y => q false (phi y)) =ᶠ[𝓝 x] q true := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact phi_chart true y hy
  have hφ := ((phi_smooth_at hx).differentiableAt (by simp)).mdifferentiableAt
  have hq := (sphereMap_smooth false ∞).mdifferentiableAt (by simp) (x := phi x)
  have hchain := mfderiv_comp x hq hφ
  have hsame := h0.mfderiv_eq (I := 𝓘(ℝ, X)) (I' := 𝓡 4)
  rw [mfderiv_eq_fderiv] at hchain
  have hcheck :
      (show X from nativeTangent false (phi x) (fderiv ℝ phi x v)) =
        (show X from nativeTangent true x v) := by
    have h := hchain.symm.trans hsame
    have hv := congrArg (fun L : X →L[ℝ] X => L v) h
    exact hv
  exact TotalSpace.ext (phi_chart true x hx) (heq_of_eq hcheck)

private theorem pulled_chart_form (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber) (s : Frame E) (x : X) (hx : x ∈ overlap) (i : Fin 4) :
    pull (chartForm A s false) i x = Γ A s (q true x) (nativeTangent true x (b i)) := by
  rw [show pull (chartForm A s false) i x =
      ∑ j : Fin 4, (fderiv ℝ phi x (b i)) j • chartForm A s false j (phi x) from rfl,
    chart_form_eval E A s false (phi x) (fderiv ℝ phi x (b i))]
  exact congrArg (fun p : TangentBundle (𝓡 4) M => Γ A s p.proj p.snd)
    (phi_tangent (phi_nonzero hx) (b i))

run_cmd recordBoundary "EXACT_CHART_TANGENTS_AND_KELVIN"

private theorem normalize_frame (E : ASDSectors.NativeSU2Bundle.{u} M)
    (U : Set M) (hU : IsOpen U) (s : Frame E) (hs : SmoothFrame E U s)
    (hu : ∀ p ∈ U, Orthonormal ℂ (fun i => s i p)) : ∃ t : Frame E, Good E U t := by
  have hcols (p : M) : (![s 0 p, s 1 p] : Fin 2 → E.Fiber p) = fun i => s i p := by
    funext i
    fin_cases i <;> rfl
  have hu' : ∀ p ∈ U, Orthonormal ℂ (![s 0 p, s 1 p] : Fin 2 → E.Fiber p) := by
    intro p hp
    rw [hcols]
    exact hu p hp
  let t₁ : (p : M) → E.Fiber p := fun p => (E.determinant p ![s 0 p, s 1 p])⁻¹ • s 1 p
  let t : Frame E := ![s 0, t₁]
  have ht (p : M) : (fun i => t i p) = ![s 0 p, t₁ p] := by
    funext i
    fin_cases i <;> rfl
  have hnorm :=
    OriginalNativeUnitaryFrameNormalizesItsOwnDeterminant.the_same_native_unitary_frame_normalizes_its_own_determinant
      E U (s 0) (s 1) hU (hs 0) (hs 1) hu'
  refine ⟨t, hU, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hs 0
    · exact hnorm.2.1
  · intro p hp
    rw [ht]
    exact (hnorm.2.2 p hp).2

private theorem actual_physical_frames (E : ASDSectors.NativeSU2Bundle.{u} M) :
    ∀ c : Bool, ∃ s : Frame E, Good E (W c) s := by
  obtain ⟨n, J, R, -, -, -, hframes⟩ :=
    OriginalNativeSU2HasTheSameFramesOnPhysicalFourBalls.the_original_native_su2_has_the_same_frames_on_its_physical_four_balls E
  intro c
  obtain ⟨ho, -, -, e, s, hs, -, hu⟩ := hframes c
  exact normalize_frame E (W c) ho s (fun j => (hs j).2) (fun p hp => (hu p hp).1)

private theorem chart_form_smooth (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hC : ComplexLeibniz E A)
    (c : Bool) (s : Frame E) (hs : Good E (W c) s) (i : Fin 4) :
    ContDiffOn ℝ ∞ (chartForm A s c i) ball := by
  have hg := OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
    E A hA hC
  apply exact_coefficients_smooth
  intro j k
  have hΓ := hg.1 (W c) s hs.1 hs.2.1 j k
  have hmap : MapsTo
      (fun x => (⟨q c x, nativeTangent c x (b i)⟩ : TangentBundle (𝓡 4) M))
      ball ((fun t : TangentBundle (𝓡 4) M => t.proj) ⁻¹' W c) :=
    fun x hx => ⟨x, hx, rfl⟩
  exact (hΓ.comp (tangent_column_smooth c (b i)).contMDiffOn hmap).contDiffOn

private theorem actual_overlap_gauge (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hC : ComplexLeibniz E A)
    (s t : Frame E) (hs : Good E (W true) s) (ht : Good E (W false) t) :
    let g := fun x => readFrame t s (q true x)
    let h := fun x => readFrame s t (q true x)
    ContDiffOn ℝ ∞ g overlap ∧ ContDiffOn ℝ ∞ h overlap ∧
    (∀ x ∈ overlap, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧ h x = (g x).conjTranspose) ∧
    (∀ x ∈ overlap, g x * h x = 1 ∧ h x * g x = 1) ∧
    ∀ x ∈ overlap, ∀ i : Fin 4, pull (chartForm A t false) i x =
      g x * chartForm A s true i x * h x - fderiv ℝ g x (b i) * h x := by
  intro g h
  have hgauge :=
    (OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC).2.1 (W true) (W false) s t hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2 ht.2.2
  have hop : IsOpen (W true ∩ W false) := hs.1.inter ht.1
  refine ⟨chart_matrix_smooth true hgauge.1 overlap_maps_frame_sets,
    chart_matrix_smooth true hgauge.2.1 overlap_maps_frame_sets, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨(hgauge.2.2 (q true x) (overlap_maps_frame_sets hx)).1,
      (hgauge.2.2 (q true x) (overlap_maps_frame_sets hx)).2.1⟩
  · intro x hx
    have hh := hgauge.2.2 (q true x) (overlap_maps_frame_sets hx)
    exact ⟨hh.2.2.1, hh.2.2.2.1⟩
  · intro x hx i
    have hd : fderiv ℝ g x (b i) =
        entryDeriv (readFrame t s) (q true x) (nativeTangent true x (b i)) :=
      chart_matrix_deriv true hop hgauge.1 overlap_open overlap_maps_frame_sets hx (b i)
    rw [pulled_chart_form E A t x hx i, hd]
    exact (hgauge.2.2 (q true x) (overlap_maps_frame_sets hx)).2.2.2.2 (nativeTangent true x (b i))

run_cmd recordBoundary "SAME_DETERMINANT_ONE_FRAMES_AND_OVERLAP_LAW"

private theorem conjugate_mul (g h Z Y : Mat) (hinv : h * g = 1) :
    (g * Z * h) * (g * Y * h) = g * (Z * Y) * h := by
  calc
    _ = g * Z * (h * g) * Y * h := by noncomm_ring
    _ = _ := by rw [hinv, mul_one, mul_assoc g Z Y]

private theorem trace_conjugate (g h Z : Mat) (hinv : h * g = 1) :
    Matrix.trace (g * Z * h) = Matrix.trace Z := by
  rw [Matrix.trace_mul_comm (g * Z) h, ← mul_assoc, hinv, one_mul]

private theorem dcs_same_gauge {U : Set X} (hU : IsOpen U) (A B : AForm) (g h : X → Mat)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) U)
    (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    (hinv : ∀ x ∈ U, g x * h x = 1 ∧ h x * g x = 1)
    (hGauge : ∀ x ∈ U, ∀ i, B i x = g x * A i x * h x - fderiv ℝ g x (b i) * h x)
    (x : X) (hx : x ∈ U) : dcs B x = dcs A x := by
  let G (i : Fin 4) (y : X) := g y * A i y * h y - fderiv ℝ g y (b i) * h y
  have htrans :=
    OriginalChernSimonsGaugeTransitionTransgression.the_original_chern_simons_transition_is_maurer_cartan_cubic_plus_exact
      U A g h hU hA hg hh hinv
  have hF (i j : Fin 4) : curvature B i j x = g x * curvature A i j x * h x := by
    have hloc (i : Fin 4) : B i =ᶠ[𝓝 x] G i := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hGauge y hy i
    calc
      curvature B i j x = curvature G i j x := by
        simp only [curvature, cartan]
        rw [(hloc i).fderiv_eq, (hloc j).fderiv_eq, (hloc i).self_of_nhds, (hloc j).self_of_nhds]
      _ = _ := ((htrans.2.2.1 x hx) i j).2
  have hCS_A := OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square
    U A hU hA
  have hCS_B := OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square
    U B hU hB
  have hInv := (hinv x hx).2
  calc
    dcs B x = traceSquare B x := hCS_B.2 x hx
    _ = traceSquare A x := by
      simp only [traceSquare]
      rw [hF 0 1, hF 2 3, hF 0 2, hF 1 3, hF 0 3, hF 1 2]
      simp only [conjugate_mul _ _ _ _ hInv]
      rw [← sub_mul, ← add_mul, ← mul_sub, ← mul_add, trace_conjugate _ _ _ hInv]
    _ = dcs A x := (hCS_A.2 x hx).symm

private abbrev actualCurv (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hC : ComplexLeibniz E A)
    (a p : M) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : TangentSpace (𝓡 4) p) :=
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v, w])

private abbrev actualWedge (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hC : ComplexLeibniz E A)
    (a p : M) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → TangentSpace (𝓡 4) p) :=
  let K := actualCurv E A hA hC a p hp
  (2 : ℂ) * Matrix.trace (K (e 0) (e 1) * K (e 2) (e 3) -
    K (e 0) (e 2) * K (e 1) (e 3) + K (e 0) (e 3) * K (e 1) (e 2))

private theorem chart_form_same_density (E : ASDSectors.NativeSU2Bundle.{u} M)
    (A : CovariantDerivative (𝓡 4) F E.Fiber)
    (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞) (hC : ComplexLeibniz E A)
    (form : (p : M) → AlternatingMap ℝ (TangentSpace (𝓡 4) p) ℂ (Fin 4)) (density : M → ℂ)
    (hw : ∀ (a p : M) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
      (e : Fin 4 → TangentSpace (𝓡 4) p), form p e = actualWedge E A hA hC a p hp e)
    (hd : ∀ (p : M) (e : Fin 4 → TangentSpace (𝓡 4) p),
      form p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p)
    (c : Bool) (s : Frame E) (hs : Good E (W c) s)
    (x : X) (hx : x ∈ ball) :
    dcs (chartForm A s c) x = ((S4StereographicMetric.conformalFactor x ^ 4 : ℝ) : ℂ) * density (q c x) := by
  let a := q c x
  let e := S4LocalTwistedCharts.fundamentalChart E a
  let V := W c ∩ e.baseSet
  let U := ball ∩ q c ⁻¹' e.baseSet
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt F E.Fiber a
  have hxU : x ∈ U := ⟨hx, ha⟩
  have hmap : MapsTo (q c) U V := fun y hy => ⟨⟨y, hy.1, rfl⟩, hy.2⟩
  have hOpen : IsOpen U := Metric.isOpen_ball.inter
    (e.open_baseSet.preimage (sphereMap_smooth c ∞).continuous)
  have hVOpen : IsOpen V := hs.1.inter e.open_baseSet
  let A₀ : AForm := fun i y => S4FundamentalConnectionCoordinates.fundamentalGamma E A a (q c y)
    (nativeTangent c y (b i))
  let B := chartForm A s c
  let gm : M → Mat := fun p => Matrix.of (fun i j => inner ℂ (s i p)
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j)))
  let hm : M → Mat := fun p => Matrix.of (fun i j => (e.continuousLinearMapAt ℂ p (s j p)) i)
  let g : X → Mat := fun y => gm (q c y)
  let h : X → Mat := fun y => hm (q c y)
  have hprim :=
    S4SameOutwardCurvatureDensityHasItsActualLocalChernSimonsPrimitive.the_same_outward_curvature_density_has_its_actual_local_chern_simons_primitive
      E A hA hC form density hw hd a c
  have hsA : ∀ i, ContDiffOn ℝ ∞ (A₀ i) U := fun i => (hprim.2.1 i).mono inter_subset_right
  have hsB : ∀ i, ContDiffOn ℝ ∞ (B i) U :=
    fun i => (chart_form_smooth E A hA hC c s hs i).mono inter_subset_left
  have hgauge :=
    (OriginalNativeFramesHaveTheirExactConnectionTransition.the_original_native_frames_have_their_exact_connection_transition
      E A hA hC).2.2 (W c) s a hs.1 hs.2.1 hs.2.2
  have hg : ContDiffOn ℝ ∞ g U := chart_matrix_smooth c hgauge.1 hmap
  have hh : ContDiffOn ℝ ∞ h U := chart_matrix_smooth c hgauge.2.1 hmap
  have hinv (y : X) (hy : y ∈ U) : g y * h y = 1 ∧ h y * g y = 1 :=
    ⟨(hgauge.2.2 (q c y) (hmap hy)).1, (hgauge.2.2 (q c y) (hmap hy)).2.1⟩
  have hGauge (y : X) (hy : y ∈ U) (i : Fin 4) :
      B i y = g y * A₀ i y * h y - fderiv ℝ g y (b i) * h y := by
    have hderiv : fderiv ℝ g y (b i) = entryDeriv gm (q c y) (nativeTangent c y (b i)) :=
      chart_matrix_deriv c hVOpen hgauge.1 hOpen hmap hy (b i)
    rw [hderiv]
    exact (hgauge.2.2 (q c y) (hmap hy)).2.2 (nativeTangent c y (b i))
  calc
    dcs (chartForm A s c) x = dcs A₀ x := dcs_same_gauge hOpen A₀ B g h hsA hsB hg hh hinv hGauge x hxU
    _ = _ := hprim.2.2.2 x ha

run_cmd recordBoundary "SAME_B792_INTRINSIC_DENSITY_IN_BOTH_FRAMES"


theorem the_original_native_connection_has_its_physical_clutch_chern_formula :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
  (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
  (hC : ∀ (f : S4StereographicMetric.S4 → ℂ) (s : (q : S4StereographicMetric.S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ∀ (q : S4StereographicMetric.S4) (v : TangentSpace (𝓡 4) q),
      A (fun t => f t • s t) q v = f q • A s q v + (mvfderiv (𝓡 4) f q v) • s q),
let S4 := S4StereographicMetric.S4;
let V := fun p : S4 => TangentSpace (𝓡 4) p;
let K := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (v w : V p) =>
  S4NativeGaugeCurvatureBivector.fundamentalGaugeCurvatureOnBivectors E A hA hC a p hp
    (exteriorPower.ιMulti ℝ 2 ![v,w]);
let wedge := fun (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p) =>
  (2 : ℂ) * Matrix.trace
    (K a p hp (e 0) (e 1) * K a p hp (e 2) (e 3) -
      K a p hp (e 0) (e 2) * K a p hp (e 1) (e 3) +
      K a p hp (e 0) (e 3) * K a p hp (e 1) (e 2));
∀ (wedgeForm : (p : S4) → AlternatingMap ℝ (V p) ℂ (Fin 4)) (density : S4 → ℂ),
  (∀ (a p : S4) (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E a).baseSet)
    (e : Fin 4 → V p), wedgeForm p e = wedge a p hp e) →
  (∀ (p : S4) (e : Fin 4 → V p),
    wedgeForm p e = (S4OutwardRoundVolume.outwardRoundVolume p e : ℂ) * density p) →
let E4 := S4StereographicMetric.E4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let S := ↥(Metric.sphere (0 : E4) 1);
let σ := (volume : Measure E4).toSphere;
let O := {x : E4 | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2};
let U := Metric.ball (0 : E4) 2;
let qIn := S4StereographicMetric.sphereMap true;
let qOut := S4StereographicMetric.sphereMap false;
let b := S4StereographicMetric.basis;
let Frame := Fin 2 → (p : S4) → E.Fiber p;
let Good := fun (W : Set S4) (s : Frame) =>
  IsOpen W ∧
    (∀ j : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun p => Bundle.TotalSpace.mk' ASDSectors.SU2Model p (s j p)) W) ∧
    ∀ p ∈ W, Orthonormal ℂ (fun j : Fin 2 => s j p) ∧
      E.determinant p (fun j : Fin 2 => s j p) = 1 ∧
      ∀ v : E.Fiber p, (∑ j : Fin 2, inner ℂ (s j p) v • s j p) = v;
Integrable density μ →
∃ sIn sOut : Frame, Good (qIn '' U) sIn ∧ Good (qOut '' U) sOut ∧
  let g := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (sOut i (qIn x)) (sIn j (qIn x)));
  let h := fun x : E4 => Matrix.of (fun i j : Fin 2 =>
    inner ℂ (sIn i (qIn x)) (sOut j (qIn x)));
  let θ := fun (i : Fin 4) (x : E4) =>
    h x * fderiv ℝ g x (b i);
  let T := fun (i j k : Fin 4) (x : E4) => Matrix.trace
    (θ i x * θ j x * θ k x + θ j x * θ k x * θ i x + θ k x * θ i x * θ j x -
      θ i x * θ k x * θ j x - θ k x * θ j x * θ i x - θ j x * θ i x * θ k x);
  let flux := fun u : S =>
    ((u : E4) 0 : ℂ) * T 1 2 3 u - ((u : E4) 1 : ℂ) * T 0 2 3 u +
    ((u : E4) 2 : ℂ) * T 0 1 3 u - ((u : E4) 3 : ℂ) * T 0 1 2 u;
  ContDiffOn ℝ ∞ g O ∧ ContDiffOn ℝ ∞ h O ∧
  (∀ x ∈ O, g x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
    h x = (g x).conjTranspose) ∧
  Integrable flux σ ∧
  (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p : S4, density p ∂μ) =
    (-1 / (24 * (Real.pi : ℂ)^2)) * (∫ u : S, flux u ∂σ) := by
  intro E A hA hC S4 V K wedge form density hw hd E4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ S σ O U qIn qOut basis Frame Good hIntegrable
  obtain ⟨s, hs⟩ := actual_physical_frames E true
  obtain ⟨t, ht⟩ := actual_physical_frames E false
  let g := fun x => readFrame t s (q true x)
  let h := fun x => readFrame s t (q true x)
  let Ai := chartForm A s true
  let Ao := chartForm A t false
  have hgauge := actual_overlap_gauge E A hA hC s t hs ht
  have hD : disk ⊆ ball := Metric.closedBall_subset_ball (by norm_num)
  have hEq : Metric.sphere (0 : X) 1 ⊆ overlap := by
    intro x hx
    have hnorm := mem_sphere_zero_iff_norm.mp hx
    change (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2
    rw [hnorm]
    norm_num
  have hNZ : (0 : X) ∉ overlap := fun hx => phi_nonzero hx rfl
  have hsmooth (i : Fin 4) : ContDiffOn ℝ ∞ (Ai i) ball ∧ ContDiffOn ℝ ∞ (Ao i) ball :=
    ⟨chart_form_smooth E A hA hC true s hs i, chart_form_smooth E A hA hC false t ht i⟩
  have hclutch :=
    OriginalChernIntegralIsItsOrientedClutchCubic.the_original_oriented_chern_integral_is_its_clutch_cubic.2
      ball ball overlap Ai Ao g h Metric.isOpen_ball Metric.isOpen_ball overlap_open hD hD
      hEq overlap_subset_ball hNZ phi_maps_ball hsmooth hgauge.1 hgauge.2.1
      hgauge.2.2.2.1 hgauge.2.2.2.2
  run_tac do liftM (recordBoundary "ACTUAL_CLUTCH_TRANSITION_AND_CUBIC")
  refine ⟨s, t, hs, ht, hgauge.1, hgauge.2.1, hgauge.2.2.1, hclutch.2.1, ?_⟩
  have hRound :=
    S4OriginalRoundVolumeInItsTwoOrientedFourBalls.the_original_round_volume_is_its_two_oriented_four_ball_measures.2.2.2.2.2.2.2
      density hIntegrable
  have hDisk : MeasurableSet disk := Metric.isClosed_closedBall.measurableSet
  let weighted (c : Bool) (x : X) := S4StereographicMetric.conformalFactor x ^ 4 • density (q c x)
  have hIn : (∫ x in disk, dcs Ai x ∂(volume : Measure X)) =
      ∫ x in disk, weighted true x ∂(volume : Measure X) := by
    apply setIntegral_congr_fun hDisk
    intro x hx
    exact chart_form_same_density E A hA hC form density hw hd true s hs x (hD hx)
  have hOut : (∫ x in disk, dcs Ao x ∂(volume : Measure X)) =
      ∫ x in disk, weighted false x ∂(volume : Measure X) := by
    apply setIntegral_congr_fun hDisk
    intro x hx
    exact chart_form_same_density E A hA hC form density hw hd false t ht x (hD hx)
  have hpartition : (∫ p : S4, density p ∂μ) =
      (∫ x in disk, dcs Ai x ∂(volume : Measure X)) +
      (∫ x in disk, dcs Ao x ∂(volume : Measure X)) := by
    rw [hIn, hOut, add_comm]
    exact hRound.2.2
  rw [hpartition]
  exact hclutch.2.2

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalNativeConnectionHasItsPhysicalClutchChernFormula
