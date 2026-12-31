import KnotHolonomy.ProofExecution20261113.S4OriginalNativeSU2HasFiniteIsometricEmbedding
import KnotHolonomy.ProofExecution20261113.OriginalFixedAxisTubeHasItsSmoothRetraction
import KnotHolonomy.ProofExecution20261113.OriginalKillingLogDerivativeIsThePrescribedAngularResidue

noncomputable section
open Set Filter Function Manifold Bundle KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasTheControlledAngularReferenceCutoff

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"B900:{stage}:NOT_PASS"
  out.flush

run_cmd recordBoundary "ACTUAL_B798_B850_B849"

private abbrev S := S4StereographicMetric.S4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Vec (p : S) := TangentSpace (𝓡 4) p
private abbrev TS := TangentBundle (𝓡 4) S

private def normal (p : S) : ℂ := ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I
private def radius (p : S) : ℝ := ‖normal p‖
private def regular : Set S := {p | normal p ≠ 0}

private def normalCLM : E5 →L[ℝ] ℂ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).smulRight (1 : ℂ)) +
    ((EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).smulRight Complex.I)

private theorem normal_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ normal := by
  have he : normal = (normalCLM : E5 → ℂ) ∘ ((↑) : S → E5) := by
    funext p
    change normal p = ((p : E5) 3 : ℝ) • (1 : ℂ) + ((p : E5) 4 : ℝ) • Complex.I
    simp [normal, Complex.real_smul]
  rw [he]
  exact normalCLM.contDiff.contMDiff.comp contMDiff_coe_sphere

private theorem radius_continuous : Continuous radius := normal_smooth.continuous.norm

private theorem radius_zero (p : S) : radius p = 0 ↔ p ∈ RoundS4CyclicGeometry.axis := by
  change ‖normal p‖ = 0 ↔ (p : E5) 3 = 0 ∧ (p : E5) 4 = 0
  rw [norm_eq_zero]
  constructor
  · intro h
    exact ⟨by simpa [normal] using congrArg Complex.re h, by simpa [normal] using congrArg Complex.im h⟩
  · rintro ⟨h3, h4⟩
    simp [normal, h3, h4]

private theorem axis_compact : IsCompact RoundS4CyclicGeometry.axis := by
  have he : RoundS4CyclicGeometry.axis = {p : S | radius p = 0} :=
    Set.ext fun p => (radius_zero p).symm
  rw [he]
  exact (isClosed_eq radius_continuous continuous_const).isCompact

private theorem finite_axis_cover {ι : Type u} (J : Set ι) (U : ι → Set S)
    (hU : ∀ i ∈ J, IsOpen (U i))
    (hCover : ∀ p ∈ RoundS4CyclicGeometry.axis, ∃ i ∈ J, p ∈ U i) :
    ∃ I : Finset ι, (∀ i ∈ I, i ∈ J) ∧ RoundS4CyclicGeometry.axis ⊆ ⋃ i ∈ I, U i := by
  classical
  have hs : RoundS4CyclicGeometry.axis ⊆ ⋃ i ∈ J, U i := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := hCover p hp
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hpi⟩⟩
  obtain ⟨J', hSub, hFin, hCov⟩ := axis_compact.elim_finite_subcover_image hU hs
  refine ⟨hFin.toFinset, (fun i hi => hSub (hFin.mem_toFinset.mp hi)), ?_⟩
  simpa only [Set.Finite.mem_toFinset] using hCov

private theorem uniform_radius {T : Set S} (hT : IsOpen T) (hAxis : RoundS4CyclicGeometry.axis ⊆ T) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ {p : S | radius p < ε} ⊆ T := by
  by_cases hne : (Tᶜ : Set S).Nonempty
  · have hK : IsCompact (Tᶜ : Set S) := hT.isClosed_compl.isCompact
    obtain ⟨p, hp, hMin⟩ := hK.exists_isMinOn hne radius_continuous.continuousOn
    have hpos : 0 < radius p := lt_of_le_of_ne (norm_nonneg _) <| fun he =>
      hp (hAxis ((radius_zero p).mp he.symm))
    let ε := min (1 / 2 : ℝ) (radius p / 2)
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε₁ : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hεp : ε ≤ radius p := (min_le_right _ _).trans (by linarith)
    refine ⟨ε, hε, hε₁, ?_⟩
    intro q hq
    by_contra hqT
    have hle : radius p ≤ radius q := hMin (show q ∈ Tᶜ from hqT)
    exact (not_lt_of_ge (hεp.trans hle)) hq
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro p _
    by_contra hp
    exact hne ⟨p, hp⟩

run_cmd recordBoundary "ORIGINAL_COMPACT_FIXED_AXIS_AND_UNIFORM_TUBE"

private def normalDerivative (p : S) : Vec p →L[ℝ] ℂ :=
  mfderiv (𝓡 4) 𝓘(ℝ, ℂ) normal p

private theorem normalDerivative_smooth :
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ (fun t : TS => normalDerivative t.proj t.snd) := by
  have hT : ContMDiff (𝓡 4).tangent (𝓘(ℝ, ℂ)).tangent ∞
      (tangentMap (𝓡 4) 𝓘(ℝ, ℂ) normal) :=
    normal_smooth.contMDiff_tangentMap (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp hT

private def angularForm (χ : ℝ → ℝ) (p : S) : Vec p →L[ℝ] ℝ :=
  (χ (radius p) / (radius p) ^ 2) •
    Complex.imCLM.comp (((ContinuousLinearMap.mul ℝ ℂ) (star (normal p))).comp (normalDerivative p))

private theorem angularForm_value (χ : ℝ → ℝ) (p : S) (v : Vec p) :
    angularForm χ p v = χ (radius p) * ((star (normal p) * normalDerivative p v).im / (radius p) ^ 2) := by
  change (χ (radius p) / (radius p)^2) * (star (normal p) * normalDerivative p v).im = _
  ring

private theorem angularForm_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ) ∞ (fun t : TS => angularForm χ t.proj t.snd)
      ((fun t : TS => t.proj) ⁻¹' regular) := by
  have hπ : ContMDiff (𝓡 4).tangent (𝓡 4) ∞ (fun t : TS => t.proj) :=
    contMDiff_proj (TangentSpace (𝓡 4))
  have hz : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ (fun t : TS => normal t.proj) :=
    normal_smooth.comp hπ
  have hStar : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞ (fun t : TS => star (normal t.proj)) :=
    Complex.conjCLE.contDiff.contMDiff.comp hz
  have hTimes : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun c : ℂ × ℂ => c.1 * c.2) := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ => contDiff_mul.contDiffOn⟩
  have hProd : ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
      (fun t : TS => star (normal t.proj) * normalDerivative t.proj t.snd) :=
    hTimes.comp (hStar.prodMk normalDerivative_smooth)
  have hIm : ContMDiff (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun t : TS => (star (normal t.proj) * normalDerivative t.proj t.snd).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hProd
  intro t ht
  have hn : normal t.proj ≠ 0 := ht
  have hRAt : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞ (fun s : TS => radius s.proj) t :=
    (contDiffAt_norm ℝ hn).contMDiffAt.comp t hz.contMDiffAt
  have hχAt : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞ (fun s : TS => χ (radius s.proj)) t :=
    hχ.contMDiff.contMDiffAt.comp t hRAt
  have hDiv : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun s : TS => (star (normal s.proj) * normalDerivative s.proj s.snd).im / (radius s.proj)^2) t :=
    hIm.contMDiffAt.div₀ (hRAt.pow 2)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have hd : ContMDiffAt (𝓡 4).tangent 𝓘(ℝ) ∞ (fun s : TS => angularForm χ s.proj s.snd) t := by
    have he : (fun s : TS => angularForm χ s.proj s.snd) = (fun s => χ (radius s.proj)) *
        (fun s => (star (normal s.proj) * normalDerivative s.proj s.snd).im / (radius s.proj)^2) :=
      funext fun s => angularForm_value χ s.proj s.snd
    rw [he]
    exact hχAt.mul hDiv
  exact hd.contMDiffWithinAt

run_cmd recordBoundary "ORIGINAL_ANGULAR_FORM_AND_BUNDLED_TANGENT_SMOOTHNESS"

theorem the_original_fixed_axis_has_the_controlled_angular_reference_cutoff :
let S := S4StereographicMetric.S4;
let E5 := S4StereographicMetric.E5;
let Axis := RoundS4CyclicGeometry.axis;
let Vec := fun p : S => TangentSpace (𝓡 4) p;
let z := fun p : S => ((p : E5) 3 : ℂ) + ((p : E5) 4 : ℂ) * Complex.I;
let r := fun p : S => ‖z p‖;
let O := {p : S | z p ≠ 0};
let dz := fun (p : S) (v : Vec p) => (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ,ℂ) z p v);
∀ (ι : Type u) (J : Set ι) (U : ι → Set S) (W : Set S),
  IsOpen W → Axis ⊆ W → (∀ i ∈ J, IsOpen (U i)) →
  (∀ p ∈ Axis, ∃ i ∈ J, p ∈ U i) →
  ∃ (I : Finset ι) (ε : ℝ) (χ : ℝ → ℝ) (η : (p : S) → Vec p →L[ℝ] ℝ),
    (∀ i ∈ I, i ∈ J) ∧ 0 < ε ∧ ε < 1 ∧
    {p : S | r p < ε} ⊆ W ∩ (⋃ i ∈ I, U i) ∧
    (∀ p : S, r p = 0 ↔ p ∈ Axis) ∧
    ContDiff ℝ ∞ χ ∧ (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
    (∀ t : ℝ, |t| ≤ ε / 4 → χ t = 1) ∧ tsupport χ ⊆ Set.Icc (-ε / 2) (ε / 2) ∧
    (∀ p ∈ O, ∀ v : Vec p, η p v = χ (r p) * ((star (z p) * dz p v).im / (r p)^2)) ∧
    (∀ p : S, ε / 2 < r p → η p = 0) ∧
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ) ∞
      (fun t : TangentBundle (𝓡 4) S => η t.proj t.snd)
      ((fun t : TangentBundle (𝓡 4) S => t.proj) ⁻¹' O)
:= by
  intro S₀ E5₀ Axis Vec₀ z r O dz ι J U W hW hAxisW hU hCover
  obtain ⟨I, hIJ, hAxisI⟩ := finite_axis_cover J U hU hCover
  have hOpenI : IsOpen (⋃ i ∈ I, U i) :=
    isOpen_iUnion fun i => isOpen_iUnion fun hi => hU i (hIJ i hi)
  have hAxis : RoundS4CyclicGeometry.axis ⊆ W ∩ (⋃ i ∈ I, U i) :=
    fun p hp => ⟨hAxisW hp, hAxisI hp⟩
  obtain ⟨ε, hε, hε₁, hTube⟩ := uniform_radius (hW.inter hOpenI) hAxis
  let B : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hB : ContDiff ℝ ∞ (B : ℝ → ℝ) := B.contDiff
  refine ⟨I, ε, B, angularForm B, hIJ, hε, hε₁, hTube, radius_zero, hB,
    (fun t => ⟨B.nonneg, B.le_one⟩), ?_, ?_, ?_, ?_, angularForm_smooth hB⟩
  · intro t ht
    apply B.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht
  · rw [B.tsupport_eq]
    intro t ht
    have hAbs : |t| ≤ ε / 2 := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using ht
    simpa only [Set.mem_Icc, neg_div] using abs_le.mp hAbs
  · intro p _ v
    exact angularForm_value B p v
  · intro p hp
    have hAbs : dist (radius p) 0 = radius p := by
      rw [Real.dist_eq, sub_zero]
      exact abs_of_nonneg (show 0 ≤ radius p from norm_nonneg _)
    have hzero : B (radius p) = 0 := B.zero_of_le_dist (hAbs.symm ▸ hp.le)
    rw [angularForm, hzero, zero_div, zero_smul]

run_cmd recordBoundary "EXACT_CONTROLLED_REFERENCE_CUTOFF"
end KnotHolonomy.ProofExecution20261113.OriginalFixedAxisHasTheControlledAngularReferenceCutoff

run_cmd do
  let out ← IO.getStderr
  out.putStrLn "B900:SOURCE_EOF:NOT_PASS"
  out.flush
