import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

noncomputable section
open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1143:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c4b2da03f24d_B1143_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- These references name the existing constants in the audited AGY17 object.
elab "agy17Body% " key:str : term => do
  let root := Lean.Name.num
    `_private.KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDBodyChartParametrix"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Gram4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev bodyOpenBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev bodyClosedBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}
private abbrev bodyLattice (n : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ))

private abbrev publishedPeriodization {F : Type*} [NormedAddCommGroup F] (f : E4 → F) :
    E4 → F := (agy17Body% "periodize") f

private theorem same_inverse_is_smooth {U : Set E4} {g : E4 → Gram4}
    (hg : ContDiffOn ℝ ∞ g U) (hPositive : ∀ x ∈ U, (g x).PosDef) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹) U :=
  (agy17Body% "smooth_inverse") hg hPositive

private theorem same_actual_cutoff {U K : Set E4} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ θ : E4 → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ U ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x | θ x = 1} :=
  (agy17Body% "actual_compact_cutoff") hU hK hKU

private theorem cutoff_smooth_on_whole_space {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E4} {θ : E4 → ℝ} {f : E4 → F}
    (hU : IsOpen U) (hθ : ContDiff ℝ ∞ θ) (hθU : tsupport θ ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x => θ x • f x) :=
  (agy17Body% "cutoff_smul_contDiff") hU hθ hθU hf

private theorem periodization_properties {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hInside : Function.support f ⊆ bodyOpenBox) :
    ContDiff ℝ ∞ (publishedPeriodization f) ∧
      (∀ n x, publishedPeriodization f (x + bodyLattice n) = publishedPeriodization f x) ∧
      (∀ x ∈ bodyClosedBox, publishedPeriodization f x = f x) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C) → ∀ x, ‖publishedPeriodization f x‖ ≤ C := by
  refine ⟨(agy17Body% "periodize_contDiff") hs hc, ?_, ?_, ?_⟩
  · exact fun n x => (agy17Body% "periodize_periodic") f n x
  · exact fun _ hx => (agy17Body% "periodize_closedBox") hInside hx
  · exact fun _ hC hB x => (agy17Body% "periodize_norm_le") hInside hC hB x

run_cmd recordBoundary "ACTUAL_AGY17_EXACT_TYPED_PERIODIZATION_AND_GERM"

private theorem cutoff_periodization {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) (hUBox : U ⊆ bodyOpenBox)
    {θ : E4 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθC : HasCompactSupport θ) (hθU : tsupport θ ⊆ U)
    {f : E4 → F} (hf : ContDiffOn ℝ ∞ f U) :
    let q := fun x => θ x • f x
    let t := publishedPeriodization q
    ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ ContDiff ℝ ∞ t ∧
      (∀ n x, t (x + bodyLattice n) = t x) ∧
      (∀ x ∈ bodyClosedBox, t x = q x) ∧
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖q x‖ ≤ C) → ∀ x, ‖t x‖ ≤ C := by
  intro q t
  have hq : ContDiff ℝ ∞ q := cutoff_smooth_on_whole_space hU hθ hθU hf
  have hqC : HasCompactSupport q :=
    IsCompact.of_isClosed_subset hθC (isClosed_tsupport _) (tsupport_smul_subset_left θ f)
  have hqBox : Function.support q ⊆ bodyOpenBox :=
    (Function.support_smul_subset_left θ f).trans ((subset_tsupport θ).trans (hθU.trans hUBox))
  exact ⟨hq,hqC,periodization_properties hq hqC hqBox⟩

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_actual_scalar_body_coefficients_extend_with_the_same_small_principal_error :
∀ (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A],
  let E := EuclideanSpace ℝ (Fin 4);
  let G := Matrix (Fin 4) (Fin 4) ℝ;
  let EndA := A →L[ℝ] A;
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
  let closedBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi};
  let lattice := fun (n : Fin 4 → ℤ) => (WithLp.toLp 2 (fun i => (2 * Real.pi) * (n i : ℝ)) : E);
  ∀ (U : Set E) (x₀ : E), IsOpen U → x₀ ∈ U → U ⊆ openBox →
    ∀ (g : E → G) (lower : Fin 4 → E → EndA) (zero : E → EndA),
      ContDiffOn ℝ ∞ g U → (∀ x ∈ U, (g x).PosDef) → g x₀ = 1 →
      (∀ i, ContDiffOn ℝ ∞ (lower i) U) → ContDiffOn ℝ ∞ zero U →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 16 →
        ∃ V : Set E, IsOpen V ∧ x₀ ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ U ∧
          let principalError := fun (i j : Fin 4) (x : E) =>
            (if i = j then 1 else 0) - (g x)⁻¹ i j;
          (∀ i j x, x ∈ V → |principalError i j x| ≤ ε) ∧
          ∀ K : Set E, IsCompact K → K ⊆ V →
            ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ V ∧
              (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ K ⊆ interior {x | θ x = 1} ∧
              ∃ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndA) (c : E → EndA),
                (∀ i j, ContDiff ℝ ∞ (a i j)) ∧
                (∀ i, ContDiff ℝ ∞ (b i)) ∧ ContDiff ℝ ∞ c ∧
                (∀ (n : Fin 4 → ℤ) x,
                  (∀ i j, a i j (x + lattice n) = a i j x) ∧
                  (∀ i, b i (x + lattice n) = b i x) ∧ c (x + lattice n) = c x) ∧
                (∀ i j x, |a i j x| ≤ ε) ∧
                (∃ C : ℝ, 0 ≤ C ∧ (∀ i x, ‖b i x‖ ≤ C) ∧ (∀ x, ‖c x‖ ≤ C)) ∧
                (∀ x ∈ closedBox,
                  (∀ i j, a i j x = θ x * principalError i j x) ∧
                  (∀ i, b i x = θ x • lower i x) ∧ c x = θ x • zero x)
:= by
  classical
  intro A _ _ E G EndA openBox closedBox lattice U x₀ hU hx₀ hUBox g lower zero hg hPositive hCenter
    hLower hZero ε hε _hSmall
  let principalError := fun (i j : Fin 4) (x : E) =>
    (if i = j then (1 : ℝ) else 0) - (g x)⁻¹ i j
  have hinverse := same_inverse_is_smooth hg hPositive
  have hPrincipal (i j : Fin 4) : ContDiffOn ℝ ∞ (principalError i j) U :=
    contDiffOn_const.sub (contDiffOn_pi.mp (contDiffOn_pi.mp hinverse i) j)
  have hAtCenter (i j : Fin 4) : principalError i j x₀ = 0 := by
    have hInverseCenter : ((g x₀)⁻¹ : G) = 1 := by rw [hCenter]; simp
    have hOne : (1 : G) i j = (if i = j then 1 else 0) := Matrix.one_apply
    change (if i = j then 1 else 0) - (g x₀)⁻¹ i j = 0
    rw [hInverseCenter,hOne,sub_self]
  have hSingleNear (i j : Fin 4) : ∀ᶠ x in nhds x₀, |principalError i j x| < ε := by
    have hCont : ContinuousAt (principalError i j) x₀ :=
      (hPrincipal i j).continuousOn.continuousAt (hU.mem_nhds hx₀)
    have hContAbs : Tendsto (fun x => |principalError i j x|) (nhds x₀)
        (nhds |principalError i j x₀|) := hCont.abs
    exact hContAbs (Iio_mem_nhds (by simpa only [hAtCenter,abs_zero] using hε))
  have hNear : ∀ᶠ x in nhds x₀, x ∈ U ∧ ∀ i j : Fin 4, |principalError i j x| < ε :=
    Filter.Eventually.and (hU.mem_nhds hx₀)
      (eventually_all.2 fun i => eventually_all.2 fun j => hSingleNear i j)
  obtain ⟨O,hOGood,hO,hxO⟩ := mem_nhds_iff.mp hNear
  obtain ⟨V,hV,hxV,hVClosure,hVCompact⟩ :=
    exists_open_between_and_isCompact_closure (K := {x₀}) isCompact_singleton hO
      (singleton_subset_iff.mpr hxO)
  have hVU : closure V ⊆ U := fun x hx => (hOGood (hVClosure hx)).1
  have hVBound (i j : Fin 4) (x : E) (hx : x ∈ V) : |principalError i j x| ≤ ε :=
    ((hOGood (hVClosure (subset_closure hx))).2 i j).le
  refine ⟨V,hV,hxV (mem_singleton x₀),hVCompact,hVU,?_⟩
  change (∀ i j x, x ∈ V → |principalError i j x| ≤ ε) ∧ _
  refine ⟨hVBound,?_⟩
  run_tac liftM (recordBoundary "SAME_INVERSE_GRAM_AND_ALL_SIXTEEN_SMALL_COEFFICIENTS")
  intro K hK hKV
  obtain ⟨θ,hθ,hθC,hθV,hθrange,hθOne⟩ := same_actual_cutoff hV hK hKV
  refine ⟨θ,hθ,hθC,hθV,hθrange,hθOne,?_⟩
  have hθU : tsupport θ ⊆ U := hθV.trans (subset_closure.trans hVU)
  have hp (i j : Fin 4) := cutoff_periodization hU hUBox hθ hθC hθU (hPrincipal i j)
  have hb (i : Fin 4) := cutoff_periodization hU hUBox hθ hθC hθU (hLower i)
  have hc := cutoff_periodization hU hUBox hθ hθC hθU hZero
  let a : Fin 4 → Fin 4 → E → ℝ := fun i j =>
    publishedPeriodization (fun x => θ x • principalError i j x)
  let b : Fin 4 → E → EndA := fun i =>
    publishedPeriodization (fun x => θ x • lower i x)
  let c : E → EndA := publishedPeriodization (fun x => θ x • zero x)
  have haBound (i j : Fin 4) (x : E) : |a i j x| ≤ ε := by
    rw [← Real.norm_eq_abs]
    apply (hp i j).2.2.2.2.2 ε hε.le _ x
    intro p
    by_cases h : p ∈ V
    · change ‖θ p * principalError i j p‖ ≤ ε
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hθrange p).1]
      calc
        _ ≤ θ p * ε := mul_le_mul_of_nonneg_left (hVBound i j p h) (hθrange p).1
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right (hθrange p).2 hε.le
        _ = ε := one_mul ε
    · have hθzero : θ p = 0 := image_eq_zero_of_notMem_tsupport (fun hp => h (hθV hp))
      simpa [hθzero] using hε.le
  have hLowerBounds (i : Fin 4) :=
    (hb i).1.continuous.bounded_above_of_compact_support (hb i).2.1
  choose lowerBound hLowerBound using hLowerBounds
  obtain ⟨zeroBound,hZeroBound⟩ := hc.1.continuous.bounded_above_of_compact_support hc.2.1
  let C : ℝ := max (max 0 zeroBound) ((Finset.univ : Finset (Fin 4)).sum fun i => max 0 (lowerBound i))
  have hC : 0 ≤ C := (le_max_left 0 zeroBound).trans (le_max_left _ _)
  have hCZero : zeroBound ≤ C := (le_max_right 0 zeroBound).trans (le_max_left _ _)
  have hCLower (i : Fin 4) : lowerBound i ≤ C := by
    have hsingle : max 0 (lowerBound i) ≤
        (Finset.univ : Finset (Fin 4)).sum (fun j => max 0 (lowerBound j)) :=
      Finset.single_le_sum (fun j _ => le_max_left 0 (lowerBound j)) (Finset.mem_univ i)
    exact (le_max_right 0 (lowerBound i)).trans (hsingle.trans (le_max_right _ _))
  have hBoundLower (i : Fin 4) (x : E) : ‖b i x‖ ≤ C :=
    (hb i).2.2.2.2.2 C hC (fun p => (hLowerBound i p).trans (hCLower i)) x
  have hBoundZero (x : E) : ‖c x‖ ≤ C :=
    hc.2.2.2.2.2 C hC (fun p => (hZeroBound p).trans hCZero) x
  run_tac liftM (recordBoundary "SAME_CUTOFF_AND_ALL_PERIODIC_NORM_BOUNDS")
  refine ⟨a,b,c,fun i j => (hp i j).2.2.1,fun i => (hb i).2.2.1,hc.2.2.1,
    ?_,haBound,⟨C,hC,hBoundLower,hBoundZero⟩,?_⟩
  · intro n x
    exact ⟨fun i j => (hp i j).2.2.2.1 n x,fun i => (hb i).2.2.2.1 n x,hc.2.2.2.1 n x⟩
  · intro x hx
    exact ⟨fun i j => (hp i j).2.2.2.2.1 x hx,fun i => (hb i).2.2.2.2.1 x hx,hc.2.2.2.2.1 x hx⟩

run_cmd recordBoundary "ORIGINAL_SCALAR_BODY_PERIODIC_COEFFICIENTS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarBodyExtendsItsActualMetricCoefficientsPeriodically
