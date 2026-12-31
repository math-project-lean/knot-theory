import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4OriginalDeterminantMakesTheFundamentalCurvatureTraceless
import KnotHolonomy.ProofExecution20261113.OriginalNativeFramesHaveTheirExactConnectionTransition

noncomputable section
open Set Manifold Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 Filter Function
open scoped BigOperators Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise _root_.Topology Bundle
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame

universe u

private abbrev Sphere := S4StereographicMetric.S4
private abbrev FiberModel := ASDSectors.SU2Model

private def recordBoundary (label : String) : IO Unit := do
  let message := s!"B880:{label}:NOT_PASS {← IO.monoMsNow}"
  let out ← IO.getStderr
  out.putStrLn message
  out.flush
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e2e153e67b54_B880_BOUNDARIES.log" .append fun log => do
      log.putStrLn message
      log.flush

run_cmd recordBoundary "BEGIN"

private theorem extend_column_germ (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    {U : Set Sphere} (hU : IsOpen U) (s : (x : Sphere) → E.Fiber x)
    (hs : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun x => Bundle.TotalSpace.mk' FiberModel x (s x)) U)
    {p : Sphere} (hp : p ∈ U) :
    ∃ σ : (x : Sphere) → E.Fiber x,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
        (fun x => Bundle.TotalSpace.mk' FiberModel x (σ x)) ∧
      ∀ᶠ x in 𝓝 p, σ x = s x := by
  obtain ⟨χ, _, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (hU.mem_nhds hp)
  let σ : (x : Sphere) → E.Fiber x := fun x => χ x • s x
  refine ⟨σ, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section
        ((hs x (hχ hx)).contMDiffAt (hU.mem_nhds (hχ hx)))
    · have hZero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        exact notMem_support.mp (fun h => hy (subset_closure h))
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := FiberModel)
        (E := E.Fiber) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hZero] with y hy
      simp [σ, hy, Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    simp [σ, hx]

private theorem determinant_smooth_on (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    {U : Set Sphere} (hU : IsOpen U) (s : Fin 2 → (x : Sphere) → E.Fiber x)
    (hs : ∀ i, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun x => Bundle.TotalSpace.mk' FiberModel x (s i x)) U) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => E.determinant x ![s 0 x, s 1 x]) U := by
  intro p hp
  obtain ⟨σ, hσ, hgσ⟩ := extend_column_germ E hU (s 0) (hs 0) hp
  obtain ⟨τ, hτ, hgτ⟩ := extend_column_germ E hU (s 1) (hs 1) hp
  apply ContMDiffAt.contMDiffWithinAt
  apply (E.determinant_smooth σ τ hσ hτ).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hgσ, hgτ] with x hx hy
  rw [hx, hy]

run_cmd recordBoundary "ACTUAL_COLUMN_GERMS_AND_NATIVE_DETERMINANT_SMOOTHNESS"

private theorem complex_smul_section (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    (f : Sphere → ℂ) (s : (q : Sphere) → E.Fiber q) (p : Sphere)
    (hf : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ f p)
    (hs : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (s q)) p) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, FiberModel)) ∞
      (fun q => TotalSpace.mk' FiberModel q (f q • s q)) p := by
  rw [Bundle.contMDiffAt_section] at hs ⊢
  let e := trivializationAt FiberModel E.Fiber p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt FiberModel E.Fiber p
  have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, FiberModel) ∞
      (fun q => f q • (e ⟨q, s q⟩).2) p :=
    (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := FiberModel)).contMDiff.contMDiffAt.comp p
      (hf.prodMk_space hs)
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  exact (e.linear ℂ hq).2 (f q) (s q)

private theorem determinant_scale_second (E : ASDSectors.NativeSU2Bundle.{u} Sphere)
    (p : Sphere) (v w : E.Fiber p) (c : ℂ) :
    E.determinant p ![v, c • w] = c * E.determinant p ![v, w] := by
  have updateSecond (z : E.Fiber p) : Function.update ![v, w] (1 : Fin 2) z = ![v, z] := by
    funext i
    fin_cases i <;> simp
  simpa only [updateSecond, smul_eq_mul] using (E.determinant p).map_update_smul ![v, w] 1 c w

run_cmd recordBoundary "COMPLEX_SCALAR_ACTION_ON_ACTUAL_SECTIONS_AND_DETERMINANT"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.unusedTactic false in
theorem the_original_fundamental_unitary_columns_give_its_determinant_one_frame :
let S := S4StereographicMetric.S4;
let F := ASDSectors.SU2Model;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S) (a : S),
  let e := S4LocalTwistedCharts.fundamentalChart E a;
  let s₀ := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E a;
  let d := fun p : S => E.determinant p ![s₀ 0 p, s₀ 1 p];
  let s := fun (i : Fin 2) (p : S) => if i = 0 then s₀ i p else (d p)⁻¹ • s₀ i p;
  IsOpen e.baseSet ∧ a ∈ e.baseSet ∧ ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ d e.baseSet ∧
  (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
    (fun p => Bundle.TotalSpace.mk' F p (s i p)) e.baseSet) ∧
  ∀ p ∈ e.baseSet, ‖d p‖ = 1 ∧ Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    E.determinant p (fun i : Fin 2 => s i p) = 1 ∧
    ∀ z : E.Fiber p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z
:= by
  intro S F E a e s₀ d s
  obtain ⟨hSmooth, hFrame⟩ := S4FundamentalUnitaryColumns.fundamentalUnitaryColumns_spec E a
  have hOpen : IsOpen e.baseSet := e.open_baseSet
  have hCenter : a ∈ e.baseSet := mem_baseSet_trivializationAt F E.Fiber a
  have hDet : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ d e.baseSet :=
    determinant_smooth_on E hOpen s₀ hSmooth
  have hNorm (p : S) (hp : p ∈ e.baseSet) : ‖d p‖ = 1 := by
    have hOrtho := (hFrame p hp).1
    have h01 : inner ℂ (s₀ 0 p) (s₀ 1 p) = 0 :=
      hOrtho.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
    have hGram := E.determinant_normalized p (s₀ 0 p) (s₀ 1 p)
    change ‖d p‖ ^ 2 = _ at hGram
    have hn₀ : ‖s₀ 0 p‖ = 1 := hOrtho.norm_eq_one 0
    have hn₁ : ‖s₀ 1 p‖ = 1 := hOrtho.norm_eq_one 1
    rw [hn₀, hn₁, h01] at hGram
    have hSq : ‖d p‖ ^ 2 = 1 := by
      simpa only [one_pow, one_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        sub_zero] using hGram
    exact (sq_eq_sq₀ (norm_nonneg (d p)) zero_le_one).mp (hSq.trans (one_pow 2).symm)
  have hNonzero (p : S) (hp : p ∈ e.baseSet) : d p ≠ 0 := by
    intro hz
    simpa [hz] using hNorm p hp
  have hs₀ (p : S) : s 0 p = s₀ 0 p := ite_eq_left rfl
  have hs₁ (p : S) : s 1 p = (d p)⁻¹ • s₀ 1 p := ite_eq_right (by decide)
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_DETERMINANT_HAS_UNIT_MODULUS")
  refine ⟨hOpen, hCenter, hDet, ?_, ?_⟩
  · intro i
    fin_cases i
    · change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q => Bundle.TotalSpace.mk' F q (s 0 q)) e.baseSet
      simpa only [hs₀] using hSmooth 0
    · change ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, F)) ∞
        (fun q => Bundle.TotalSpace.mk' F q (s 1 q)) e.baseSet
      intro p hp
      have hNeighborhood := hOpen.mem_nhds hp
      have hInv : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun q => (d q)⁻¹) p :=
        (contDiffAt_inv ℝ (hNonzero p hp)).comp_contMDiffAt
          ((hDet p hp).contMDiffAt hNeighborhood)
      have hColumn := (hSmooth 1 p hp).contMDiffAt hNeighborhood
      simpa only [hs₁] using
        (complex_smul_section E _ (s₀ 1) p hInv hColumn).contMDiffWithinAt (s := e.baseSet)
  · intro p hp
    obtain ⟨hOrtho, hReconstruct⟩ := hFrame p hp
    have h01 : inner ℂ (s₀ 0 p) (s₀ 1 p) = 0 :=
      hOrtho.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
    have h10 : inner ℂ (s₀ 1 p) (s₀ 0 p) = 0 :=
      hOrtho.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
    have hPhaseNorm : ‖(d p)⁻¹‖ = 1 := by rw [norm_inv, hNorm p hp, inv_one]
    have hPhase : (starRingEnd ℂ) ((d p)⁻¹) * (d p)⁻¹ = 1 := by
      rw [Complex.conj_mul', hPhaseNorm]
      norm_num
    have hColumns : (fun i : Fin 2 => s i p) = ![s₀ 0 p, (d p)⁻¹ • s₀ 1 p] := by
      funext i
      fin_cases i
      · exact hs₀ p
      · exact hs₁ p
    refine ⟨hNorm p hp, ?_, ?_, ?_⟩
    · constructor
      · intro i
        fin_cases i
        · change ‖s 0 p‖ = 1
          rw [hs₀]
          exact hOrtho.norm_eq_one 0
        · change ‖s 1 p‖ = 1
          rw [hs₁, norm_smul, hPhaseNorm, one_mul]
          exact hOrtho.norm_eq_one 1
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change inner ℂ (s 0 p) (s 1 p) = 0
          rw [hs₀, hs₁, inner_smul_right, h01, mul_zero]
        · change inner ℂ (s 1 p) (s 0 p) = 0
          rw [hs₁, hs₀, inner_smul_left, h10, mul_zero]
        · exact (hij rfl).elim
    · rw [hColumns, determinant_scale_second]
      exact inv_mul_cancel₀ (hNonzero p hp)
    · intro z
      have hSecond :
          inner ℂ (s 1 p) z • s 1 p = inner ℂ (s₀ 1 p) z • s₀ 1 p := by
        rw [hs₁, inner_smul_left, smul_smul, mul_right_comm, hPhase, one_mul]
      rw [Fin.sum_univ_two, hs₀, hSecond]
      simpa only [Fin.sum_univ_two] using hReconstruct z


run_cmd recordBoundary "UNIT_DETERMINANT_AND_ORTHONORMAL_RECONSTRUCTION_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalFundamentalUnitaryColumnsGiveItsDeterminantOneFrame
