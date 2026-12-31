import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Set Filter Function
open scoped _root_.Topology InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCommonComplexHilbertModesReadBothRealPhysicalColors

universe v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1120:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_8e172e732ee4_B1120_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev ComplexSequence := lp (fun _ : ℕ => ℂ) 2

private abbrev RealSequence := lp (fun _ : ℕ => ℝ) 2

private def realPart (z : ComplexSequence) : RealSequence :=
  ⟨fun j => (z j).re, (lp.memℓp z).mono' fun j => by
    simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (z j)⟩

private def imagPart (z : ComplexSequence) : RealSequence :=
  ⟨fun j => (z j).im, (lp.memℓp z).mono' fun j => by
    simpa only [Real.norm_eq_abs] using Complex.abs_im_le_norm (z j)⟩

private theorem complexCast_mem (x : RealSequence) : Memℓp (fun j : ℕ => (x j : ℂ)) 2 :=
  (lp.memℓp x).mono' fun j => (Complex.norm_real (x j)).le

private def joinParts (x y : RealSequence) : ComplexSequence :=
  ⟨fun j => (x j : ℂ) + Complex.I * (y j : ℂ),
    (complexCast_mem x).add ((complexCast_mem y).const_mul Complex.I)⟩

private theorem norm_sq_eq_tsum_sq {F : Type*} [NormedAddCommGroup F]
    (z : lp (fun _ : ℕ => F) 2) : ‖z‖ ^ 2 = ∑' j, ‖z j‖ ^ 2 := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [hTwo]; exact zero_lt_two
  simpa only [hTwo, Real.rpow_two] using lp.norm_rpow_eq_tsum hp z

private theorem summable_sq_norm {F : Type*} [NormedAddCommGroup F]
    (z : lp (fun _ : ℕ => F) 2) : Summable (fun j => ‖z j‖ ^ 2) := by
  have hTwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by rw [hTwo]; exact zero_lt_two
  simpa only [hTwo, Real.rpow_two] using (lp.memℓp z).summable hp

private theorem norm_sq_eq_parts (z : ComplexSequence) :
    ‖z‖ ^ 2 = ‖realPart z‖ ^ 2 + ‖imagPart z‖ ^ 2 := by
  calc
    ‖z‖ ^ 2 = ∑' j, ‖z j‖ ^ 2 := norm_sq_eq_tsum_sq z
    _ = ∑' j, (‖realPart z j‖ ^ 2 + ‖imagPart z j‖ ^ 2) := by
      apply tsum_congr
      intro j
      change ‖z j‖ ^ 2 = ‖(z j).re‖ ^ 2 + ‖(z j).im‖ ^ 2
      calc
        ‖z j‖ ^ 2 = Complex.normSq (z j) := Complex.sq_norm (z j)
        _ = (z j).re ^ 2 + (z j).im ^ 2 := by rw [Complex.normSq_apply, pow_two, pow_two]
        _ = _ := by rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    _ = (∑' j, ‖realPart z j‖ ^ 2) + (∑' j, ‖imagPart z j‖ ^ 2) :=
      (summable_sq_norm (realPart z)).tsum_add (summable_sq_norm (imagPart z))
    _ = ‖realPart z‖ ^ 2 + ‖imagPart z‖ ^ 2 := by
      rw [← norm_sq_eq_tsum_sq (realPart z), ← norm_sq_eq_tsum_sq (imagPart z)]

private def splitParts : ComplexSequence ≃ₗᵢ[ℝ] WithLp 2 (RealSequence × RealSequence) where
  toFun z := WithLp.toLp 2 (realPart z, imagPart z)
  invFun w := joinParts w.fst w.snd
  left_inv z := by
    apply lp.ext
    funext j
    change ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm Complex.I, Complex.re_add_im]
  right_inv w := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply lp.ext
      funext j
      change ((w.fst j : ℂ) + Complex.I * (w.snd j : ℂ)).re = w.fst j
      simp [Complex.mul_re]
    · apply lp.ext
      funext j
      change ((w.fst j : ℂ) + Complex.I * (w.snd j : ℂ)).im = w.snd j
      simp [Complex.mul_im]
  map_add' z w := by
    apply WithLp.ofLp_injective
    exact Prod.ext (lp.ext (funext fun j => Complex.add_re (z j) (w j)))
      (lp.ext (funext fun j => Complex.add_im (z j) (w j)))
  map_smul' a z := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · apply lp.ext
      funext j
      change ((a : ℂ) * z j).re = a * (z j).re
      simp [Complex.mul_re]
    · apply lp.ext
      funext j
      change ((a : ℂ) * z j).im = a * (z j).im
      simp [Complex.mul_im]
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (norm_sq_eq_parts z).symm

run_cmd recordBoundary "SEQUENCE_SPLIT_READY"

theorem the_fixed_complex_sequence_basis_reads_each_actual_real_hilbert_basis :
let Q := lp (fun _ : ℕ => ℂ) 2;
∃ c : HilbertBasis ℕ ℂ Q,
  (∀ (z : Q) (j : ℕ), c.repr z j = z j) ∧
  ∀ (L : Type v) [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L],
    ∀ b : HilbertBasis ℕ ℝ L,
      ∃ read : Q ≃ₗᵢ[ℝ] WithLp 2 (L × L),
        (∀ (z : Q) (j : ℕ),
          b.repr (read z).fst j = (z j).re ∧ b.repr (read z).snd j = (z j).im) ∧
        (∀ (x y : L) (j : ℕ),
          read.symm (WithLp.toLp 2 (x,y)) j =
            (b.repr x j : ℂ) + Complex.I * (b.repr y j : ℂ)) ∧
        (∀ z : Q, read ((Complex.I : ℂ) • z) = WithLp.toLp 2 (-(read z).snd,(read z).fst)) ∧
        (∀ j : ℕ, read (c j) = WithLp.toLp 2 (b j,0))

    := by
  intro Q
  let c : HilbertBasis ℕ ℂ Q := .ofRepr (LinearIsometryEquiv.refl ℂ Q)
  refine ⟨c, fun _ _ => rfl, ?_⟩
  intro L _ _ _ b
  let read : Q ≃ₗᵢ[ℝ] WithLp 2 (L × L) :=
    splitParts.trans (b.repr.symm.withLpProdCongr 2 b.repr.symm)
  refine ⟨read, ?_, ?_, ?_, ?_⟩
  · intro z j
    change b.repr (b.repr.symm (realPart z)) j = (z j).re ∧
      b.repr (b.repr.symm (imagPart z)) j = (z j).im
    rw [b.repr.apply_symm_apply, b.repr.apply_symm_apply]
    exact ⟨rfl, rfl⟩
  · intro x y j
    rfl
  · intro z
    have hRe : realPart (Complex.I • z) = -imagPart z := by
      apply lp.ext
      funext j
      change (Complex.I * z j).re = -(z j).im
      simp [Complex.mul_re]
    have hIm : imagPart (Complex.I • z) = realPart z := by
      apply lp.ext
      funext j
      change (Complex.I * z j).im = (z j).re
      simp [Complex.mul_im]
    change WithLp.toLp 2 (b.repr.symm (realPart (Complex.I • z)),
      b.repr.symm (imagPart (Complex.I • z))) =
      WithLp.toLp 2 (-b.repr.symm (imagPart z), b.repr.symm (realPart z))
    rw [hRe, hIm, map_neg]
  · intro j
    have hBasis : c j = lp.single 2 j (1 : ℂ) := c.repr_self j
    have hRe : realPart (c j) = lp.single 2 j (1 : ℝ) := by
      apply lp.ext
      funext k
      change (c j k).re = (lp.single 2 j (1 : ℝ) : RealSequence) k
      rw [hBasis]
      by_cases h : k = j <;> simp [lp.single_apply, h]
    have hIm : imagPart (c j) = 0 := by
      apply lp.ext
      funext k
      change (c j k).im = 0
      rw [hBasis]
      by_cases h : k = j <;> simp [lp.single_apply, h]
    change WithLp.toLp 2 (b.repr.symm (realPart (c j)), b.repr.symm (imagPart (c j))) =
      WithLp.toLp 2 (b j, 0)
    rw [hRe, hIm, b.repr_symm_single, map_zero]

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCommonComplexHilbertModesReadBothRealPhysicalColors
