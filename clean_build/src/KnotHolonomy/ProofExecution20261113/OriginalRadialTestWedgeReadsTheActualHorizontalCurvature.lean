import KnotHolonomy.ProofExecution20261113.OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped Topology ContDiff MeasureTheory ENNReal Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalNativeRelativeCurvatureHasItsGlobalCompactTestStokes
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 9500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRadialTestWedgeReadsTheActualHorizontalCurvature

universe u

private theorem signed_slots (omega : ℝ) (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (x y r s F : ℝ) (D T : Fin 4 → ℝ) :
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    D 0 = 0 → D 1 = 0 →
    D 2 = s * x / r → D 3 = s * y / r →
    (∀ i : Fin 4,
      let α := i.removeNth a
      let β := fun j k : Fin 3 => f (i.succAbove j) (i.succAbove k)
      T i =
        -(1 / (4 * Real.pi ^ 2)) * (α 0 * β 1 2 - α 1 * β 0 2 + α 2 * β 0 1)) →
    (∑ i : Fin 4, ((-1 : ℤ)^i.val) • (D i • T i)) =
      omega / (4 * Real.pi ^ 2) * (s / r) * F := by
  intro hr hrad h01 hzero ha2 ha3 h0 h1 h2 h3 hT
  have hT2 : T 2 = -(1 / (4 * Real.pi ^ 2)) *
      (a 0 * f 1 3 - a 1 * f 0 3 + a 3 * f 0 1) := hT 2
  have hT3 : T 3 = -(1 / (4 * Real.pi ^ 2)) *
      (a 0 * f 1 2 - a 1 * f 0 2 + a 2 * f 0 1) := hT 3
  rw [Fin.sum_univ_four, h0, h1, h2, h3, hT2, hT3, h01, ha2, ha3,
    hzero 1 3 (by decide) (by decide), hzero 0 3 (by decide) (by decide),
    hzero 1 2 (by decide) (by decide), hzero 0 2 (by decide) (by decide)]
  norm_num [zsmul_eq_mul, smul_eq_mul]
  field_simp [hr.ne', Real.pi_ne_zero]
  linear_combination omega * s * F * hrad

theorem the_radial_test_wedge_reads_the_actual_horizontal_curvature :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (p : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) p)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) (x y r s F : ℝ),
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ p (w 0) = 0 → mvfderiv (𝓡 4) ψ p (w 1) = 0 →
    mvfderiv (𝓡 4) ψ p (w 2) = s * x / r → mvfderiv (𝓡 4) ψ p (w 3) = s * y / r →
    (∀ i : Fin 4,
      let α := i.removeNth a
      let β := fun j k : Fin 3 => f (i.succAbove j) (i.succAbove k)
      originalGlobalNativeRelativeThreeForm S.bundle A B p (i.removeNth w) =
        -(1 / (4 * Real.pi ^ 2)) * (α 0 * β 1 2 - α 1 * β 0 2 + α 2 * β 0 1)) →
    nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F := by
  intro K d ν omega S A B ψ p w a f x y r s F hr hrad h01 hz ha2 ha3 h0 h1 h2 h3 hT
  rw [native_differential_wedge_apply]
  exact signed_slots omega a f x y r s F (fun i => mvfderiv (𝓡 4) ψ p (w i))
    (fun i => originalGlobalNativeRelativeThreeForm S.bundle A B p (i.removeNth w))
    hr hrad h01 hz ha2 ha3 h0 h1 h2 h3 hT

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (A B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (ψ : ASDGeometry.Complement S.completion → ℝ) (p : ASDGeometry.Complement S.completion)
    (w : Fin 4 → TangentSpace (𝓡 4) p)
    (a : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ) (x y r s F : ℝ),
    0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
    f 0 1 = F → (∀ i j, i < j → 2 ≤ j → f i j = 0) →
    a 2 = omega * y / r ^ 2 → a 3 = -(omega * x / r ^ 2) →
    mvfderiv (𝓡 4) ψ p (w 0) = 0 → mvfderiv (𝓡 4) ψ p (w 1) = 0 →
    mvfderiv (𝓡 4) ψ p (w 2) = s * x / r → mvfderiv (𝓡 4) ψ p (w 3) = s * y / r →
    (∀ i : Fin 4,
      let α := i.removeNth a
      let β := fun j k : Fin 3 => f (i.succAbove j) (i.succAbove k)
      originalGlobalNativeRelativeThreeForm S.bundle A B p (i.removeNth w) =
        -(1 / (4 * Real.pi ^ 2)) * (α 0 * β 1 2 - α 1 * β 0 2 + α 2 * β 0 1)) →
    nativeDifferentialWedgedWithRelative S A B ψ p w =
      omega / (4 * Real.pi ^ 2) * (s / r) * F := the_radial_test_wedge_reads_the_actual_horizontal_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRadialTestWedgeReadsTheActualHorizontalCurvature
