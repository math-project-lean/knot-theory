import KnotHolonomy.ProofExecution20261113.S4NativeProjectedKernelChartFrames
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeProjectedDiracPrincipalSymbol

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B642:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_bb16174a593d_B642_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B642" then
    IO.FS.withFile "B642_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

set_option linter.unusedTactic false in
private theorem inverse_conformal_polarization (c : Bool) (x : E4) :
    let q := (conformalFactor x ^ 2)⁻¹
    let v := fun ξ : Fin 4 → ℝ =>
      ∑ i : Fin 4, ξ i • (q • nativeTangent c x (S4StereographicMetric.basis i))
    ∀ ξ η : Fin 4 → ℝ,
      roundInner (sphereMap c x) (v ξ) (v η) = q * ∑ i : Fin 4, ξ i * η i := by
  intro q v ξ η
  let T : E4 →ₗ[ℝ] TangentSpace (𝓡 4) (sphereMap c x) :=
    (mfderiv 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x).toLinearMap.comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toLinearMap
  have ht (ζ : Fin 4 → ℝ) : v ζ = nativeTangent c x (q • WithLp.toLp 2 ζ) := by
    have hb : (∑ i : Fin 4, ζ i • S4StereographicMetric.basis i : E4) = WithLp.toLp 2 ζ := by
      simpa only [EuclideanSpace.basisFun_repr, PiLp.toLp_apply, EuclideanSpace.basisFun_apply,
        S4StereographicMetric.basis] using
        (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (WithLp.toLp 2 ζ)
    calc
      v ζ = ∑ i : Fin 4, T (q • (ζ i • S4StereographicMetric.basis i)) := by
        apply Finset.sum_congr rfl
        intro i _
        change ζ i • (q • T (S4StereographicMetric.basis i)) =
          T (q • (ζ i • S4StereographicMetric.basis i))
        rw [map_smul, map_smul]
        exact smul_comm (ζ i) q _
      _ = nativeTangent c x (q • WithLp.toLp 2 ζ) := by
        change (∑ i : Fin 4, T (q • (ζ i • S4StereographicMetric.basis i))) =
          T (q • WithLp.toLp 2 ζ)
        rw [← map_sum, ← Finset.smul_sum, hb]
  rw [ht ξ, ht η, (native_metric c x _ _).2.2, real_inner_smul_left, real_inner_smul_right]
  have hinner : inner ℝ (WithLp.toLp 2 ξ : E4) (WithLp.toLp 2 η : E4) =
      ∑ i : Fin 4, ξ i * η i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  have hpos : 0 < conformalFactor x := conformalFactor_positive x
  dsimp only [q]
  field_simp [ne_of_gt hpos]

run_cmd recordBoundary "ACTUAL_ROUND_INVERSE_CONFORMAL_POLARIZATION"

private abbrev Column := Fin 2 × Fin 2
private abbrev Physical := EuclideanSpace ℂ Column

private def frameRead {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (cols : Column → X) : X →ₗ[ℂ] Physical :=
  (WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun i => (innerSL ℂ (cols i)).toLinearMap)

private def frameUnread {X : Type*} [AddCommGroup X] [Module ℂ X]
    (cols : Column → X) : Physical →ₗ[ℂ] X where
  toFun z := ∑ j : Column, z j • cols j
  map_add' z w := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private def linearFromAddSmul {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X → Y)
    (h : ∀ v w : X, ∀ r : ℝ, f (v + r • w) = f v + r • f w) : X →ₗ[ℝ] Y where
  toFun := f
  map_add' v w := by simpa only [one_smul] using h v w 1
  map_smul' r w := by
    have hz := h 0 0 1
    simp only [smul_zero, add_zero, one_smul] at hz
    have hf0 : f 0 = 0 := add_left_cancel
      (show f 0 + f 0 = f 0 + 0 by rw [add_zero]; exact hz.symm)
    simpa only [RingHom.id_apply, zero_add, hf0] using h 0 w r

private theorem read_preserves_tangent_linearity {T X Y : Type*}
    [AddCommGroup T] [Module ℝ T]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (act : T → X →ₗ[ℂ] Y) (read : Y →ₗ[ℂ] Physical)
    (scale : ℝ → Y → Y)
    (hCompatible : ∀ r z, read (scale r z) = r • read z)
    (hEvaluate : ∀ (v w : T) (r : ℝ) (z : X),
      act (v + r • w) z = act v z + scale r (act w z)) :
    ∀ (v w : T) (r : ℝ) (z : X),
      (read.comp (act (v + r • w))) z =
        (read.comp (act v)) z + r • (read.comp (act w)) z := by
  intro v w r z
  change read (act (v + r • w) z) = read (act v z) + r • read (act w z)
  rw [hEvaluate, map_add, hCompatible]

private theorem apply_clifford_columns {T X : Type*}
    [AddCommGroup T] [Module ℝ T] [AddCommGroup X] [Module ℂ X]
    (K : T → X →ₗ[ℂ] Physical)
    (hK : ∀ (v w : T) (r : ℝ) (z : X),
      K (v + r • w) z = K v z + r • K w z)
    (cols : Column → X) (t : Fin 4 → T) (ξ : Fin 4 → ℝ) (z : Physical) :
    (∑ i : Fin 4, ξ i • (∑ j : Column, z j • K (t i) (cols j))) =
      K (∑ i : Fin 4, ξ i • t i) (frameUnread cols z) := by
  let input := frameUnread cols z
  let V : T →ₗ[ℝ] Physical :=
    linearFromAddSmul (fun v => K v input) (fun v w r => hK v w r input)
  calc
    _ = ∑ i : Fin 4, ξ i • V (t i) := by
      apply Finset.sum_congr rfl
      intro i _
      change ξ i • (∑ j : Column, z j • K (t i) (cols j)) =
        ξ i • K (t i) (∑ j : Column, z j • cols j)
      simp only [map_sum, map_smul]
    _ = V (∑ i : Fin 4, ξ i • t i) := by simp only [map_sum, map_smul]

private def swapPair {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (toPlus toMinus : Z →ₗ[ℂ] Z) : WithLp 2 (Z × Z) →ₗ[ℂ] WithLp 2 (Z × Z) :=
  (WithLp.linearEquiv 2 ℂ (Z × Z)).symm.toLinearMap.comp
    ((((toPlus.comp (LinearMap.snd ℂ Z Z)).prod (toMinus.comp (LinearMap.fst ℂ Z Z)))).comp
      (WithLp.linearEquiv 2 ℂ (Z × Z)).toLinearMap)

private theorem projected_anticommutator {T X Y Z F : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup F] [Module ℂ F]
    (Kp : T → X →ₗ[ℂ] Y) (Km : T → Y →ₗ[ℂ] X) (κ : T → T → ℂ)
    (rp : X →ₗ[ℂ] Z) (rm : Y →ₗ[ℂ] Z) (sp : Z →ₗ[ℂ] X) (sm : Z →ₗ[ℂ] Y)
    (hsp : ∀ z, sp (rp z) = z) (hsm : ∀ z, sm (rm z) = z)
    (hrp : ∀ z, rp (sp z) = z) (hrm : ∀ z, rm (sm z) = z)
    (hp : ∀ a b z, Km a (Kp b z) + Km b (Kp a z) = κ a b • z)
    (hm : ∀ a b z, Kp a (Km b z) + Kp b (Km a z) = κ a b • z)
    (G : WithLp 2 (Z × Z) →ₗ[ℂ] F) (H : F →ₗ[ℂ] WithLp 2 (Z × Z))
    (P : F →ₗ[ℂ] F) (hHG : ∀ z, H (G z) = z) (hGH : ∀ z, G (H z) = P z) :
    let S := fun a : T =>
      swapPair (rp.comp ((Km a).comp sm)) (rm.comp ((Kp a).comp sp))
    let N := fun (a : T) (z : F) => G (S a (H z))
    ∀ a b z, N a (N b z) + N b (N a z) = κ a b • P z := by
  intro S N a b z
  have hpair (w : WithLp 2 (Z × Z)) : S a (S b w) + S b (S a w) = κ a b • w := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change rp (Km a (sm (rm (Kp b (sp (WithLp.ofLp w).1))))) +
        rp (Km b (sm (rm (Kp a (sp (WithLp.ofLp w).1))))) =
          κ a b • (WithLp.ofLp w).1
      rw [hsm, hsm, ← map_add, hp, map_smul, hrp]
    · change rm (Kp a (sp (rp (Km b (sm (WithLp.ofLp w).2))))) +
        rm (Kp b (sp (rp (Km a (sm (WithLp.ofLp w).2))))) =
          κ a b • (WithLp.ofLp w).2
      rw [hsp, hsp, ← map_add, hm, map_smul, hrm]
  change G (S a (H (G (S b (H z))))) + G (S b (H (G (S a (H z))))) =
    κ a b • P z
  rw [hHG, hHG, ← map_add, hpair, map_smul, hGH]

private theorem square_of_anticommutator {F : Type*}
    [AddCommGroup F] [Module ℂ F] (a z : F) (r : ℝ)
    (h : a + a = ((-2 : ℂ) * (r : ℂ)) • z) : a = (-(r : ℂ)) • z := by
  calc
    a = (2 : ℂ)⁻¹ • (a + a) := by
      rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    _ = _ := by
      rw [h, smul_smul]
      congr 1
      ring

run_cmd recordBoundary "COORDINATE_CLIFFORD_TRANSPORT_AND_PROJECTION_ALGEBRA"

set_option maxHeartbeats 450000 in
private theorem native_plus_linear_at
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (p : S4StereographicMetric.S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ)
    (z : TwistedPlus E p) :
    twistedCliffordPlus E p (v + r • w) z =
      twistedCliffordPlus E p v z + r • twistedCliffordPlus E p w z := by
  have h := twisted_clifford_real_tangent_linearity.1 E p v w r
  exact congrArg (fun f : TwistedPlus E p →L[ℂ] TwistedMinus E p => f z) h

run_cmd recordBoundary "ACTUAL_PLUS_VALUED_TANGENT_LINEARITY"

set_option maxHeartbeats 450000 in
set_option linter.unusedTactic false in
private theorem native_plus_column_sum
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (p : S4StereographicMetric.S4)
    (cp : Column → TwistedPlus E p) (rm : TwistedMinus E p →ₗ[ℂ] Physical)
    (t : Fin 4 → TangentSpace (𝓡 4) p) (ξ : Fin 4 → ℝ) (z : Physical) :
    (∑ i : Fin 4, ξ i • (∑ j : Column, z j • rm (twistedCliffordPlus E p (t i) (cp j)))) =
      rm (twistedCliffordPlus E p (∑ i : Fin 4, ξ i • t i) (frameUnread cp z)) := by
  let scale : ℝ → TwistedMinus E p → TwistedMinus E p := fun r w => r • w
  have hCompatible (r : ℝ) (w : TwistedMinus E p) :
      rm (scale r w) = r • rm w :=
    LinearMap.map_smul_of_tower rm r w
  run_tac do liftM (recordBoundary "PLUS_EXACT_READOUT_SCALAR_COMPATIBILITY")
  let act : TangentSpace (𝓡 4) p → TwistedPlus E p →ₗ[ℂ] TwistedMinus E p :=
    fun t => (twistedCliffordPlus E p t).toLinearMap
  have hEvaluate (v w : TangentSpace (𝓡 4) p) (r : ℝ) (z : TwistedPlus E p) :
      act (v + r • w) z = act v z + scale r (act w z) :=
    native_plus_linear_at E p v w r z
  have hCoordinate := read_preserves_tangent_linearity act rm scale hCompatible hEvaluate
  run_tac do liftM (recordBoundary "PLUS_ORIGINAL_EVALUATION_IN_COMPLEX_COORDINATES")
  exact apply_clifford_columns (fun t => rm.comp (act t)) hCoordinate cp t ξ z

run_cmd recordBoundary "ACTUAL_PLUS_LITERAL_COLUMN_SUM"

set_option maxHeartbeats 450000 in
private theorem native_minus_linear_at
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (p : S4StereographicMetric.S4) (v w : TangentSpace (𝓡 4) p) (r : ℝ)
    (z : TwistedMinus E p) :
    twistedCliffordMinus E p (v + r • w) z =
      twistedCliffordMinus E p v z + r • twistedCliffordMinus E p w z := by
  have h := twisted_clifford_real_tangent_linearity.2 E p v w r
  exact congrArg (fun f : TwistedMinus E p →L[ℂ] TwistedPlus E p => f z) h

run_cmd recordBoundary "ACTUAL_MINUS_VALUED_TANGENT_LINEARITY"

set_option maxHeartbeats 450000 in
set_option linter.unusedTactic false in
private theorem native_minus_column_sum
    (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4)
    (p : S4StereographicMetric.S4)
    (cm : Column → TwistedMinus E p) (rp : TwistedPlus E p →ₗ[ℂ] Physical)
    (t : Fin 4 → TangentSpace (𝓡 4) p) (ξ : Fin 4 → ℝ) (z : Physical) :
    (∑ i : Fin 4, ξ i • (∑ j : Column, z j • rp (twistedCliffordMinus E p (t i) (cm j)))) =
      rp (twistedCliffordMinus E p (∑ i : Fin 4, ξ i • t i) (frameUnread cm z)) := by
  let scale : ℝ → TwistedPlus E p → TwistedPlus E p := fun r w => r • w
  have hCompatible (r : ℝ) (w : TwistedPlus E p) :
      rp (scale r w) = r • rp w :=
    LinearMap.map_smul_of_tower rp r w
  run_tac do liftM (recordBoundary "MINUS_EXACT_READOUT_SCALAR_COMPATIBILITY")
  let act : TangentSpace (𝓡 4) p → TwistedMinus E p →ₗ[ℂ] TwistedPlus E p :=
    fun t => (twistedCliffordMinus E p t).toLinearMap
  have hEvaluate (v w : TangentSpace (𝓡 4) p) (r : ℝ) (z : TwistedMinus E p) :
      act (v + r • w) z = act v z + scale r (act w z) :=
    native_minus_linear_at E p v w r z
  have hCoordinate := read_preserves_tangent_linearity act rp scale hCompatible hEvaluate
  run_tac do liftM (recordBoundary "MINUS_ORIGINAL_EVALUATION_IN_COMPLEX_COORDINATES")
  exact apply_clifford_columns (fun t => rp.comp (act t)) hCoordinate cm t ξ z

run_cmd recordBoundary "ACTUAL_MINUS_LITERAL_COLUMN_SUM"

set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
theorem same_native_projected_dirac_symbol_has_the_original_round_clifford_square :
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
let VP := TwistedPlus E;
let VM := TwistedMinus E;
∀ n : ℕ,
  let C := EuclideanSpace ℂ (Fin n);
  let F := EuclideanSpace ℂ (Fin (n+n));
  ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
    (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P : S4 → F →L[ℂ] F),
    (∀ p z, JP p (IP p z) = z) → (∀ p z, JM p (IM p z) = z) →
    (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP p (JP p y),IM p (JM p z)))) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
      (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) →
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) →
    ∀ (a b : S4) (c : Bool),
      let Uplus := S4LocalTwistedCharts.plusBase E a b;
      let Uminus := S4LocalTwistedCharts.minusBase E a b;
      let O := sphereMap c ⁻¹' (Uplus ∩ Uminus);
      let B := Fin 2 × Fin 2;
      let C₄ := EuclideanSpace ℂ B;
      let p := sphereMap c;
      let cp := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let cm := fun (j : B) (y : S4) =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ y (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 y);
      let coordP := fun (y : S4) (z : TwistedPlus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cp j y) z) : C₄);
      let coordM := fun (y : S4) (z : TwistedMinus E y) =>
        (WithLp.toLp 2 (fun j : B => inner ℂ (cm j y) z) : C₄);
      let invP := fun (y : S4) (z : C₄) => ∑ j : B, z j • cp j y;
      let invM := fun (y : S4) (z : C₄) => ∑ j : B, z j • cm j y;
      let Pair := WithLp 2 (C₄ × C₄);
      IsOpen O ∧
      ∃ (G : E4 → Pair →L[ℂ] F) (H : E4 → F →L[ℂ] Pair),
        ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ H O ∧
        (∀ x ∈ O, ∀ z w : C₄, G x (WithLp.toLp 2 (z,w)) =
          Xi (WithLp.toLp 2 (IP (p x) (invP (p x) z), IM (p x) (invM (p x) w)))) ∧
        (∀ x ∈ O, ∀ z w : C, H x (Xi (WithLp.toLp 2 (z,w))) =
          WithLp.toLp 2 (coordP (p x) (JP (p x) z), coordM (p x) (JM (p x) w))) ∧
        (∀ x ∈ O, ∀ v : Pair, H x (G x v) = v) ∧
        (∀ x ∈ O, ∀ v : F, G x (H x v) = P (p x) v) ∧
        (∀ x ∈ O, ∀ (z : VP (p x)) (w : VM (p x)),
          G x (WithLp.toLp 2 (coordP (p x) z,coordM (p x) w)) =
            Xi (WithLp.toLp 2 (IP (p x) z,IM (p x) w))) ∧
        ∀ x ∈ O,
          let q := (conformalFactor x ^ 2)⁻¹
          let Y := fun i : Fin 4 => nativeTangent c x (S4StereographicMetric.basis i)
          let v := fun ξ : Fin 4 → ℝ => ∑ i : Fin 4, ξ i • (q • Y i)
          let Ap := fun (i : Fin 4) (z : C₄) =>
            ∑ j : B, z j • coordM (p x)
              (twistedCliffordPlus E (p x) (q • Y i) (cp j (p x)))
          let Am := fun (i : Fin 4) (z : C₄) =>
            ∑ j : B, z j • coordP (p x)
              (twistedCliffordMinus E (p x) (q • Y i) (cm j (p x)))
          let M := fun (ξ : Fin 4 → ℝ) (z : F) =>
            let u := WithLp.ofLp (H x z)
            G x (WithLp.toLp 2
              (∑ i : Fin 4, ξ i • Am i u.2,
               ∑ i : Fin 4, ξ i • Ap i u.1))
          (∀ ξ η : Fin 4 → ℝ,
            roundInner (p x) (v ξ) (v η) = q * (∑ i : Fin 4, ξ i * η i)) ∧
          (∀ (ξ η : Fin 4 → ℝ) (z : F),
            M ξ (M η z) + M η (M ξ z) =
              ((-2 : ℂ) * (roundInner (p x) (v ξ) (v η) : ℂ)) • P (p x) z) ∧
          ∀ (ξ : Fin 4 → ℝ) (z : F),
            M ξ (M ξ z) = -(q * (∑ i : Fin 4, ξ i ^ 2) : ℝ) • P (p x) z := by
  intro S4 E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro VP VM n C F IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm
    a b c Uplus Uminus O B C₄ p cp cm coordP coordM invP invM Pair
  obtain ⟨hOpen, G, H, hGSmooth, hHSmooth, hG, hH, hHG, hGH, hGFields⟩ :=
    S4NativeProjectedKernelChartFrames.same_native_projection_has_smooth_two_way_physical_chart_coordinates
      E n IP IM JP JM Xi P hJP hJM hP hIPSm hIMSm hJPSm hJMSm a b c
  run_tac do liftM (recordBoundary "SAME_ACTUAL_B628_G_H_AND_P_SELECTED")
  refine ⟨hOpen, G, H, hGSmooth, hHSmooth, hG, hH, hHG, hGH, hGFields, ?_⟩
  intro x hx q Y v Ap Am M
  have hMetric (ξ η : Fin 4 → ℝ) :
      roundInner (p x) (v ξ) (v η) = q * (∑ i : Fin 4, ξ i * η i) :=
    inverse_conformal_polarization c x ξ η
  let rp : VP (p x) →ₗ[ℂ] Physical := frameRead (fun j => cp j (p x))
  let rm : VM (p x) →ₗ[ℂ] Physical := frameRead (fun j => cm j (p x))
  let sp : Physical →ₗ[ℂ] VP (p x) := frameUnread (fun j => cp j (p x))
  let sm : Physical →ₗ[ℂ] VM (p x) := frameUnread (fun j => cm j (p x))
  have hColumnsP := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 (p x) hx.1
  have hColumnsM := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 (p x) hx.2
  have hsp (z : VP (p x)) : sp (rp z) = z := (hColumnsP.2 z).1
  have hsm (z : VM (p x)) : sm (rm z) = z := (hColumnsM.2 z).1
  have hrp (z : Physical) : rp (sp z) = z := by
    apply PiLp.ext
    intro i
    change inner ℂ (cp i (p x)) (∑ j : Column, z j • cp j (p x)) = z i
    exact hColumnsP.1.inner_right_fintype (fun j => z j) i
  have hrm (z : Physical) : rm (sm z) = z := by
    apply PiLp.ext
    intro i
    change inner ℂ (cm i (p x)) (∑ j : Column, z j • cm j (p x)) = z i
    exact hColumnsM.1.inner_right_fintype (fun j => z j) i
  run_tac do liftM (recordBoundary "SAME_B227_BASIS_AND_LITERAL_COLUMN_READOUTS")
  let T := TangentSpace (𝓡 4) (p x)
  let Kp : T → VP (p x) →L[ℂ] VM (p x) := twistedCliffordPlus E (p x)
  let Km : T → VM (p x) →L[ℂ] VP (p x) := twistedCliffordMinus E (p x)
  have hAp (ξ : Fin 4 → ℝ) (z : C₄) :
      (∑ i : Fin 4, ξ i • Ap i z) = rm (Kp (v ξ) (sp z)) :=
    native_plus_column_sum E (p x) (fun j => cp j (p x)) rm (fun i => q • Y i) ξ z
  run_tac do liftM (recordBoundary "PLUS_COLUMNS_MATCH_ACTUAL_SYMBOL")
  have hAm (ξ : Fin 4 → ℝ) (z : C₄) :
      (∑ i : Fin 4, ξ i • Am i z) = rp (Km (v ξ) (sm z)) :=
    native_minus_column_sum E (p x) (fun j => cm j (p x)) rp (fun i => q • Y i) ξ z
  run_tac do liftM (recordBoundary "MINUS_COLUMNS_MATCH_ACTUAL_SYMBOL")
  let kp (t : T) := (Kp t).toLinearMap
  let km (t : T) := (Km t).toLinearMap
  let S (t : T) := swapPair (rp.comp ((km t).comp sm)) (rm.comp ((kp t).comp sp))
  have hM (ξ : Fin 4 → ℝ) (z : F) : M ξ z = G x (S (v ξ) (H x z)) := by
    change G x (WithLp.toLp 2 (∑ i : Fin 4, ξ i • Am i (WithLp.ofLp (H x z)).2,
        ∑ i : Fin 4, ξ i • Ap i (WithLp.ofLp (H x z)).1)) =
      G x (S (v ξ) (H x z))
    calc
      _ = G x (WithLp.toLp 2 (rp (Km (v ξ) (sm (WithLp.ofLp (H x z)).2)),
          rm (Kp (v ξ) (sp (WithLp.ofLp (H x z)).1)))) := by rw [hAm, hAp]
      _ = _ := rfl
  run_tac do liftM (recordBoundary "LITERAL_B625_SYMBOL_IS_THE_SAME_CHIRAL_ACTION")
  let κ : T → T → ℂ := fun a b => (-2 : ℂ) * (roundInner (p x) a b : ℂ)
  have hp (a b : T) (z : VP (p x)) : km a (kp b z) + km b (kp a z) = κ a b • z :=
    twisted_clifford_relations.1 E (p x) a b z
  have hm (a b : T) (z : VM (p x)) : kp a (km b z) + kp b (km a z) = κ a b • z :=
    twisted_clifford_relations.2 E (p x) a b z
  have hProject :=
    projected_anticommutator kp km κ rp rm sp sm hsp hsm hrp hrm hp hm
      (G x).toLinearMap (H x).toLinearMap (P (p x)).toLinearMap (hHG x hx) (hGH x hx)
  have hAnti (ξ η : Fin 4 → ℝ) (z : F) :
      M ξ (M η z) + M η (M ξ z) =
        ((-2 : ℂ) * (roundInner (p x) (v ξ) (v η) : ℂ)) • P (p x) z := by
    simp only [hM]
    exact hProject (v ξ) (v η) z
  refine ⟨hMetric, hAnti, ?_⟩
  intro ξ z
  have hs := square_of_anticommutator (M ξ (M ξ z)) (P (p x) z)
    (roundInner (p x) (v ξ) (v ξ)) (hAnti ξ ξ z)
  rw [hMetric ξ ξ] at hs
  have hsquares : (∑ i : Fin 4, ξ i ^ 2) = ∑ i : Fin 4, ξ i * ξ i := by
    simp only [pow_two]
  rw [hsquares]
  refine hs.trans ?_
  rw [← Complex.ofReal_neg]
  exact algebraMap_smul ℂ (-(q * ∑ i : Fin 4, ξ i * ξ i) : ℝ) (P (p x) z)

run_cmd recordBoundary "SAME_ACTUAL_PROJECTED_CLIFFORD_SQUARE_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeProjectedDiracPrincipalSymbol
