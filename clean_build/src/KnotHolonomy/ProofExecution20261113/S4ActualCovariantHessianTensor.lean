import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

noncomputable section
open Set Filter Function Manifold Module _root_.Topology KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric Bundle
open scoped _root_.Topology BigOperators Pointwise Manifold ContDiff InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualCovariantHessianTensor

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  IO.eprintln s!"B699:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private theorem firstJet_mdifferentiableAt
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : S4 → Type v} [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (D : CovariantDerivative (𝓡 4) F V)
    (hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞)
    (σ : (x : S4) → V x)
    (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' F x (σ x)))
    {Y : S4NativeProjectedConnection.NativeVectorField} {p : S4}
    (hY : S4NativeProjectedConnection.FieldMDiffAt Y p) :
    MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
      (fun x : S4 => Bundle.TotalSpace.mk' F x (D σ x (Y x))) p := by
  have hJet : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,E4 →L[ℝ] F)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' (E4 →L[ℝ] F) x (D σ x)) := by
    apply contMDiffOn_univ.mp
    apply hD.contMDiff.contMDiff
    simpa using hσ.contMDiffOn
  exact ((hJet p).mdifferentiableAt (by simp)).clm_bundle_apply hY

run_cmd recordBoundary "FIRST_JET_MANIFOLD_DIFFERENTIABILITY"

set_option maxHeartbeats 900000 in
private theorem tensor_of_roundConnection :
  ∀ (roundConn : CovariantDerivative (𝓡 4) E4 (TangentSpace (𝓡 4) : S4 → Type)),
    (∀ (X Y : S4NativeProjectedConnection.NativeVectorField) (p : S4),
      S4NativeProjectedConnection.FieldMDiffAt X p →
      S4NativeProjectedConnection.FieldMDiffAt Y p →
      roundConn Y p (X p) - roundConn X p (Y p) =
        _root_.VectorField.mlieBracket (𝓡 4) X Y p) →
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : S4 → Type v) [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (D : CovariantDerivative (𝓡 4) F V),
    CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
  ∀ (σ : (x : S4) → V x),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' F x (σ x)) →
  let W := S4NativeProjectedConnection.NativeVectorField;
  let nablaRound := roundConn;
  let η := fun (Y : W) (x : S4) => D σ x (Y x);
  ∀ p : S4,
    ∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] V p,
    (∀ (X Y : W),
      S4NativeProjectedConnection.FieldMDiffAt X p →
      S4NativeProjectedConnection.FieldMDiffAt Y p →
      H (X p) (Y p) = D (η Y) p (X p) - D σ p (nablaRound Y p (X p))) ∧
    (∀ (X Y : W),
      S4NativeProjectedConnection.FieldMDiffAt X p →
      S4NativeProjectedConnection.FieldMDiffAt Y p →
      H (X p) (Y p) - H (Y p) (X p) =
        D (η Y) p (X p) - D (η X) p (Y p) -
          D σ p (_root_.VectorField.mlieBracket (𝓡 4) X Y p))
 := by
  intro roundConn roundTorsionFree F _ _ V _ _ _ _ _ _ _ _ D hD σ hσ
  dsimp only
  intro p
  let W := S4NativeProjectedConnection.NativeVectorField
  let η (Y : W) (x : S4) := D σ x (Y x)
  let Φ (X Y : W) : V p :=
    D (η Y) p (X p) - D σ p (roundConn Y p (X p))
  have hη {Y : W} (hY : S4NativeProjectedConnection.FieldMDiffAt Y p) :
      MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F))
        (fun x : S4 => Bundle.TotalSpace.mk' F x (η Y x)) p :=
    firstJet_mdifferentiableAt D hD σ hσ hY
  have hLeft (Y : W) (_hY : S4NativeProjectedConnection.FieldMDiffAt Y p) :
      TensorialAt (𝓡 4) E4 (fun X : W => Φ X Y) p := by
    constructor
    · intro f X _ _
      change
        D (η Y) p (f p • X p) -
          D σ p (roundConn Y p (f p • X p)) =
        f p • (D (η Y) p (X p) -
          D σ p (roundConn Y p (X p)))
      rw [map_smul, map_smul, map_smul, smul_sub]
    · intro X Z _ _
      change
        D (η Y) p (X p + Z p) -
          D σ p (roundConn Y p (X p + Z p)) =
        Φ X Y + Φ Z Y
      unfold Φ
      rw [map_add, map_add, map_add]
      abel
  have hRight (X : W) (_hX : S4NativeProjectedConnection.FieldMDiffAt X p) :
      TensorialAt (𝓡 4) E4 (Φ X) p := by
    constructor
    · intro f Y hf hY
      have hηsmul : η (f • Y) = f • η Y := by
        funext x
        exact (D σ x).map_smul (f x) (Y x)
      have hDsmul := D.isCovariantDerivativeOnUniv.leibniz (hη hY) hf (Set.mem_univ p)
      have hRoundSmul :=
        roundConn.isCovariantDerivativeOnUniv.leibniz
          hY hf (Set.mem_univ p)
      unfold Φ
      rw [hηsmul, hDsmul, hRoundSmul]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_sub]
      change _ + _ • η Y p - (_ + _ • η Y p) = _
      abel
    · intro Y Z hY hZ
      have hηadd : η (Y + Z) = η Y + η Z := by
        funext x
        exact (D σ x).map_add (Y x) (Z x)
      have hDadd : D (η Y + η Z) p = D (η Y) p + D (η Z) p :=
        D.isCovariantDerivativeOnUniv.add (hη hY) (hη hZ) (Set.mem_univ p)
      have hRoundAdd : roundConn (Y + Z) p =
          roundConn Y p +
            roundConn Z p :=
        roundConn.isCovariantDerivativeOnUniv.add
          hY hZ (Set.mem_univ p)
      unfold Φ
      rw [hηadd, hDadd, hRoundAdd]
      simp only [add_apply, map_add]
      abel
  let H := TensorialAt.mkHom₂ Φ p hLeft hRight
  have hEval (X Y : W) (hX : S4NativeProjectedConnection.FieldMDiffAt X p)
      (hY : S4NativeProjectedConnection.FieldMDiffAt Y p) :
      H (X p) (Y p) = Φ X Y :=
    TensorialAt.mkHom₂_apply hLeft hRight hX hY
  refine ⟨H, hEval, ?_⟩
  intro X Y hX hY
  rw [hEval X Y hX hY, hEval Y X hY hX]
  change Φ X Y - Φ Y X =
    D (η Y) p (X p) - D (η X) p (Y p) -
      D σ p (_root_.VectorField.mlieBracket (𝓡 4) X Y p)
  have hTorsion := roundTorsionFree X Y p hX hY
  unfold Φ
  rw [← hTorsion, map_sub]
  abel

run_cmd recordBoundary "BILINEAR_TENSOR_AND_TORSION_REDUCTION"

theorem the_same_covariant_hessian_is_a_native_bilinear_tensor_with_its_curvature_skew_part :
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : S4 → Type v) [TopologicalSpace (Bundle.TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (D : CovariantDerivative (𝓡 4) F V),
    CovariantDerivative.ContMDiffCovariantDerivative D ∞ →
  ∀ (σ : (x : S4) → V x),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun x : S4 => Bundle.TotalSpace.mk' F x (σ x)) →
  let W := S4NativeProjectedConnection.NativeVectorField;
  let nablaRound := S4NativeProjectedConnection.projectedConnection;
  let η := fun (Y : W) (x : S4) => D σ x (Y x);
  ∀ p : S4,
    ∃ H : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) p →L[ℝ] V p,
    (∀ (X Y : W),
      S4NativeProjectedConnection.FieldMDiffAt X p →
      S4NativeProjectedConnection.FieldMDiffAt Y p →
      H (X p) (Y p) = D (η Y) p (X p) - D σ p (nablaRound Y p (X p))) ∧
    (∀ (X Y : W),
      S4NativeProjectedConnection.FieldMDiffAt X p →
      S4NativeProjectedConnection.FieldMDiffAt Y p →
      H (X p) (Y p) - H (Y p) (X p) =
        D (η Y) p (X p) - D (η X) p (Y p) -
          D σ p (_root_.VectorField.mlieBracket (𝓡 4) X Y p))
 := tensor_of_roundConnection S4NativeProjectedConnection.projectedConnection
      S4NativeProjectedConnection.round_torsion_free

run_cmd recordBoundary "ACTUAL_TENSOR_AND_CURVATURE_SKEW"

end KnotHolonomy.ProofExecution20261113.S4ActualCovariantHessianTensor
