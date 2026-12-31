import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSquareProjectedCurvature
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns

noncomputable section
open Set Function Filter Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4TwistedClifford KnotHolonomy.ProofExecution20261113.S4StereographicMetric MeasureTheory
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4ActualChiralGaugeCliffordPotentialInUnitaryColumns

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B710:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_67b4cc93de12_B710_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"


private abbrev S4 := S4StereographicMetric.S4
private abbrev GaugeModel := ASDSectors.SU2Model
private abbrev SpinMatrix := S4NativeClifford.M
private abbrev AmbientTensor := H4 ⊗[ℂ] GaugeModel
private abbrev ColumnIndex := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ ColumnIndex

private theorem matrix_native_product_apply (m n : SpinMatrix) (z : H4) :
    Matrix.toEuclideanLin (m * n) z =
      S4NativeSpinBundles.act m (S4NativeSpinBundles.act n z) := by
  change Matrix.toLpLin 2 2 (m * n) z = _
  rw [Matrix.toLpLin_mul_same]
  simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, S4ProjectorFrames.pact]

private theorem chart_embedding_and_gauge
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (b p : S4)
    (hp : p ∈ (S4LocalTwistedCharts.fundamentalChart E b).baseSet)
    (P : Submodule ℂ H4) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    let e := S4LocalTwistedCharts.fundamentalChart E b
    let phi := (e.continuousLinearMapAt ℂ p).toLinearMap
    let act := (S4NativeSpinBundles.matrixActionComplex M).toLinearMap
    let back := (e.symmL ℂ p).toLinearMap
    let gauge := back.comp (act.comp phi)
    let embed : P ⊗[ℂ] E.Fiber p →ₗ[ℂ] AmbientTensor := TensorProduct.map P.subtype phi
    Function.Injective embed ∧
      ∀ z, embed (TensorProduct.map LinearMap.id gauge z) =
        TensorProduct.map LinearMap.id act (embed z) := by
  intro e phi act back gauge embed
  have hLeft : back.comp phi = LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact e.symmL_continuousLinearMapAt hp z
  have hRight : phi.comp back = LinearMap.id := by
    apply LinearMap.ext
    intro z
    exact e.continuousLinearMapAt_symmL hp z
  constructor
  · obtain ⟨r, hr⟩ := P.subtype.exists_leftInverse_of_injective P.ker_subtype
    have hRetract : Function.LeftInverse (TensorProduct.map r back) embed := by
      intro z
      change TensorProduct.map r back (TensorProduct.map P.subtype phi z) = z
      simp only [TensorProduct.map_map, hr, hLeft, TensorProduct.map_id, LinearMap.id_apply]
    exact hRetract.injective
  · intro z
    have hGauge : phi.comp gauge = act.comp phi := by
      change phi.comp (back.comp (act.comp phi)) = _
      rw [← LinearMap.comp_assoc, hRight, LinearMap.id_comp]
    change TensorProduct.map P.subtype phi (TensorProduct.map LinearMap.id gauge z) =
      TensorProduct.map LinearMap.id act (TensorProduct.map P.subtype phi z)
    simp only [TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, hGauge]

run_cmd recordBoundary "ORIGINAL_FUNDAMENTAL_CHART_INVERSE_AND_INJECTIVE_TENSOR_EMBEDDING"

private theorem continuous_action_in_columns {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (col : ColumnIndex → F) (act : F →ₗ[ℂ] F)
    (hRepr : ∀ z : F, (∑ j, inner ℂ (col j) z • col j) = z) :
    let coord := fun z : F => (WithLp.toLp 2 (fun j => inner ℂ (col j) z) : Coordinates)
    let un := fun z : Coordinates => ∑ j : ColumnIndex, z j • col j
    ∃ L : Coordinates →L[ℂ] Coordinates,
      (∀ z : Coordinates, L z = coord (act (un z))) ∧
      (∀ z : F, un (L (coord z)) = act z) := by
  intro coord un
  let R : F →ₗ[ℂ] Coordinates :=
    (WithLp.linearEquiv 2 ℂ (ColumnIndex → ℂ)).symm.toLinearMap.comp
      (LinearMap.pi (fun j => (innerSL ℂ (col j)).toLinearMap))
  let U : Coordinates →ₗ[ℂ] F :=
    { toFun := un
      map_add' := fun z w => by
        change (∑ j : ColumnIndex, (z + w) j • col j) =
          (∑ j : ColumnIndex, z j • col j) + ∑ j : ColumnIndex, w j • col j
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z => by
        change (∑ j : ColumnIndex, (r • z) j • col j) = r • ∑ j : ColumnIndex, z j • col j
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  let L := (R.comp (act.comp U)).toContinuousLinearMap
  have hUR (z : F) : U (R z) = z := hRepr z
  refine ⟨L, (fun _ => rfl), ?_⟩
  intro z
  change U (R (act (U (R z)))) = act z
  rw [hUR, hUR]

run_cmd recordBoundary "BOUNDED_ACTION_FROM_THE_LITERAL_UNITARY_READBACK"

private theorem embed_doublePlus
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p)
    (phi : E.Fiber p →ₗ[ℂ] GaugeModel) (z : TwistedPlus E p) :
    let embed : TwistedPlus E p →ₗ[ℂ] AmbientTensor :=
      TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype phi
    embed (S4TwistedClifford.twistedCliffordMinus E p v
      (S4TwistedClifford.twistedCliffordPlus E p w z)) =
      TensorProduct.map (Matrix.toEuclideanLin
        (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
        LinearMap.id (embed z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
    rw [S4TwistedClifford.twisted_clifford_tmul.1, S4TwistedClifford.twisted_clifford_tmul.2]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    change ((S4NativeSpinBundles.nativeCliffordMinus p v
        (S4NativeSpinBundles.nativeCliffordPlus p w s) : H4) ⊗ₜ[ℂ] phi t) =
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v *
        S4NativeClifford.nativeClifford p w) (s : H4)) ⊗ₜ[ℂ] phi t
    apply congrArg (fun h : H4 => h ⊗ₜ[ℂ] phi t)
    rw [(S4NativeSpinBundles.nativeClifford_action_values p v).2,
      (S4NativeSpinBundles.nativeClifford_action_values p w).1]
    exact (matrix_native_product_apply (S4NativeClifford.nativeClifford p v)
      (S4NativeClifford.nativeClifford p w) (s : H4)).symm
  | add s t hs ht =>
    simp only [map_add, hs, ht]

private theorem embed_doubleMinus
    (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (v w : TangentSpace (𝓡 4) p)
    (phi : E.Fiber p →ₗ[ℂ] GaugeModel) (z : TwistedMinus E p) :
    let embed : TwistedMinus E p →ₗ[ℂ] AmbientTensor :=
      TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype phi
    embed (S4TwistedClifford.twistedCliffordPlus E p v
      (S4TwistedClifford.twistedCliffordMinus E p w z)) =
      TensorProduct.map (Matrix.toEuclideanLin
        (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
        LinearMap.id (embed z) := by
  dsimp only
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
    rw [S4TwistedClifford.twisted_clifford_tmul.2, S4TwistedClifford.twisted_clifford_tmul.1]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    change ((S4NativeSpinBundles.nativeCliffordPlus p v
        (S4NativeSpinBundles.nativeCliffordMinus p w s) : H4) ⊗ₜ[ℂ] phi t) =
      (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v *
        S4NativeClifford.nativeClifford p w) (s : H4)) ⊗ₜ[ℂ] phi t
    apply congrArg (fun h : H4 => h ⊗ₜ[ℂ] phi t)
    rw [(S4NativeSpinBundles.nativeClifford_action_values p v).1,
      (S4NativeSpinBundles.nativeClifford_action_values p w).2]
    exact (matrix_native_product_apply (S4NativeClifford.nativeClifford p v)
      (S4NativeClifford.nativeClifford p w) (s : H4)).symm
  | add s t hs ht =>
    simp only [map_add, hs, ht]

run_cmd recordBoundary "LITERAL_DOUBLE_CLIFFORD_ON_THE_ACTUAL_TENSOR"

set_option linter.unusedTactic false in
theorem the_same_plus_gauge_clifford_action_is_read_in_its_actual_unitary_columns :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b p : S4StereographicMetric.S4), p ∈ S4LocalTwistedCharts.plusBase E a b →
∀ (v w : TangentSpace (𝓡 4) p) (M : Matrix (Fin 2) (Fin 2) ℂ),
let e := S4LocalTwistedCharts.fundamentalChart E b;
let phi := (e.continuousLinearMapAt ℂ p).toLinearMap;
let gauge : E.Fiber p →ₗ[ℂ] E.Fiber p := (e.symmL ℂ p).toLinearMap.comp ((S4NativeSpinBundles.matrixActionComplex M).toLinearMap.comp phi);
let embed : TwistedPlus E p →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)).subtype phi;
let action := fun z : TwistedPlus E p =>
  S4TwistedClifford.twistedCliffordMinus E p v
    (S4TwistedClifford.twistedCliffordPlus E p w (TensorProduct.map LinearMap.id gauge z));
let B := Fin 2 × Fin 2;
let C := EuclideanSpace ℂ B;
let col := fun j : B =>
  ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let coord := fun z : TwistedPlus E p => (WithLp.toLp 2 (fun j : B => inner ℂ (col j) z) : C);
let un := fun z : C => ∑ j : B, z j • col j;
Function.Injective embed ∧
(∀ σ : TwistedPlus E p, embed (action σ) =
  TensorProduct.map (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
    (S4NativeSpinBundles.matrixActionComplex M).toLinearMap (embed σ)) ∧
∃ L : C →L[ℂ] C,
  (∀ z : C, L z = coord (action (un z))) ∧
  (∀ σ : TwistedPlus E p, un (L (coord σ)) = action σ)
:= by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp v w M e phi gauge embed action B C col coord un
  have hEmbed := chart_embedding_and_gauge E b p hp.2
    (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pplus p)) M
  have hAmbient (z : TwistedPlus E p) :
      embed (action z) =
        TensorProduct.map (Matrix.toEuclideanLin
          (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
          (S4NativeSpinBundles.matrixActionComplex M).toLinearMap (embed z) := by
    change embed (S4TwistedClifford.twistedCliffordMinus E p v
      (S4TwistedClifford.twistedCliffordPlus E p w (TensorProduct.map LinearMap.id gauge z))) = _
    rw [embed_doublePlus E p v w phi (TensorProduct.map LinearMap.id gauge z)]
    change TensorProduct.map _ (LinearMap.id : GaugeModel →ₗ[ℂ] GaugeModel)
      (embed (TensorProduct.map LinearMap.id gauge z)) = _
    rw [show embed (TensorProduct.map LinearMap.id gauge z) = _ from hEmbed.2 z]
    rw [TensorProduct.map_map]
    simp only [LinearMap.comp_id, LinearMap.id_comp]
    rfl
  run_tac do liftM (recordBoundary "ACTUAL_PLUS_EMBEDDED_GAUGE_AND_DOUBLE_CLIFFORD")
  let act : TwistedPlus E p →ₗ[ℂ] TwistedPlus E p :=
    (S4TwistedClifford.twistedCliffordMinus E p v).toLinearMap.comp
      ((S4TwistedClifford.twistedCliffordPlus E p w).toLinearMap.comp
        (TensorProduct.map LinearMap.id gauge))
  have hCols := (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 p hp
  have hRepr (z : TwistedPlus E p) :
      (∑ j : ColumnIndex, inner ℂ (col j) z • col j) = z := (hCols.2 z).1
  exact ⟨hEmbed.1, hAmbient, continuous_action_in_columns col act hRepr⟩

run_cmd recordBoundary "ACTUAL_PLUS_UNITARY_READBACK_AND_RECONSTRUCTION"


set_option linter.unusedTactic false in
theorem the_same_minus_gauge_clifford_action_is_read_in_its_actual_unitary_columns :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4StereographicMetric.S4),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (a b p : S4StereographicMetric.S4), p ∈ S4LocalTwistedCharts.minusBase E a b →
∀ (v w : TangentSpace (𝓡 4) p) (M : Matrix (Fin 2) (Fin 2) ℂ),
let e := S4LocalTwistedCharts.fundamentalChart E b;
let phi := (e.continuousLinearMapAt ℂ p).toLinearMap;
let gauge : E.Fiber p →ₗ[ℂ] E.Fiber p := (e.symmL ℂ p).toLinearMap.comp ((S4NativeSpinBundles.matrixActionComplex M).toLinearMap.comp phi);
let embed : TwistedMinus E p →ₗ[ℂ] (H4 ⊗[ℂ] ASDSectors.SU2Model) :=
  TensorProduct.map (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)).subtype phi;
let action := fun z : TwistedMinus E p =>
  S4TwistedClifford.twistedCliffordPlus E p v
    (S4TwistedClifford.twistedCliffordMinus E p w (TensorProduct.map LinearMap.id gauge z));
let B := Fin 2 × Fin 2;
let C := EuclideanSpace ℂ B;
let col := fun j : B =>
  ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
    (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
let coord := fun z : TwistedMinus E p => (WithLp.toLp 2 (fun j : B => inner ℂ (col j) z) : C);
let un := fun z : C => ∑ j : B, z j • col j;
Function.Injective embed ∧
(∀ σ : TwistedMinus E p, embed (action σ) =
  TensorProduct.map (Matrix.toEuclideanLin (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
    (S4NativeSpinBundles.matrixActionComplex M).toLinearMap (embed σ)) ∧
∃ L : C →L[ℂ] C,
  (∀ z : C, L z = coord (action (un z))) ∧
  (∀ σ : TwistedMinus E p, un (L (coord σ)) = action σ)
:= by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b p hp v w M e phi gauge embed action B C col coord un
  have hEmbed := chart_embedding_and_gauge E b p hp.2
    (S4NativeSpinBundles.projectorFiber (S4AmbientClifford.Pminus p)) M
  have hAmbient (z : TwistedMinus E p) :
      embed (action z) =
        TensorProduct.map (Matrix.toEuclideanLin
          (S4NativeClifford.nativeClifford p v * S4NativeClifford.nativeClifford p w))
          (S4NativeSpinBundles.matrixActionComplex M).toLinearMap (embed z) := by
    change embed (S4TwistedClifford.twistedCliffordPlus E p v
      (S4TwistedClifford.twistedCliffordMinus E p w (TensorProduct.map LinearMap.id gauge z))) = _
    rw [embed_doubleMinus E p v w phi (TensorProduct.map LinearMap.id gauge z)]
    change TensorProduct.map _ (LinearMap.id : GaugeModel →ₗ[ℂ] GaugeModel)
      (embed (TensorProduct.map LinearMap.id gauge z)) = _
    rw [show embed (TensorProduct.map LinearMap.id gauge z) = _ from hEmbed.2 z]
    rw [TensorProduct.map_map]
    simp only [LinearMap.comp_id, LinearMap.id_comp]
    rfl
  run_tac do liftM (recordBoundary "ACTUAL_MINUS_EMBEDDED_GAUGE_AND_DOUBLE_CLIFFORD")
  let act : TwistedMinus E p →ₗ[ℂ] TwistedMinus E p :=
    (S4TwistedClifford.twistedCliffordPlus E p v).toLinearMap.comp
      ((S4TwistedClifford.twistedCliffordMinus E p w).toLinearMap.comp
        (TensorProduct.map LinearMap.id gauge))
  have hCols := (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 p hp
  have hRepr (z : TwistedMinus E p) :
      (∑ j : ColumnIndex, inner ℂ (col j) z • col j) = z := (hCols.2 z).1
  exact ⟨hEmbed.1, hAmbient, continuous_action_in_columns col act hRepr⟩

run_cmd recordBoundary "ACTUAL_MINUS_UNITARY_READBACK_AND_RECONSTRUCTION"

run_cmd recordBoundary "SOURCE_EOF"
end KnotHolonomy.ProofExecution20261113.S4ActualChiralGaugeCliffordPotentialInUnitaryColumns
