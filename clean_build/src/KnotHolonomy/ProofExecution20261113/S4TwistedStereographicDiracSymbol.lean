import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordNamespaced
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4StereographicCotangentFrame

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

open Set Bundle Manifold Module ContinuousLinearMap
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracSymbol

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B291:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6d780534e7ab_B291_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B291" then
    IO.FS.withFile "B291_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private theorem coordinates_of_columns {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (col : Column → F) (hOrtho : Orthonormal ℂ col)
    (hReconstruction : ∀ z : F, (∑ j : Column, inner ℂ (col j) z • col j) = z) :
    ∃ I : F ≃ₗᵢ[ℂ] Coordinates,
      (∀ (z : F) (j : Column), I z j = inner ℂ (col j) z) ∧
      (∀ y : Coordinates, I.symm y = ∑ j : Column, y j • col j) := by
  have hSpan : ⊤ ≤ Submodule.span ℂ (Set.range col) := by
    intro z _
    rw [← hReconstruction z]
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  let b : OrthonormalBasis Column ℂ F := OrthonormalBasis.mk hOrtho hSpan
  have hCol (j : Column) : b j = col j :=
    congrFun (OrthonormalBasis.coe_mk hOrtho hSpan) j
  refine ⟨b.repr, ?_, ?_⟩
  · intro z j
    simpa only [hCol] using b.repr_apply_apply z j
  · intro y
    simpa only [hCol] using (b.sum_repr_symm y).symm

run_cmd recordBoundary "ACTUAL_UNITARY_COORDINATE_CONSTRUCTION_END"

private theorem coordinate_symbol_norm_square {T : Type*} [AddCommGroup T] [Module ℝ T]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    (I : F ≃ₗᵢ[ℂ] Coordinates) (J : G ≃ₗᵢ[ℂ] Coordinates)
    (D : T → F →L[ℂ] G) (g : T → ℝ)
    (hLine : ∀ (t w : T) (r : ℝ) (z : F), D (t + r • w) z = D t z + r • D w z)
    (hNorm : ∀ (t : T) (z : F), ‖D t z‖ ^ 2 = g t * ‖z‖ ^ 2)
    (a : Fin 4 → T) (ξ : E4) (v : Coordinates) :
    ‖∑ i : Fin 4, ξ i • J (D (a i) (I.symm v))‖ ^ 2 =
      g (∑ i : Fin 4, ξ i • a i) * ‖v‖ ^ 2 := by
  let z := I.symm v
  have hZero : D 0 z = 0 := by
    have h : D 0 z + 0 = D 0 z + D 0 z := by
      simpa only [one_smul, add_zero] using hLine 0 0 1 z
    exact (add_left_cancel h).symm
  let L : T →ₗ[ℝ] G :=
    { toFun t := D t z
      map_add' t w := by simpa only [one_smul] using hLine t w 1 z
      map_smul' r t := by
        change D (r • t) z = r • D t z
        simpa only [zero_add, hZero] using hLine 0 t r z }
  have hSum : (∑ i : Fin 4, ξ i • J (D (a i) z)) = J (D (∑ i : Fin 4, ξ i • a i) z) := by
    change (∑ i : Fin 4, ξ i • J (L (a i))) = J (L (∑ i : Fin 4, ξ i • a i))
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [L.map_smul]
    exact (J.toLinearEquiv.toLinearMap.map_smul_of_tower (ξ i) (L (a i))).symm
  change ‖∑ i : Fin 4, ξ i • J (D (a i) z)‖ ^ 2 = _
  rw [hSum, J.norm_map, hNorm]
  change _ * ‖I.symm v‖ ^ 2 = _
  rw [I.symm.norm_map]

run_cmd recordBoundary "LINEAR_CLIFFORD_SYMBOL_NORM_TRANSPORT_END"

theorem exists_actual_paired_unitary_stereographic_dirac_symbol :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4) (c : Bool) (x : E4),
      let p := sphereMap c x;
      p ∈ S4LocalTwistedCharts.plusBase E a b → p ∈ S4LocalTwistedCharts.minusBase E a b →
      let B := Fin 2 × Fin 2;
      let C := EuclideanSpace ℂ B;
      let colsPlus := fun j : B =>
        ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
      let colsMinus := fun j : B =>
        ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
      let q := (conformalFactor x ^ 2)⁻¹;
      let dual := fun i : Fin 4 => q • nativeTangent c x (basis i);
      ∃ (Iplus : TwistedPlus E p ≃ₗᵢ[ℂ] C) (Iminus : TwistedMinus E p ≃ₗᵢ[ℂ] C),
        (∀ (z : TwistedPlus E p) (j : B), Iplus z j = inner ℂ (colsPlus j) z) ∧
        (∀ (z : TwistedMinus E p) (j : B), Iminus z j = inner ℂ (colsMinus j) z) ∧
        (∀ y : C, Iplus.symm y = ∑ j : B, y j • colsPlus j) ∧
        (∀ y : C, Iminus.symm y = ∑ j : B, y j • colsMinus j) ∧
        let P := fun i : Fin 4 => Iminus.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (S4TwistedClifford.twistedCliffordPlus E p (dual i)) ∘L
          Iplus.symm.toContinuousLinearEquiv.toContinuousLinearMap;
        let Q := fun i : Fin 4 => Iplus.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (S4TwistedClifford.twistedCliffordMinus E p (dual i)) ∘L
          Iminus.symm.toContinuousLinearEquiv.toContinuousLinearMap;
        (∀ (ξ : E4) (v : C), ‖∑ i : Fin 4, ξ i • P i v‖ ^ 2 = q * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2) ∧
        (∀ (ξ : E4) (v : C), ‖∑ i : Fin 4, ξ i • Q i v‖ ^ 2 = q * (∑ i : Fin 4, (ξ i) ^ 2) * ‖v‖ ^ 2) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro a b c x p hp hm B C colsPlus colsMinus q dual
  obtain ⟨hOrthoPlus, hReprPlus⟩ :=
    (S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b).2 p hp
  obtain ⟨hOrthoMinus, hReprMinus⟩ :=
    (S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b).2 p hm
  obtain ⟨Iplus, hCoePlus, hInvPlus⟩ :=
    coordinates_of_columns colsPlus hOrthoPlus (fun z => (hReprPlus z).1)
  obtain ⟨Iminus, hCoeMinus, hInvMinus⟩ :=
    coordinates_of_columns colsMinus hOrthoMinus (fun z => (hReprMinus z).1)
  have hEnergy (ξ : E4) :
      roundInner p (∑ i : Fin 4, ξ i • dual i) (∑ i : Fin 4, ξ i • dual i) =
        q * ∑ i : Fin 4, (ξ i) ^ 2 := by
    have hSum : (∑ i : Fin 4, ξ i • dual i) =
        ∑ i : Fin 4, (q * ξ i) • nativeTangent c x (basis i) := by
      apply Finset.sum_congr rfl
      intro i _
      change ξ i • (q • nativeTangent c x (basis i)) = _
      rw [smul_smul, mul_comm (ξ i) q]
    rw [hSum]
    exact ((S4StereographicCotangentFrame.actual_stereographic_tangent_reconstruction_and_cotangent_energy
      c x).2 ξ).2
  have hLinePlus (t w : TangentSpace (𝓡 4) p) (r : ℝ) (z : TwistedPlus E p) :
      S4TwistedClifford.twistedCliffordPlus E p (t + r • w) z =
        S4TwistedClifford.twistedCliffordPlus E p t z +
          r • S4TwistedClifford.twistedCliffordPlus E p w z := by
    simpa only [_root_.add_apply, _root_.smul_apply] using
      DFunLike.congr_fun (S4TwistedClifford.twisted_clifford_real_tangent_linearity.1 E p t w r) z
  have hLineMinus (t w : TangentSpace (𝓡 4) p) (r : ℝ) (z : TwistedMinus E p) :
      S4TwistedClifford.twistedCliffordMinus E p (t + r • w) z =
        S4TwistedClifford.twistedCliffordMinus E p t z +
          r • S4TwistedClifford.twistedCliffordMinus E p w z := by
    simpa only [_root_.add_apply, _root_.smul_apply] using
      DFunLike.congr_fun (S4TwistedClifford.twisted_clifford_real_tangent_linearity.2 E p t w r) z
  refine ⟨Iplus, Iminus, hCoePlus, hCoeMinus, hInvPlus, hInvMinus, ?_⟩
  intro P Q
  constructor
  · intro ξ v
    change ‖∑ i : Fin 4, ξ i • Iminus
      (S4TwistedClifford.twistedCliffordPlus E p (dual i) (Iplus.symm v))‖ ^ 2 = _
    simpa only [hEnergy ξ] using coordinate_symbol_norm_square Iplus Iminus
      (S4TwistedClifford.twistedCliffordPlus E p) (fun t => roundInner p t t)
      hLinePlus (S4TwistedClifford.twisted_clifford_norm_square.1 E p) dual ξ v
  · intro ξ v
    change ‖∑ i : Fin 4, ξ i • Iplus
      (S4TwistedClifford.twistedCliffordMinus E p (dual i) (Iminus.symm v))‖ ^ 2 = _
    simpa only [hEnergy ξ] using coordinate_symbol_norm_square Iminus Iplus
      (S4TwistedClifford.twistedCliffordMinus E p) (fun t => roundInner p t t)
      hLineMinus (S4TwistedClifford.twisted_clifford_norm_square.2 E p) dual ξ v

run_cmd recordBoundary "ACTUAL_PAIRED_STEREOGRAPHIC_DIRAC_SYMBOL_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedStereographicDiracSymbol

set_option linter.ambiguousOpen false
