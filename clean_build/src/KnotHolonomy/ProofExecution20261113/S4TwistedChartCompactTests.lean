import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex

namespace KnotHolonomy.ProofExecution20261113.S4TwistedChartCompactTests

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
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B254:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_00064525bc80_B254_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B254" then
    IO.FS.withFile "B254_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def stereographicChart : Bool → OpenPartialHomeomorph S4 E4
  | false => RoundS4CyclicGeometry.chartZeroOPH
  | true => RoundS4CyclicGeometry.chartInfinityOPH

private theorem stereographicChart_target (chart : Bool) :
    (stereographicChart chart).target = Set.univ := by
  cases chart
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem stereographicChart_inv (chart : Bool) (x : E4) :
    (stereographicChart chart).symm x = S4StereographicMetric.sphereMap chart x := by
  cases chart
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem stereographicChart_smooth (chart : Bool) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, E4) ∞ (stereographicChart chart)
      (stereographicChart chart).source := by
  cases chart
  · exact RoundS4CyclicGeometry.chartZeroOPH_smooth
  · exact RoundS4CyclicGeometry.chartInfinityOPH_smooth

run_cmd recordBoundary "ORIGINAL_CHART_END"

private theorem global_test_from_chart
    {V : S4 → Type u} [∀ p, NormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℝ (V p)] [∀ p, NormedSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
    [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]
    (U : Set S4) (hU : IsOpen U) (column : Column → (p : S4) → V p)
    (hDecode : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, Coordinates))
      ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × Coordinates => Bundle.TotalSpace.mk' TensorModel y.1
        (∑ j : Column, y.2 j • column j y.1))
      (U ×ˢ (Set.univ : Set Coordinates)))
    (chart : Bool) (φ : E4 → Coordinates) (hφ : ContDiff ℝ ∞ φ)
    (hCompact : HasCompactSupport φ) (hSupport : tsupport φ ⊆ sphereMap chart ⁻¹' U) :
    ∃ τ : (p : S4) → V p,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p => Bundle.TotalSpace.mk' TensorModel p (τ p)) ∧
      (∀ x : E4, τ (sphereMap chart x) =
        ∑ j : Column, φ x j • column j (sphereMap chart x)) ∧
      (∀ p : S4, p ∉ sphereMap chart '' tsupport φ → τ p = 0) := by
  classical
  let e := stereographicChart chart
  let O := e.source ∩ U
  let K := sphereMap chart '' tsupport φ
  have hO : IsOpen O := e.open_source.inter hU
  have hTarget (x : E4) : x ∈ e.target := by
    change x ∈ (stereographicChart chart).target
    rw [stereographicChart_target]
    exact Set.mem_univ x
  have hInv (x : E4) : e.symm x = sphereMap chart x := stereographicChart_inv chart x
  have mem_source (x : E4) : sphereMap chart x ∈ e.source := by
    rw [← hInv x]
    exact e.map_target (hTarget x)
  have hRight (x : E4) : e (sphereMap chart x) = x := by
    rw [← hInv x]
    exact e.right_inv (hTarget x)
  have hLeft (p : S4) (hp : p ∈ e.source) : sphereMap chart (e p) = p := by
    rw [← hInv (e p)]
    exact e.left_inv hp
  have hKsub : K ⊆ O := by
    rintro p ⟨x, hx, rfl⟩
    exact ⟨mem_source x, hSupport hx⟩
  have hKClosed : IsClosed K := by
    change IsCompact (tsupport φ) at hCompact
    exact (hCompact.image (S4StereographicMetric.sphereMap_smooth chart ∞).continuous).isClosed
  let τ (p : S4) : V p :=
    if p ∈ O then ∑ j : Column, φ (e p) j • column j p else 0
  have hVanish (p : S4) (hp : p ∉ K) : τ p = 0 := by
    by_cases hmem : p ∈ O
    · have hNot : e p ∉ tsupport φ := by
        intro he
        exact hp ⟨e p, he, hLeft p hmem.1⟩
      simp [τ, hmem, image_eq_zero_of_notMem_tsupport hNot]
    · exact if_neg hmem
  have hφChart : ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
      (fun p : S4 => φ (e p)) O :=
    hφ.contMDiff.comp_contMDiffOn ((stereographicChart_smooth chart).mono Set.inter_subset_left)
  have hArg : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Coordinates)) ∞
      (fun p : S4 => (p, φ (e p))) O :=
    contMDiff_id.contMDiffOn.prodMk hφChart
  have hLocal : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) O := by
    apply (hDecode.comp hArg (fun p hp => ⟨hp.2, Set.mem_univ (φ (e p))⟩)).congr
    intro p hp
    simp only [τ, if_pos hp, Function.comp_apply]
  have hZero : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (τ p)) Kᶜ := by
    have hz : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (Bundle.zeroSection TensorModel V) := Bundle.contMDiff_zeroSection ℝ V
    refine hz.contMDiffOn.congr ?_
    intro p hp
    change Bundle.TotalSpace.mk' TensorModel p (τ p) =
      Bundle.TotalSpace.mk' TensorModel p (0 : V p)
    rw [hVanish p hp]
  refine ⟨τ, ?_, ?_, hVanish⟩
  · intro p
    by_cases hp : p ∈ O
    · exact (hLocal p hp).contMDiffAt (hO.mem_nhds hp)
    · have hpK : p ∈ Kᶜ := fun hm => hp (hKsub hm)
      exact (hZero p hpK).contMDiffAt (hKClosed.isOpen_compl.mem_nhds hpK)
  · intro x
    by_cases hmem : sphereMap chart x ∈ O
    · simp only [τ, if_pos hmem, hRight x]
    · have hNot : x ∉ tsupport φ := fun hx => hmem ⟨mem_source x, hSupport hx⟩
      simp [τ, hmem, image_eq_zero_of_notMem_tsupport hNot]

run_cmd recordBoundary "COMPACT_EXTENSION_END"

theorem twistedPlus_global_compact_chart_test :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
        letI := (plusRealPrebundle E).totalSpaceTopology;
        letI := (minusRealPrebundle E).totalSpaceTopology;
        letI := (plusRealPrebundle E).toFiberBundle;
        letI := (minusRealPrebundle E).toFiberBundle;
        letI := (plusRealPrebundle E).toVectorBundle;
        letI := (minusRealPrebundle E).toVectorBundle;
        letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
        letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
        ∀ (a b : S4) (chart : Bool),
        let U := S4LocalTwistedCharts.plusBase E a b;
        let e := S4LocalTwistedCharts.plusChart a;
        let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
          (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
        let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
        ∀ (φ : E4 → model), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ sphereMap chart ⁻¹' U →
          ∃ τ : (p : S4) → TwistedPlus E p,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (τ p)) ∧
            (∀ x : E4, τ (sphereMap chart x) =
              ∑ ij : Fin 2 × Fin 2, φ x ij • c ij (sphereMap chart x)) ∧
            (∀ p : S4, p ∉ sphereMap chart '' tsupport φ → τ p = 0) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro a b chart
  let column (j : Column) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p
  exact global_test_from_chart (S4LocalTwistedCharts.plusBase E a b)
    (S4LocalTwistedCharts.plus_base_open E a b) column
    (S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b).2 chart


run_cmd recordBoundary "PLUS_NATIVE_TEST_END"

theorem twistedMinus_global_compact_chart_test :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
        letI := (plusRealPrebundle E).totalSpaceTopology;
        letI := (minusRealPrebundle E).totalSpaceTopology;
        letI := (plusRealPrebundle E).toFiberBundle;
        letI := (minusRealPrebundle E).toFiberBundle;
        letI := (plusRealPrebundle E).toVectorBundle;
        letI := (minusRealPrebundle E).toVectorBundle;
        letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
        letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
        ∀ (a b : S4) (chart : Bool),
        let U := S4LocalTwistedCharts.minusBase E a b;
        let e := S4LocalTwistedCharts.minusChart a;
        let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
          (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
            (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
        let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
        ∀ (φ : E4 → model), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ sphereMap chart ⁻¹' U →
          ∃ τ : (p : S4) → TwistedMinus E p,
            ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
              (fun p => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (τ p)) ∧
            (∀ x : E4, τ (sphereMap chart x) =
              ∑ ij : Fin 2 × Fin 2, φ x ij • c ij (sphereMap chart x)) ∧
            (∀ p : S4, p ∉ sphereMap chart '' tsupport φ → τ p = 0) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro a b chart
  let column (j : Column) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
      (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p
  exact global_test_from_chart (S4LocalTwistedCharts.minusBase E a b)
    (S4LocalTwistedCharts.minus_base_open E a b) column
    (S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b).2 chart


run_cmd recordBoundary "MINUS_NATIVE_TEST_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedChartCompactTests
