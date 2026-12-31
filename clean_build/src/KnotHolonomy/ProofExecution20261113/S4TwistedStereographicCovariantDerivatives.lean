import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCovariantCoordinates
import KnotHolonomy.ProofExecution20261113.S4ExtendingCoordinateVectorTests
import KnotHolonomy.ProofExecution20261113.S4RoundDivergenceOfProjectedCoefficients
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives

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

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B262:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_71d15d4986cc_B262_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B262" then
    IO.FS.withFile "B262_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev S4 := S4StereographicMetric.S4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev T (p : S4) := TangentSpace (𝓡 4) p

private abbrev projected (p : S4) (i : Fin 5) : T p :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private theorem pullback_derivative
    (c : Bool) (g : S4 → Coordinates) (x v : E4)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Coordinates) g (sphereMap c x)) :
    mvfderiv (𝓡 4) g (sphereMap c x) (nativeTangent c x v) =
      fderiv ℝ (fun y : E4 => g (sphereMap c y)) x v := by
  have hmap : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) (sphereMap c) x :=
    (sphereMap_smooth c ∞).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply x hg hmap ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
  change mvfderiv 𝓘(ℝ, E4) (g ∘ sphereMap c) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v) = _ at h
  rw [mvfderiv_eq_fderiv] at h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  change fderiv ℝ (fun y : E4 => g (sphereMap c y)) x v =
    mvfderiv (𝓡 4) g (sphereMap c x) (nativeTangent c x v) at h
  exact h.symm

run_cmd recordBoundary "NATIVE_TO_EUCLIDEAN_EXACT_DERIVATIVE_END"

section Fiberwise

variable {V : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
  [∀ p, InnerProductSpace ℂ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]

private abbrev coordinates (column : Column → (p : S4) → V p) (p : S4) (z : V p) :
    Coordinates :=
  WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) z)

private def coordinatesLinear (column : Column → (p : S4) → V p) (p : S4) :
    V p →ₗ[ℝ] Coordinates :=
  ((WithLp.linearEquiv 2 ℂ (Column → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi (fun j : Column => (innerSL ℂ (column j p)).toLinearMap))).restrictScalars ℝ

private abbrev chartCoefficient (D : CovariantDerivative (𝓡 4) TensorModel V)
    (column : Column → (p : S4) → V p) (c : Bool) (i : Fin 4) (j : Column) (x : E4) :
    Coordinates :=
  coordinates column (sphereMap c x)
    (D (column j) (sphereMap c x) (nativeTangent c x (basis i)))

private theorem chart_coefficients_smooth
    (D : CovariantDerivative (𝓡 4) TensorModel V) (column : Column → (p : S4) → V p)
    (U : Set S4) (hU : IsOpen U)
    (hProjected : ∀ (a : Fin 5) (j : Column),
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => coordinates column p (D (column j) p (projected p a))) U)
    (c : Bool) (i : Fin 4) (j : Column) :
    ContDiffOn ℝ ∞ (chartCoefficient D column c i j) (sphereMap c ⁻¹' U) := by
  intro x hx
  have hO : IsOpen (sphereMap c ⁻¹' U) := hU.preimage (sphereMap_smooth c ∞).continuous
  obtain ⟨Y, W, hY, hW, hSingW, hWO, _, hYValue⟩ :=
    S4ExtendingCoordinateVectorTests.exists_global_coordinate_direction_near_compact
      c ({x} : Set E4) (sphereMap c ⁻¹' U) isCompact_singleton hO
      (Set.singleton_subset_iff.mpr hx) i
  have hxW : x ∈ W := hSingW (Set.mem_singleton x)
  let f (a : Fin 5) (p : S4) : ℝ := roundInner p (projected p a) (Y p)
  have hFrame :=
    S4RoundDivergenceOfProjectedCoefficients.round_divergence_projected_coefficient_laws Y hY
  have hf : ∀ a : Fin 5, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f a) := hFrame.1
  have hRec (p : S4) : (∑ a : Fin 5, f a p • projected p a) = Y p := (hFrame.2.1 p).1
  let term (a : Fin 5) (y : E4) : Coordinates :=
    f a (sphereMap c y) •
      coordinates column (sphereMap c y) (D (column j) (sphereMap c y) (projected (sphereMap c y) a))
  have hSmoothSum : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, Coordinates) ∞
      (fun y : E4 => ∑ a : Fin 5, term a y) W := by
    apply contMDiffOn_finsetSum
    intro a _
    have hfa : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ (fun y : E4 => f a (sphereMap c y)) W :=
      ((hf a).comp (sphereMap_smooth c ∞)).contMDiffOn
    have hca : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, Coordinates) ∞
        (fun y : E4 =>
          coordinates column (sphereMap c y) (D (column j) (sphereMap c y) (projected (sphereMap c y) a))) W :=
      (hProjected a j).comp (sphereMap_smooth c ∞).contMDiffOn hWO
    exact hfa.smul hca
  have hNear : chartCoefficient D column c i j =ᶠ[𝓝 x] (fun y : E4 => ∑ a : Fin 5, term a y) := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    let p := sphereMap c y
    have hVec : (∑ a : Fin 5, f a p • projected p a) = nativeTangent c y (basis i) :=
      (hRec p).trans (hYValue y hy).1
    let L : T p →ₗ[ℝ] Coordinates :=
      (coordinatesLinear column p).comp (D (column j) p).toLinearMap
    change L (nativeTangent c y (basis i)) = ∑ a : Fin 5, f a p • L (projected p a)
    rw [← hVec, map_sum]
    simp only [map_smul]
  exact (((hSmoothSum.contMDiffAt (hW.mem_nhds hxW)).congr_of_eventuallyEq hNear).contDiffAt).contDiffWithinAt

run_cmd recordBoundary "LOCAL_COORDINATE_CONNECTION_COLUMNS_SMOOTH_END"

private theorem stereographic_coordinate_laws
    (D : CovariantDerivative (𝓡 4) TensorModel V) (column : Column → (p : S4) → V p)
    (U : Set S4) (hU : IsOpen U)
    (hEncode : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates) ∞
      (fun q : Bundle.TotalSpace TensorModel V => coordinates column q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U))
    (hProjected : ∀ (a : Fin 5) (j : Column),
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => coordinates column p (D (column j) p (projected p a))) U)
    (hMetric : ∀ (p : S4), p ∈ U → ∀ (v : T p) (j k : Column),
      inner ℂ (D (column j) p v) (column k p) + inner ℂ (column j p) (D (column k) p v) = 0)
    (hConnection : ∀ (σ : (p : S4) → V p),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
      ∀ (p : S4), p ∈ U → ∀ (v : T p),
        coordinates column p (D σ p v) =
          mvfderiv (𝓡 4) (fun q : S4 => coordinates column q (σ q)) p v +
            ∑ j : Column, (coordinates column p (σ p) j) • coordinates column p (D (column j) p v))
    (c : Bool) :
    (∀ (i : Fin 4) (j : Column),
      ContDiffOn ℝ ∞ (chartCoefficient D column c i j) (sphereMap c ⁻¹' U)) ∧
    (∀ (i : Fin 4) (x : E4), x ∈ sphereMap c ⁻¹' U → ∀ j k : Column,
      star (chartCoefficient D column c i j x k) + chartCoefficient D column c i k x j = 0) ∧
    (∀ (σ : (p : S4) → V p),
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
      let f := fun x : E4 => coordinates column (sphereMap c x) (σ (sphereMap c x));
      ContDiffOn ℝ ∞ f (sphereMap c ⁻¹' U) ∧
      ∀ (i : Fin 4) (x : E4), x ∈ sphereMap c ⁻¹' U →
        coordinates column (sphereMap c x) (D σ (sphereMap c x) (nativeTangent c x (basis i))) =
          fderiv ℝ f x (basis i) + ∑ j : Column, f x j • chartCoefficient D column c i j x) := by
  refine ⟨chart_coefficients_smooth D column U hU hProjected c, ?_, ?_⟩
  · intro i x hx j k
    let p := sphereMap c x
    let v := nativeTangent c x (basis i)
    change star (inner ℂ (column k p) (D (column j) p v)) +
      inner ℂ (column j p) (D (column k) p v) = 0
    rw [show star (inner ℂ (column k p) (D (column j) p v)) =
      inner ℂ (D (column j) p v) (column k p) from
        inner_conj_symm (𝕜 := ℂ) (D (column j) p v) (column k p)]
    exact hMetric p hx v j k
  · intro σ hσ
    let g (p : S4) := coordinates column p (σ p)
    have hg : ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞ g U :=
      hEncode.comp hσ (fun _ hp => hp)
    have hf : ContDiffOn ℝ ∞ (fun x : E4 => g (sphereMap c x)) (sphereMap c ⁻¹' U) :=
      (hg.comp (sphereMap_smooth c ∞).contMDiffOn (fun _ hx => hx)).contDiffOn
    refine ⟨hf, ?_⟩
    intro i x hx
    have hAt : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Coordinates) g (sphereMap c x) :=
      (hg.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hFormula := hConnection σ hσ (sphereMap c x) hx (nativeTangent c x (basis i))
    rw [show (fun q : S4 => coordinates column q (σ q)) = g from rfl,
      pullback_derivative c g x (basis i) hAt] at hFormula
    exact hFormula

end Fiberwise

run_cmd recordBoundary "STEREOGRAPHIC_SKEW_AND_COEFFICIENT_DERIVATIVE_END"

set_option linter.style.haveILetI false in
theorem twistedPlus_stereographic_covariant_derivative :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  ∀ (a b : S4) (c : Bool),
  let V := TwistedPlus E;
  let U := S4LocalTwistedCharts.plusBase E a b;
  let O := sphereMap c ⁻¹' U;
  let e := S4LocalTwistedCharts.plusChart a;
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
  let B := Fin 2 × Fin 2;
  let C := EuclideanSpace ℂ B;
  let column := fun (j : B) (p : S4) =>
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
  let coord := fun (p : S4) (z : V p) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
  let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
  let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
    coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
  (∀ (i : Fin 4) (j : B), ContDiffOn ℝ ∞ (coeff i j) O) ∧
  (∀ (i : Fin 4) (x : E4), x ∈ O → ∀ j k : B,
    star (coeff i j x k) + coeff i k x j = 0) ∧
  (∀ (σ : (p : S4) → V p),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
    let f := fun x : E4 => coord (sphereMap c x) (σ (sphereMap c x));
    ContDiffOn ℝ ∞ f O ∧
    ∀ (i : Fin 4) (x : E4), x ∈ O →
      coord (sphereMap c x) (D σ (sphereMap c x) (Y i x)) =
        fderiv ℝ f x (basis i) + ∑ j : B, f x j • coeff i j x) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let U := S4LocalTwistedCharts.plusBase E a b
  let column (j : Column) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)
  have hLaws :=
    (S4TwistedUnitaryCovariantCoordinates.twisted_unitary_covariant_coordinate_laws E A hA hC hMetric a b).1
  have hCoord : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates) ∞
      (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => coordinates column q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b).1
  exact stereographic_coordinate_laws (V := TwistedPlus E) D column U
    (S4LocalTwistedCharts.plus_base_open E a b) hCoord hLaws.1 hLaws.2.1 hLaws.2.2 c

run_cmd recordBoundary "ACTUAL_PLUS_CHART_LAWS_END"

set_option linter.style.haveILetI false in
theorem twistedMinus_stereographic_covariant_derivative :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
  (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
  (∀ (s t : (q : S4) → E.Fiber q),
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
      (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
    ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
      mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
        inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
  ∀ (a b : S4) (c : Bool),
  let V := TwistedMinus E;
  let U := S4LocalTwistedCharts.minusBase E a b;
  let O := sphereMap c ⁻¹' U;
  let e := S4LocalTwistedCharts.minusChart a;
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
  let B := Fin 2 × Fin 2;
  let C := EuclideanSpace ℂ B;
  let column := fun (j : B) (p : S4) =>
    (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
  let coord := fun (p : S4) (z : V p) =>
    (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
  let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
  let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
    coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
  (∀ (i : Fin 4) (j : B), ContDiffOn ℝ ∞ (coeff i j) O) ∧
  (∀ (i : Fin 4) (x : E4), x ∈ O → ∀ j k : B,
    star (coeff i j x k) + coeff i k x j = 0) ∧
  (∀ (σ : (p : S4) → V p),
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
    let f := fun x : E4 => coord (sphereMap c x) (σ (sphereMap c x));
    ContDiffOn ℝ ∞ f O ∧
    ∀ (i : Fin 4) (x : E4), x ∈ O →
      coord (sphereMap c x) (D σ (sphereMap c x) (Y i x)) =
        fderiv ℝ f x (basis i) + ∑ j : B, f x j • coeff i j x) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let U := S4LocalTwistedCharts.minusBase E a b
  let column (j : Column) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)
  have hLaws :=
    (S4TwistedUnitaryCovariantCoordinates.twisted_unitary_covariant_coordinate_laws E A hA hC hMetric a b).2
  have hCoord : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates) ∞
      (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => coordinates column q.proj q.snd)
      (Bundle.TotalSpace.proj ⁻¹' U) :=
    (S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b).1
  exact stereographic_coordinate_laws (V := TwistedMinus E) D column U
    (S4LocalTwistedCharts.minus_base_open E a b) hCoord hLaws.1 hLaws.2.1 hLaws.2.2 c

run_cmd recordBoundary "ACTUAL_MINUS_CHART_LAWS_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives

set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
