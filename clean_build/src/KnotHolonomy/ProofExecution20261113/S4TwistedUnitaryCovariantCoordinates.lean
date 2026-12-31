import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivative
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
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

namespace KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCovariantCoordinates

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
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column

private abbrev projected (p : S4) (i : Fin 5) :=
  S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ))

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B252:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2f752896bb4a_B252_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B252" then
    IO.FS.withFile "B252_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

section LocalCoordinates

variable {V : S4 → Type u}
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
  [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
  [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]

private abbrev smoothOn (s : (p : S4) → V p) (U : Set S4) : Prop :=
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)) U

private theorem covariant_direction_smoothOn
    (D : CovariantDerivative (𝓡 4) TensorModel V) (i : Fin 5)
    (hGlobal : ∀ s : (p : S4) → V p, smoothOn s Set.univ →
      smoothOn (fun q => D s q (projected q i)) Set.univ)
    {U : Set S4} (hU : IsOpen U) {s : (p : S4) → V p}
    (hs : smoothOn s U) : smoothOn (fun q => D s q (projected q i)) U := by
  intro p hp
  have hd : Disjoint Uᶜ ({p} : Set S4) := Set.disjoint_left.2 (by
    intro q hq hqp
    rw [Set.mem_singleton_iff.mp hqp] at hq
    exact hq hp)
  obtain ⟨χ, hzero, hone, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
      hU.isClosed_compl isClosed_singleton hd (n := ⊤)
  obtain ⟨W, hW, hUW, hZeroOn⟩ := eventually_nhdsSet_iff_exists.mp hzero
  have hsupp : tsupport (χ : S4 → ℝ) ⊆ U := by
    have hsuppW : Function.support (χ : S4 → ℝ) ⊆ Wᶜ := by
      intro q hq hqW
      exact hq (hZeroOn q hqW)
    exact (closure_minimal hsuppW hW.isClosed_compl).trans (by
      intro q hq
      by_contra hqU
      exact hq (hUW hqU))
  let sCut (q : S4) := χ q • s q
  have hCut : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (sCut q)) :=
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport hU hsupp hs
  have hNear : ∀ᶠ q in 𝓝 p, s q = sCut q := by
    rw [nhdsSet_singleton] at hone
    filter_upwards [hone] with q hq
    simp only [sCut, hq, one_smul]
  have hGerm : ∀ᶠ q in 𝓝 p, D s q = D sCut q := by
    filter_upwards [hU.mem_nhds hp, hNear.eventually_nhds] with q hq hsq
    exact D.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hs q hq).contMDiffAt (hU.mem_nhds hq) |>.mdifferentiableAt (by simp))
      ((hCut q).mdifferentiableAt (by simp)) Filter.univ_mem hsq
  have hDiff : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' TensorModel q (D sCut q (projected q i))) :=
    contMDiffOn_univ.mp (hGlobal sCut hCut.contMDiffOn)
  apply ((hDiff p).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hGerm] with q hq
  rw [hq]

run_cmd recordBoundary "LOCAL_DIRECTION_END"

variable [∀ p, InnerProductSpace ℂ (V p)]

private abbrev coordinates (column : Column → (p : S4) → V p) (p : S4) (z : V p) :
    Coordinates :=
  WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) z)

private theorem coordinate_derivative_apply
    (f : S4 → Coordinates) (p : S4) (v : TangentSpace (𝓡 4) p) (i : Column)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Coordinates) f p) :
    mvfderiv (𝓡 4) (fun q => f q i) p v = (mvfderiv (𝓡 4) f p v) i := by
  let L : Coordinates →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  have hL := L.differentiableAt (x := f p)
  have h := mvfderiv_comp_apply p hL.mdifferentiableAt hf v
  simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

private theorem unitary_coordinate_laws_on
    (D : CovariantDerivative (𝓡 4) TensorModel V)
    (U : Set S4) (hU : IsOpen U) (column : Column → (p : S4) → V p)
    (hColumn : ∀ j, smoothOn (column j) U)
    (hFrame : ∀ (p : S4), p ∈ U → Orthonormal ℂ (fun j => column j p) ∧
      ∀ z : V p, (∑ j : Column, inner ℂ (column j p) z • column j p) = z)
    (hEncode : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates) ∞
      (fun z : Bundle.TotalSpace TensorModel V => coordinates column z.proj z.snd)
      (Bundle.TotalSpace.proj ⁻¹' U))
    (hGlobal : ∀ (i : Fin 5) (s : (p : S4) → V p),
      smoothOn s Set.univ → smoothOn (fun q => D s q (projected q i)) Set.univ)
    (hMetric : ∀ (s t : (p : S4) → V p), smoothOn s U → smoothOn t U →
      ∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p),
        mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (s q) (t q)) p v =
          inner ℂ (D s p v) (t p) + inner ℂ (s p) (D t p v)) :
    (∀ (i : Fin 5) (j : Column),
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => coordinates column p (D (column j) p (projected p i))) U) ∧
    (∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p) (j k : Column),
      inner ℂ (D (column j) p v) (column k p) +
        inner ℂ (column j p) (D (column k) p v) = 0) ∧
    (∀ (σ : (p : S4) → V p), smoothOn σ U → ∀ (p : S4), p ∈ U →
      ∀ (v : TangentSpace (𝓡 4) p),
        coordinates column p (D σ p v) =
          mvfderiv (𝓡 4) (fun q : S4 => coordinates column q (σ q)) p v +
            ∑ j : Column, (coordinates column p (σ p) j) •
              coordinates column p (D (column j) p v)) := by
  have encode_section {s : (p : S4) → V p} (hs : smoothOn s U) :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, Coordinates) ∞
        (fun p : S4 => coordinates column p (s p)) U :=
    hEncode.comp hs (fun _ hp => hp)
  have hSkew (p : S4) (hp : p ∈ U) (v : TangentSpace (𝓡 4) p) (j k : Column) :
      inner ℂ (D (column j) p v) (column k p) +
        inner ℂ (column j p) (D (column k) p v) = 0 := by
    have hg : (fun q : S4 => inner ℂ (column j q) (column k q)) =ᶠ[𝓝 p]
        (fun _ => if j = k then (1 : ℂ) else 0) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact (orthonormal_iff_ite.mp (hFrame q hq).1) j k
    have hConst := hasMFDerivAt_const (I := 𝓡 4) (I' := 𝓘(ℝ, ℂ))
      (if j = k then (1 : ℂ) else 0) p
    have hgDerivative := (hConst.congr_of_eventuallyEq_abuse hg).mfderiv
    rw [← hMetric _ _ (hColumn j) (hColumn k) p hp v]
    simp only [mvfderiv, hgDerivative, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.zero_apply]
  refine ⟨fun i j => encode_section
    (covariant_direction_smoothOn D i (hGlobal i) hU (hColumn j)), hSkew, ?_⟩
  intro σ hσ p hp v
  let f : S4 → Coordinates := fun q => coordinates column q (σ q)
  have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Coordinates) f p :=
    ((encode_section hσ p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  apply PiLp.ext
  intro i
  have hMetricComponent := hMetric (column i) σ (hColumn i) hσ p hp v
  have hDerivative := coordinate_derivative_apply f p v i hf
  change mvfderiv (𝓡 4) (fun q : S4 => inner ℂ (column i q) (σ q)) p v =
    (mvfderiv (𝓡 4) f p v) i at hDerivative
  have hCorrection : inner ℂ (D (column i) p v) (σ p) =
      -∑ j : Column, f p j * inner ℂ (column i p) (D (column j) p v) := by
    calc
      _ = inner ℂ (D (column i) p v)
          (∑ j : Column, inner ℂ (column j p) (σ p) • column j p) :=
        congrArg (inner ℂ (D (column i) p v)) ((hFrame p hp).2 (σ p)).symm
      _ = ∑ j : Column, f p j * inner ℂ (D (column i) p v) (column j p) := by
        simp only [inner_sum, inner_smul_right, smul_eq_mul] <;> rfl
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [eq_neg_iff_add_eq_zero.mpr (hSkew p hp v i j), mul_neg]
  let L : Coordinates →L[ℂ] ℂ := EuclideanSpace.proj i
  change inner ℂ (column i p) (D σ p v) =
    L (mvfderiv (𝓡 4) f p v +
      ∑ j : Column, f p j • coordinates column p (D (column j) p v))
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  change inner ℂ (column i p) (D σ p v) =
    (mvfderiv (𝓡 4) f p v) i +
      ∑ j : Column, f p j * inner ℂ (column i p) (D (column j) p v)
  rw [← hDerivative, hMetricComponent, hCorrection]
  abel

end LocalCoordinates

run_cmd recordBoundary "UNITARY_LOCAL_LAWS_END"

/-- The covariant coordinate laws in the original native unitary frames. -/
theorem twisted_unitary_covariant_coordinate_laws :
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
    ∀ (a b : S4),
    (let U := S4LocalTwistedCharts.plusBase E a b;
     let e := S4LocalTwistedCharts.plusChart a;
     let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
     let B := Fin 2 × Fin 2;
     let C := EuclideanSpace ℂ B;
     let column := fun (j : B) (p : S4) =>
       (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
         (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
     let coord := fun (p : S4) (z : TwistedPlus E p) =>
       (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
     let X := fun (p : S4) (i : Fin 5) =>
       S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
     (∀ (i : Fin 5) (j : B),
       ContMDiffOn (𝓡 4) 𝓘(ℝ, C) ∞
         (fun p : S4 => coord p (D (column j) p (X p i))) U) ∧
     (∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p) (j k : B),
       inner ℂ (D (column j) p v) (column k p) +
         inner ℂ (column j p) (D (column k) p v) = 0) ∧
     (∀ (σ : (p : S4) → TwistedPlus E p),
       ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
         (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
       ∀ (p : S4), p ∈ U → ∀ v : TangentSpace (𝓡 4) p,
         coord p (D σ p v) =
           mvfderiv (𝓡 4) (fun q : S4 => coord q (σ q)) p v +
             ∑ j : B, (coord p (σ p) j) • coord p (D (column j) p v))) ∧
    (let U := S4LocalTwistedCharts.minusBase E a b;
     let e := S4LocalTwistedCharts.minusChart a;
     let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
     let B := Fin 2 × Fin 2;
     let C := EuclideanSpace ℂ B;
     let column := fun (j : B) (p : S4) =>
       (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
         (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
     let coord := fun (p : S4) (z : TwistedMinus E p) =>
       (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
     let X := fun (p : S4) (i : Fin 5) =>
       S4NativeProjectedConnection.tangentProjection p (EuclideanSpace.single i (1 : ℝ));
     (∀ (i : Fin 5) (j : B),
       ContMDiffOn (𝓡 4) 𝓘(ℝ, C) ∞
         (fun p : S4 => coord p (D (column j) p (X p i))) U) ∧
     (∀ (p : S4), p ∈ U → ∀ (v : TangentSpace (𝓡 4) p) (j k : B),
       inner ℂ (D (column j) p v) (column k p) +
         inner ℂ (column j p) (D (column k) p v) = 0) ∧
     (∀ (σ : (p : S4) → TwistedMinus E p),
       ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
         (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
       ∀ (p : S4), p ∈ U → ∀ v : TangentSpace (𝓡 4) p,
         coord p (D σ p v) =
           mvfderiv (𝓡 4) (fun q : S4 => coord q (σ q)) p v +
             ∑ j : B, (coord p (σ p) j) • coord p (D (column j) p v))) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  letI := (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro hA hComplex hMetric a b
  constructor
  · let column (j : Column) (p : S4) : TwistedPlus E p :=
      ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p
    have hOpen := S4LocalTwistedCharts.plus_base_open E a b
    have hColumns := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b
    have hCoordinates :=
      S4TwistedUnitaryCoordinateSmooth.twistedPlus_unitary_coordinate_smooth E a b
    refine unitary_coordinate_laws_on
      (S4TwistedCovariantDerivative.tensorConnectionPlus E A)
      (S4LocalTwistedCharts.plusBase E a b) hOpen column hColumns.1
      (fun p hp => ⟨(hColumns.2 p hp).1, fun z => ((hColumns.2 p hp).2 z).1⟩)
      hCoordinates.1 ?_
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_local_metric.1
        E A hA hComplex hMetric (S4LocalTwistedCharts.plusBase E a b) hOpen)
    intro i σ hσ
    have hσ' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
      simpa using hσ
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1
        E A hA hComplex σ hσ')
    exact (hJet.clm_bundle_apply
      (S4TwistedDiracSmooth.projected_constant_field_smooth
        (EuclideanSpace.single i (1 : ℝ)))).contMDiffOn
  · let column (j : Column) (p : S4) : TwistedMinus E p :=
      ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
          S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p
    have hOpen := S4LocalTwistedCharts.minus_base_open E a b
    have hColumns := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b
    have hCoordinates :=
      S4TwistedUnitaryCoordinateSmooth.twistedMinus_unitary_coordinate_smooth E a b
    refine unitary_coordinate_laws_on
      (S4TwistedCovariantDerivative.tensorConnectionMinus E A)
      (S4LocalTwistedCharts.minusBase E a b) hOpen column hColumns.1
      (fun p hp => ⟨(hColumns.2 p hp).1, fun z => ((hColumns.2 p hp).2 z).1⟩)
      hCoordinates.1 ?_
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_local_metric.2
        E A hA hComplex hMetric (S4LocalTwistedCharts.minusBase E a b) hOpen)
    intro i σ hσ
    have hσ' : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
      simpa using hσ
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2
        E A hA hComplex σ hσ')
    exact (hJet.clm_bundle_apply
      (S4TwistedDiracSmooth.projected_constant_field_smooth
        (EuclideanSpace.single i (1 : ℝ)))).contMDiffOn

run_cmd recordBoundary "BOTH_NATIVE_CHIRALITIES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCovariantCoordinates
