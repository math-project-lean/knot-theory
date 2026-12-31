import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.FullContracts20261013.ASDSetup
import Mathlib.MeasureTheory.Function.L2Space
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.LinearAlgebra.Trace

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open private Model4 from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private basis4 from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private dir from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private ordered_inner from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chart_metric_trace_readout from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private inverse_chart_metric_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chart_precompose_germ from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private coord_precompose_smooth from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private scalarCoordinate_chain from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private leviCivita_germ from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chartCoordinate_leviCivita from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chartwise_divergence_formula from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private actual_metric_volume_locally_finite from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private chart_lift_coordinate_value from KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHasItsActualCompactGreenPairing
open private tangentBorel from KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
open private gradDensity from KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
open private gradDensity_measurable from KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
open private actual_compact_axis_capacity from KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation
open private same_scalar_fiber_value_bounded_on_ambient_compact from KnotHolonomy.ProofExecution20261113.OriginalASDCompactScalarOrbifoldCoreHasActualDeletedAxisApproximation

namespace KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
universe u
open KnotHolonomy.Dots.Development.GaugeGeometry CovariantSobolev InnerProductSpace
open OriginalASDNativeAdjointConnectionPreservesItsActualInnerProduct OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
open PhysicalTangentMetric.PhysicalTangent

/-- Divergence for an arbitrary smooth adjoint one-form and compactly supported
scalar, extending the B1040 calculation beyond gradients. -/
private theorem chartGreen :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T : ASDAdjoint.CovariantTensor E 1) (W : ASDAdjoint.CovariantTensor E 0),
    CovariantSobolev.SmoothTensor ad T → CovariantSobolev.SmoothTensor ad W →
    IsCompact (closure {q : P | W q 0 ≠ 0}) →
    let Φ := fun (q : P) =>
      -(∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val T 1 q
        ![metricFrame g q i,metricFrame g q i])
    let X := fun q : P => (T q).toContinuousLinearMap 0 0
    let pairing := fun q : P => inner ℝ (Φ q) (W q 0);
    let energy := fun q : P => ∑ i : Fin 4, inner ℝ (X q (metricFrame g q i))
      (DA.val (fun p => W p 0) q (metricFrame g q i));
    ∀ a : P, closure {q : P | W q 0 ≠ 0} ⊆ (extChartAt (𝓡 4) a).source →
    Integrable pairing μ ∧ Integrable energy μ ∧
      (∫ q : P, pairing q ∂μ) = ∫ q : P, energy q ∂μ
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ad b r hGeom A DA T W hT hW hSupport Φ₀ firstT pairing energy a hChartSupport
  let τ : ASDAdjoint.Section E := fun q => W q 0
  have hτ : ASDAdjoint.SmoothSection E J τ :=
    original_smooth_scalar_tensor_has_smooth_native_section E J W hW
  let firstW := DA.val τ
  let secondT := AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT
  have hfst (q : P) (v : TangentSpace (𝓡 4) q) :
      firstT q v = T q (fun _ => v) := by
    change T q (Function.update 0 (0 : Fin 1) v) = _
    apply congrArg (T q)
    funext i
    fin_cases i
    simp
  let coord (a : P) (i : Fin 4) : CovariantSobolev.VectorField (n := 4) (M := P) :=
    nativeChartCoordinateField (𝓡 4) a (basis4 i)
  let α (a : P) (j : Fin 4) (z : Model4) :=
    let q := (extChartAt (𝓡 4) a).symm z
    inner ℝ (firstT q (coord a j q)) (τ q)
  let β (a : P) (i j : Fin 4) (z : Model4) :=
    let q := (extChartAt (𝓡 4) a).symm z
    inner ℝ (firstT q (coord a j q)) (firstW q (coord a i q))
  have hGerm (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (j : Fin 4) :
      ∃ Y : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P)) ∧
        ∀ᶠ q in 𝓝 ((extChartAt (𝓡 4) a).symm z), Y q = coord a j q := by
    let c := extChartAt (𝓡 4) a
    exact original_local_smooth_section_has_global_germ
      (F := Model4) (V := TangentSpace (𝓡 4) (M := P)) c.source (isOpen_extChartAt_source a)
      (c.symm z) (c.map_target hz) (coord a j)
      (fun _ hq => (LeviCivitaSmooth.coordinateField_smoothAt a (basis4 j) hq).contMDiffWithinAt)
  have hFirstT (Y : CovariantSobolev.VectorField (n := 4) (M := P))
      (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P))) :
      ASDAdjoint.SmoothSection E J (fun q => firstT q (Y q)) := by
    have he : (fun q => firstT q (Y q)) = (fun q => T q (fun _ => Y q)) :=
      funext fun q => hfst q (Y q)
    rw [he]
    exact contMDiffOn_univ.mp
      (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT univ isOpen_univ
        (fun _ => Y) (fun _ => hY.contMDiffOn))
  have hFirstW (Y : CovariantSobolev.VectorField (n := 4) (M := P))
      (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) P))) :
      ASDAdjoint.SmoothSection E J (fun q => firstW q (Y q)) :=
    original_native_scalar_covariant_directional_section_smooth E J g A.val.val DA W hW Y hY
  have hAlpha (a : P) (j : Fin 4) : ContDiffOn ℝ ∞ (α a j) (extChartAt (𝓡 4) a).target := by
    intro z hz
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    let f : P → ℝ := fun q => inner ℝ (firstT q (Y q)) (τ q)
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f :=
      (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          (fun q => firstT q (Y q)) τ (hFirstT Y hY) hτ).1
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] α a j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (τ q))
      filter_upwards [hYg] with q hq
      simp only [f, hq]
    exact ((coord_precompose_smooth hf hz).congr_of_eventuallyEq he.symm).contDiffWithinAt
  have hBeta (a : P) (i j : Fin 4) :
      ContDiffOn ℝ ∞ (β a i j) (extChartAt (𝓡 4) a).target := by
    intro z hz
    obtain ⟨X,hX,hXg⟩ := hGerm a z hz i
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    let f : P → ℝ := fun q => inner ℝ (firstT q (Y q)) (firstW q (X q))
    have hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f :=
      (same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          (fun q => firstT q (Y q)) (fun q => firstW q (X q))
          (hFirstT Y hY) (hFirstW X hX)).1
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] β a i j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (firstW q (coord a i q)))
      filter_upwards [hXg,hYg] with q hqX hqY
      simp only [f,hqX,hqY]
    exact ((coord_precompose_smooth hf hz).congr_of_eventuallyEq he.symm).contDiffWithinAt
  have hDerivative (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) (i j : Fin 4) :
      let q := (extChartAt (𝓡 4) a).symm z
      dir (α a j) z i - ∑ k : Fin 4, CovariantSobolev.christoffel g a z k i j * α a k z =
        inner ℝ (secondT q ![coord a i q, coord a j q]) (τ q) + β a i j z := by
    intro q
    obtain ⟨X,hX,hXg⟩ := hGerm a z hz i
    obtain ⟨Y,hY,hYg⟩ := hGerm a z hz j
    have hXq : q ∈ {p : P | X p = coord a i p} := mem_of_mem_nhds hXg
    have hYq : q ∈ {p : P | Y p = coord a j p} := mem_of_mem_nhds hYg
    change X q = coord a i q at hXq
    change Y q = coord a j q at hYq
    let ξ : ASDAdjoint.Section E := fun y => firstT y (Y y)
    let f : P → ℝ := fun y => inner ℝ (ξ y) (τ y)
    obtain ⟨hf,hfDeriv⟩ :=
      same_original_unitary_connection_derives_the_actual_adjoint_frobenius_pairing S A DA
          ξ τ (hFirstT Y hY) hτ
    have he : f ∘ (extChartAt (𝓡 4) a).symm =ᶠ[𝓝 z] α a j := by
      apply chart_precompose_germ hz
        (g := fun q => inner ℝ (firstT q (coord a j q)) (τ q))
      filter_upwards [hYg] with p hp
      simp only [f, ξ, hp]
    have hdir :
        dir (α a j) z i =
          inner ℝ (DA.val ξ q (X q)) (τ q) + β a i j z := by
      have hd := scalarCoordinate_chain a f z hz ((hf q).mdifferentiableAt (by simp)) (basis4 i)
      rw [he.fderiv_eq] at hd
      change mvfderiv (𝓡 4) f q (coord a i q) = dir (α a j) z i at hd
      rw [← hXq, hfDeriv] at hd
      simpa only [hXq, ξ, hYq, β, firstW] using hd.symm
    have hCJ :
        CovariantSobolev.leviCivitaFormula g Y X q =
          ∑ k : Fin 4, CovariantSobolev.christoffel g a z k i j • coord a k q := by
      rw [leviCivita_germ hXg hYg, chartCoordinate_leviCivita g a z hz i j]
      apply Finset.sum_congr rfl
      intro k _
      have h := nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 k) hz
      change coord a k q = chartFrame a z k at h
      rw [h]
    have hSecond :
        secondT q ![coord a i q, coord a j q] =
          DA.val ξ q (X q) - firstT q (CovariantSobolev.leviCivitaFormula g Y X q) := by
      rw [← hXq, ← hYq]
      change secondT q ![X q,Y q] = DA.val (fun p => firstT p (Y p)) q (X q) - _
      have he : (fun p => firstT p (Y p)) = (fun p => T p (fun _ => Y p)) :=
        funext fun p => hfst p (Y p)
      rw [he, hfst]
      have hd : ∀ i : Fin 2, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
          (fun x => (⟨x, (![X,Y] i) x⟩ : TangentBundle (𝓡 4) P)) q := by
        intro i
        fin_cases i
        · exact (hX q).mdifferentiableAt (by simp)
        · exact (hY q).mdifferentiableAt (by simp)
      have hstep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor
        E J g DA.val T hT q ![X,Y] hd
      have hev : (fun i : Fin 2 => (![X,Y] i) q) = ![X q,Y q] := by
        funext i; fin_cases i <;> rfl
      have htail (i : Fin 1) : ![X,Y] i.succ = Y := by
        fin_cases i; rfl
      have hup (i : Fin 1) : Function.update (fun _ : Fin 1 => Y) 0 (leviCivitaFormula g Y X) i =
          leviCivitaFormula g Y X := by
        fin_cases i; simp
      rw [hev] at hstep
      change AdjointFirstCovariantTensor.firstTensor E J g DA.val T hT q ![X q,Y q] = _
      rw [← hstep]
      simp only [covariantStep, htail, Matrix.cons_val_zero, Fin.sum_univ_one, hup]
    rw [hdir, hSecond, hCJ]
    rw [inner_sub_left]
    simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
    change _ + β a i j z - (∑ k : Fin 4, christoffel g a z k i j * α a k z) =
      _ - (∑ k : Fin 4, christoffel g a z k i j * α a k z) + β a i j z
    ring
  have hNativeEnergy (q : P) : energy q =
      ∑ i : Fin 4, inner ℝ (firstT q (CovariantSobolev.metricFrame g q i))
        (firstW q (CovariantSobolev.metricFrame g q i)) := by
    rfl
  have hNativePairing (q : P) : pairing q =
      -(∑ i : Fin 4, inner ℝ (secondT q
        ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) (τ q)) := by
    change inner ℝ (-(∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val T 1 q
      ![metricFrame g q i, metricFrame g q i])) (τ q) = _
    rw [inner_neg_left,sum_inner]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w => inner ℝ w (τ q))
      (congrFun (AdjointFirstCovariantTensor.firstTensor_full_value E J g DA.val T hT q) _).symm
  have hEnergyChart (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
      energy ((extChartAt (𝓡 4) a).symm z) =
        ∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.chartMetric g a z)⁻¹ i j * β a i j z := by
    let q := (extChartAt (𝓡 4) a).symm z
    let B := ordered_inner (firstT q).toLinearMap (firstW q).toLinearMap
    rw [hNativeEnergy]
    exact chart_metric_trace_readout g a z hz B
  have hPairingChart (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
      pairing ((extChartAt (𝓡 4) a).symm z) =
        -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.chartMetric g a z)⁻¹ i j *
          inner ℝ (secondT ((extChartAt (𝓡 4) a).symm z)
            ![coord a i ((extChartAt (𝓡 4) a).symm z),coord a j ((extChartAt (𝓡 4) a).symm z)])
            (τ ((extChartAt (𝓡 4) a).symm z))) := by
    let q := (extChartAt (𝓡 4) a).symm z
    let B := (innerSL ℝ (τ q)).toLinearMap.compMultilinearMap (secondT q).toMultilinearMap
    rw [hNativePairing]
    congr 1
    have hB (v : Fin 2 → TangentSpace (𝓡 4) q) : B v = inner ℝ (secondT q v) (τ q) := by
      change inner ℝ (τ q) (secondT q v) = _
      exact real_inner_comm _ _
    have hd := chart_metric_trace_readout g a z hz B
    change (∑ i : Fin 4, B ![metricFrame g q i,metricFrame g q i]) =
      ∑ i : Fin 4, ∑ j : Fin 4, (chartMetric g a z)⁻¹ i j • B ![coord a i q,coord a j q] at hd
    calc
      _ = ∑ i : Fin 4, B ![metricFrame g q i,metricFrame g q i] :=
        Finset.sum_congr rfl fun i _ => (hB _).symm
      _ = _ := hd.trans (Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ => (chartMetric g a z)⁻¹ i j * t) (hB _))
  let V (a : P) (i : Fin 4) (z : Model4) :=
    ∑ j : Fin 4, (CovariantSobolev.chartMetric g a z)⁻¹ i j * α a j z
  have hV (a : P) (i : Fin 4) : ContDiffOn ℝ ∞ (V a i) (extChartAt (𝓡 4) a).target :=
    ContDiffOn.sum fun j _ => (inverse_chart_metric_smooth g a i j).mul (hAlpha a j)
  let D (a : P) (z : Model4) :=
    ∑ i : Fin 4, (dir (V a i) z i +
      ∑ j : Fin 4, CovariantSobolev.christoffel g a z i i j * V a j z)
  have hDiv (a : P) (z : Model4) (hz : z ∈ (extChartAt (𝓡 4) a).target) :
      D a z = energy ((extChartAt (𝓡 4) a).symm z) -
        pairing ((extChartAt (𝓡 4) a).symm z) := by
    have hc := chartwise_divergence_formula g a (α a) (hAlpha a) z hz
    change D a z = _ at hc
    rw [hc, hEnergyChart a z hz, hPairingChart a z hz]
    simp_rw [hDerivative a z hz, mul_add, Finset.sum_add_distrib]
    ring
  have hEnergyC (a : P) :
      ContDiffOn ℝ ∞ (energy ∘ (extChartAt (𝓡 4) a).symm) (extChartAt (𝓡 4) a).target := by
    have hSum : ContDiffOn ℝ ∞ (fun z : Model4 => ∑ i : Fin 4, ∑ j : Fin 4,
        (chartMetric g a z)⁻¹ i j * β a i j z) (extChartAt (𝓡 4) a).target := by
      apply ContDiffOn.sum
      intro i _
      apply ContDiffOn.sum
      intro j _
      exact (inverse_chart_metric_smooth g a i j).mul (hBeta a i j)
    exact hSum.congr fun z hz => hEnergyChart a z hz
  have hDivC (a : P) : ContDiffOn ℝ ∞ (D a) (extChartAt (𝓡 4) a).target := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.add
    · exact ((hV a i).fderiv_of_isOpen (isOpen_extChartAt_target a) (by simp)).clm_apply contDiffOn_const
    · exact ContDiffOn.sum fun j _ => (ChartLeviCivita.christoffel_smooth g a i i j).mul (hV a j)
  have hPairingC (a : P) :
      ContDiffOn ℝ ∞ (pairing ∘ (extChartAt (𝓡 4) a).symm) (extChartAt (𝓡 4) a).target :=
    ((hEnergyC a).sub (hDivC a)).congr fun z hz => by
      change pairing ((extChartAt (𝓡 4) a).symm z) =
        energy ((extChartAt (𝓡 4) a).symm z) - D a z
      rw [hDiv a z hz]
      ring



  have hτZero (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : τ q = 0 := by
    by_contra hn
    exact hq (subset_closure hn)
  have hEnergyZero (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : energy q = 0 := by
    have hn : ∀ᶠ p in 𝓝 q, τ p = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hq] with p hp
      exact hτZero p hp
    have hd := DA.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hτ q).mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection _ _)
      (Filter.univ_mem : (Set.univ : Set P) ∈ 𝓝 q) hn
    have hDzero : firstW q = 0 := hd.trans DA.val.isCovariantDerivativeOnUniv.zero
    rw [hNativeEnergy]
    simp only [hDzero, zero_apply, inner_zero_right, Finset.sum_const_zero]
  have hPairingZero (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : pairing q = 0 := by
    change inner ℝ (Φ₀ q) (τ q) = 0
    rw [hτZero q hq,inner_zero_right]
  have hContinuous (f : P → ℝ)
      (hf : ∀ a : P, ContDiffOn ℝ ∞ (f ∘ (extChartAt (𝓡 4) a).symm)
        (extChartAt (𝓡 4) a).target) : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro q
    let c := extChartAt (𝓡 4) q
    have hq : q ∈ c.source := mem_extChartAt_source q
    have hcn := (isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds hq
    have hcz := (isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds (c.map_source hq)
    have hs : ContinuousAt c q := (continuousOn_extChartAt (I := 𝓡 4) q q hq).continuousAt hcn
    have h := (((hf q (c q) (c.map_source hq)).continuousWithinAt).continuousAt hcz).comp hs
    apply h.congr_of_eventuallyEq
    filter_upwards [hcn] with y hy
    exact congrArg f (c.left_inv hy).symm
  let : IsLocallyFiniteMeasure μ := actual_metric_volume_locally_finite g μ hGeom.volume
  have hPI : Integrable pairing μ := (hContinuous pairing hPairingC).integrable_of_hasCompactSupport
    (hSupport.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => by
      by_contra hn; exact hq (hPairingZero q hn)) isClosed_closure))
  have hEI : Integrable energy μ := (hContinuous energy hEnergyC).integrable_of_hasCompactSupport
    (hSupport.of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => by
      by_contra hn; exact hq (hEnergyZero q hn)) isClosed_closure))
  let c := extChartAt (𝓡 4) a
  let X : CovariantSobolev.VectorField (n := 4) (M := P) :=
    fun q => if q ∈ c.source then ∑ i : Fin 4, V a i (c q) • coord a i q else 0
  have hXZ (q : P) (hq : q ∉ closure {p : P | W p 0 ≠ 0}) : X q = 0 := by
    by_cases hqc : q ∈ c.source
    · have hA (j : Fin 4) : α a j (c q) = 0 := by
        change inner ℝ (firstT (c.symm (c q)) (coord a j (c.symm (c q)))) (τ (c.symm (c q))) = 0
        rw [c.left_inv hqc, hτZero q hq, inner_zero_right]
      have hV0 (i : Fin 4) : V a i (c q) = 0 := by simp [V,hA]
      simp [X,hqc,hV0]
    · simp [X,hqc]
  have hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) P)) := by
    intro q
    by_cases hq : q ∈ c.source
    · have hcn := (isOpen_extChartAt_source (I := 𝓡 4) a).mem_nhds hq
      have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model4) ∞ c q :=
        contMDiffAt_extChartAt' (I := 𝓡 4) (n := ∞) (by simpa [c,extChartAt_source] using hq)
      have hv (i : Fin 4) : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun q => V a i (c q)) q :=
        (contMDiffAt_iff_contDiffAt.mpr (((hV a i) (c q) (c.map_source hq)).contDiffAt
          ((isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds (c.map_source hq)))).comp q hc
      have H : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,∑ i : Fin 4, V a i (c p) • coord a i p⟩ :
            TangentBundle (𝓡 4) P)) q :=
        ContMDiffAt.sum_section fun i _ =>
          (hv i).smul_section (LeviCivitaSmooth.coordinateField_smoothAt a (basis4 i) hq)
      apply H.congr_of_eventuallyEq
      filter_upwards [hcn] with p hp
      have hx : X p = ∑ i : Fin 4, V a i (c p) • coord a i p := by
        unfold X
        exact ite_eq_left hp
      rw [hx]
    · have hn : q ∉ closure {p : P | W p 0 ≠ 0} := fun h => hq (hChartSupport h)
      have Hz : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p,0⟩ : TangentBundle (𝓡 4) P)) q := contMDiffAt_zeroSection ℝ (TangentSpace (𝓡 4) (M := P))
      apply Hz.congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with p hp
      rw [hXZ p hp]
  have hSupportX : closure {q : P | X q ≠ 0} ⊆ closure {p : P | W p 0 ≠ 0} := by
    apply closure_minimal _ isClosed_closure
    intro q hq
    by_contra h
    exact hq (hXZ q h)
  have hXread (z : Model4) (hz : z ∈ c.target) (i : Fin 4) : CovariantSobolev.chartVector a X z i = V a i z := by
    apply chart_lift_coordinate_value a X hz (fun i => V a i z)
    change X (c.symm z) = ∑ j : Fin 4, V a j z • chartFrame a z j
    unfold X
    split
    · rw [c.right_inv hz]
      apply Finset.sum_congr rfl
      intro j _
      have hh := nativeChartCoordinateField_inverseChart (𝓡 4) a (basis4 j) hz
      change coord a j (c.symm z) = chartFrame a z j at hh
      rw [hh]
    · exact False.elim (‹c.symm z ∉ c.source› (c.map_target hz))
  let dx := fun z => ∑ i : Fin 4,
    (dir (fun y => CovariantSobolev.chartVector a X y i) z i +
      ∑ j : Fin 4, CovariantSobolev.christoffel g a z i i j * CovariantSobolev.chartVector a X z j)
  have hdx (z : Model4) (hz : z ∈ c.target) : dx z = D a z := by
    have hE (i : Fin 4) : (fun y => CovariantSobolev.chartVector a X y i) =ᶠ[𝓝 z] V a i := by
      filter_upwards [(isOpen_extChartAt_target (I := 𝓡 4) a).mem_nhds hz] with y hy
      exact hXread y hy i
    simp only [dx,D,dir,hXread z hz,fun i => (hE i).fderiv_eq (𝕜 := ℝ)]
  obtain ⟨_,_,hZero⟩ :=
    (same_original_chart_native_divergence_integrates_to_zero_in_its_metric_volume S hGeom a).2
      X hXs ⟨hSupport.of_isClosed_subset isClosed_closure hSupportX,hSupportX.trans hChartSupport⟩
  change (∫ q : P, dx (c q) ∂(μ.restrict c.source)) = 0 at hZero
  have hEq : (fun q : P => energy q - pairing q) =ᵐ[μ.restrict c.source] fun q => dx (c q) := by
    filter_upwards [ae_restrict_mem (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
      (μ := μ)] with q hq
    rw [hdx (c q) (c.map_source hq), hDiv a (c q) (c.map_source hq),c.left_inv hq]
  have hZero' : (∫ q : P, energy q - pairing q ∂μ) = 0 := by
    calc
      _ = ∫ q : P, energy q - pairing q ∂(μ.restrict c.source) := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
          rw [hEnergyZero q (fun h => hq (hChartSupport h)),
              hPairingZero q (fun h => hq (hChartSupport h)),sub_zero]
      _ = _ := (integral_congr_ae hEq).trans hZero
  refine ⟨hPI,hEI,?_⟩
  rw [integral_sub hEI hPI] at hZero'
  exact (sub_eq_zero.mp hZero').symm

private theorem compactGreen :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let b := ASDDomains.coefficientBasis;
  let r := ASDDomains.coefficientDimension;
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val)
    (T : ASDAdjoint.CovariantTensor E 1) (W : ASDAdjoint.CovariantTensor E 0),
    CovariantSobolev.SmoothTensor ad T → CovariantSobolev.SmoothTensor ad W →
    IsCompact (closure {q : P | W q 0 ≠ 0}) →
    let Φ := fun (q : P) =>
      -(∑ i : Fin 4, CovariantSobolev.jetAt ad g DA.val T 1 q
        ![metricFrame g q i,metricFrame g q i])
    let X := fun q : P => (T q).toContinuousLinearMap 0 0
    let pairing := fun q : P => inner ℝ (Φ q) (W q 0);
    let energy := fun q : P => ∑ i : Fin 4, inner ℝ (X q (metricFrame g q i))
      (DA.val (fun p => W p 0) q (metricFrame g q i));
    Integrable pairing μ ∧ Integrable energy μ ∧
      (∫ q : P, pairing q ∂μ) = ∫ q : P, energy q ∂μ
:= by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.ambientT2
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro g μ ad b r hGeom A DA T W hT hW hSupport Φ₀ firstT pairing energy
  let := G.ambientSecondCountable
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Model4 P
  let : SigmaCompactSpace P := inferInstance
  obtain ⟨Φ,hSub⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (𝓡 4) (s := closure {q : P | W q 0 ≠ 0}) isClosed_closure
  let C := closure {q : P | W q 0 ≠ 0}
  have hI : {i | (tsupport (Φ i) ∩ C).Nonempty}.Finite :=
    Φ.locallyFinite.closure.finite_nonempty_inter_compact hSupport
  let I := hI.toFinset
  let Wi : C → ASDAdjoint.CovariantTensor E 0 := fun i q => Φ i q • W q
  have hWi (i : C) : CovariantSobolev.SmoothTensor ad (Wi i) :=
    original_smooth_scalar_mul_tensor E J (Φ i) (Φ i).contMDiff 0 W hW
  have hWiValue (i : C) (q : P) : Wi i q 0 = Φ i q • W q 0 := rfl
  have hKWi (i : C) : closure {q : P | Wi i q 0 ≠ 0} ⊆ tsupport (Φ i) ∩ C := by
    apply closure_minimal _ (isClosed_closure.inter isClosed_closure)
    intro q hq
    apply And.intro <;> apply subset_closure
    · by_contra h
      exact hq (by rw [hWiValue, Function.notMem_support.mp h, zero_smul])
    · by_contra h
      have hz : W q 0 = 0 := Classical.not_not.mp h
      exact hq (by rw [hWiValue, hz, smul_zero])
  have hResult (i : C) :=
    chartGreen S hGeom A DA T (Wi i) hT (hWi i)
      (hSupport.of_isClosed_subset isClosed_closure ((hKWi i).trans inter_subset_right))
      i.val ((hKWi i).trans (inter_subset_left.trans
        (by simpa only [extChartAt_source] using hSub i)))
  have hPartition (q : P) (hq : q ∈ C) : ∑ i ∈ I, Φ i q = 1 := by
    have hF : Function.support (fun i : C => Φ i q) ⊆ I := by
      intro i hi
      exact hI.mem_toFinset.mpr ⟨q,subset_closure hi,hq⟩
    rw [← finsum_eq_sum_of_support_subset _ hF]
    exact Φ.sum_eq_one hq
  have hSum (q : P) : (∑ i ∈ I, Wi i q 0) = W q 0 := by
    change (∑ i ∈ I, Φ i q • W q 0) = _
    by_cases hq : q ∈ C
    · rw [← Finset.sum_smul, hPartition q hq, one_smul]
    · have hWq : W q 0 = 0 := by
        by_contra hn
        exact hq (subset_closure hn)
      simp only [hWq, smul_zero, Finset.sum_const_zero]
  have hP (q : P) : (∑ i ∈ I, inner ℝ (Φ₀ q) (Wi i q 0)) = pairing q := by
    rw [← inner_sum,hSum]
  have hSect (i : C) : ASDAdjoint.SmoothSection E J (fun q => Wi i q 0) :=
    original_smooth_scalar_tensor_has_smooth_native_section E J (Wi i) (hWi i)
  have hCovSum (s : Finset C) (q : P) :
      DA.val (fun p => ∑ i ∈ s, Wi i p 0) q =
        ∑ i ∈ s, DA.val (fun p => Wi i p 0) q := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact DA.val.isCovariantDerivativeOnUniv.zero
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hS : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun p => (⟨p, ∑ i ∈ s, Wi i p 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) q :=
        ContMDiffAt.sum_section fun i _ => hSect i q
      have hA := DA.val.isCovariantDerivativeOnUniv.add
        ((hSect a q).mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))
      exact hA.trans (congrArg (fun v => DA.val (fun p => Wi a p 0) q + v) ih)
  let E₁ := fun (U : ASDAdjoint.CovariantTensor E 0) (q : P) =>
    ∑ i : Fin 4, inner ℝ (firstT q (metricFrame g q i))
      (DA.val (fun p => U p 0) q (metricFrame g q i))
  have hE (q : P) : (∑ i ∈ I, E₁ (Wi i) q) = energy q := by
    dsimp only [E₁,energy]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [← inner_sum]
    congr 1
    let v := metricFrame g q l
    have hJet : (∑ i ∈ I, DA.val (fun p => Wi i p 0) q v) = DA.val (fun p => W p 0) q v := by
      rw [← show (∑ i ∈ I, DA.val (fun p => Wi i p 0) q) v =
          ∑ i ∈ I, DA.val (fun p => Wi i p 0) q v from sum_apply ..,
        ← hCovSum]
      rw [show (fun p => ∑ i ∈ I, Wi i p 0) = (fun p => W p 0) from funext hSum]
    exact hJet
  have hPInt (i : C) : Integrable (fun q => inner ℝ (Φ₀ q) (Wi i q 0)) μ := (hResult i).1
  have hEInt (i : C) : Integrable (fun q => E₁ (Wi i) q) μ := (hResult i).2.1
  have hPfun : pairing = fun q => ∑ i ∈ I, inner ℝ (Φ₀ q) (Wi i q 0) :=
    funext fun q => (hP q).symm
  have hEfun : energy = fun q => ∑ i ∈ I, E₁ (Wi i) q :=
    funext fun q => (hE q).symm
  rw [hPfun,hEfun]
  refine ⟨integrable_finsetSum I (fun i _ => hPInt i),integrable_finsetSum I (fun i _ => hEInt i),?_⟩
  rw [integral_finsetSum I (fun i _ => hPInt i),integral_finsetSum I (fun i _ => hEInt i)]
  exact Finset.sum_congr rfl fun i _ => (hResult i).2.2

/-- When the longitudinal generator is parallel for the actual connection, the
commutator term in the metric trace is exactly the derivative of that generator
inside the Frobenius pairing. No regularity of the background coefficient enters. -/
private theorem contractTrace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (J R : ASDAdjoint.AdjointFiber V) (a U J' : Fin 4 → ASDAdjoint.AdjointFiber V)
    (Z : Fin 4 → Fin 4 → ASDAdjoint.AdjointFiber V) (c : Fin 4 → Fin 4 → ℝ)
    (hJ : ∀ i s, ASDAdjoint.AdjointFiber.toEnd V (J' i) s =
      ASDAdjoint.AdjointFiber.toEnd V J (ASDAdjoint.AdjointFiber.toEnd V (a i) s) -
      ASDAdjoint.AdjointFiber.toEnd V (a i) (ASDAdjoint.AdjointFiber.toEnd V J s))
    (hR : ∀ s, ASDAdjoint.AdjointFiber.toEnd V R s =
      ∑ i, ∑ j, c i j • (ASDAdjoint.AdjointFiber.toEnd V (Z i j) s +
        ASDAdjoint.AdjointFiber.toEnd V (a i) (ASDAdjoint.AdjointFiber.toEnd V (U j) s) -
        ASDAdjoint.AdjointFiber.toEnd V (U j) (ASDAdjoint.AdjointFiber.toEnd V (a i) s))) :
    inner ℝ J R =
      ∑ i, ∑ j, c i j * (inner ℝ (Z i j) J + inner ℝ (U j) (J' i)) := by
  classical
  let L := fun x : ASDAdjoint.AdjointFiber V => (ASDAdjoint.AdjointFiber.toEnd V x).toLinearMap
  let trR : Module.End ℂ V →ₗ[ℝ] ℝ :=
    (-(1/2 : ℝ)) • (Complex.reLm.comp ((LinearMap.trace ℂ V).restrictScalars ℝ))
  have hpair (x y : ASDAdjoint.AdjointFiber V) : inner ℝ x y = trR (L x * L y) := by
    change (inner ℂ x.val y.val).re = _
    rw [ASDAdjoint.FrobeniusEnd.inner_eq_trace]
    have hstar : (ASDAdjoint.FrobeniusEnd.toEnd V x.val).adjoint =
        - ASDAdjoint.FrobeniusEnd.toEnd V x.val := x.property.1
    rw [hstar]
    change ((1 / 2 : ℂ) * LinearMap.trace ℂ V (-(L x * L y))).re =
      -(1/2 : ℝ) * (LinearMap.trace ℂ V (L x * L y)).re
    rw [map_neg]
    simp [Complex.mul_re] <;> ring
  have hJ' (i : Fin 4) : L (J' i) = L J * L (a i) - L (a i) * L J := by
    ext s; exact hJ i s
  have hR' : L R = ∑ i, ∑ j, c i j •
      (L (Z i j) + (L (a i) * L (U j) - L (U j) * L (a i))) := by
    ext s
    rw [show L R s = _ from hR s]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Module.End.mul_apply, ← add_sub_assoc]
    rfl
  have hcycle (i j : Fin 4) :
      trR (L J * (L (a i) * L (U j) - L (U j) * L (a i))) =
      trR (L (J' i) * L (U j)) := by
    rw [hJ']
    exact congrArg (fun z : ℂ => -(1/2 : ℝ) * z.re)
      (LinearMap.trace_lie_mul_eq (L J) (L (a i)) (L (U j))).symm
  rw [hpair, hR']
  simp only [Finset.mul_sum, mul_smul_comm, mul_add, map_sum, map_smul, map_add, hcycle,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm J _, real_inner_comm (J' i) _, hpair, hpair]


private theorem boundFlux (φ H C δ t ψ : ℝ)
    (hH : 0 ≤ H) (hδ : 0 < δ)
    (ht : 0 ≤ t) (htφ : t * φ ≤ C) (hφ : 0 ≤ φ)
    (hψ : 0 ≤ ψ) (hψ' : ψ ≤ 1)
    (a d y : Fin 4 → ℝ) (hy : ∀ i, |y i| ≤ φ * H) :
    |∑ i : Fin 4, (t * a i + ψ * d i) * y i| ≤
        (∑ i : Fin 4, |d i|) * (φ^2 + H^2) + (4 * δ) * H^2 +
          ((C : ℝ) ^ 2 / δ) * (∑ i : Fin 4, a i ^ 2) := by
  have h0 : 0 ≤ C := (mul_nonneg ht hφ).trans htφ
  have hterm (i : Fin 4) : |(t * a i + ψ * d i) * y i| ≤
      |d i| * (φ^2 + H^2) + δ * H^2 + ((C : ℝ) ^ 2 / δ) * a i ^ 2 := by
    have hyoung : |a i| * (C * H) ≤ δ * H^2 + ((C : ℝ) ^ 2 / δ) * a i ^ 2 := by
      rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hδ]
      have he : 0 ≤ δ * |a i| * C * H := by positivity
      have sq := sq_nonneg (δ * H - C * |a i|)
      rw [sub_sq,mul_pow,mul_pow,sq_abs] at sq
      nlinarith only [sq,he]
    have hw : φ * H ≤ φ^2 + H^2 := by nlinarith [sq_nonneg (φ-H)]
    have ht' : t * (φ * H) ≤ C * H := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right htφ hH
    have hs : ψ * (φ * H) ≤ φ^2 + H^2 :=
      (mul_le_of_le_one_left (mul_nonneg hφ hH) hψ').trans hw
    rw [abs_mul]
    calc
      _ ≤ (|t * a i| + |ψ * d i|) * (φ * H) :=
        mul_le_mul (abs_add_le _ _) (hy i) (abs_nonneg _) (by positivity)
      _ = |d i| * (ψ * (φ * H)) + |a i| * (t * (φ * H)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg hψ];ring
      _ ≤ |d i| * (φ^2+H^2) + (δ*H^2 + ((C : ℝ) ^ 2 / δ) * a i ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
          ((mul_le_mul_of_nonneg_left ht' (abs_nonneg _)).trans hyoung)
      _ = _ := (add_assoc _ _ _).symm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hterm i)).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum]
  exact le_of_eq (by ring)


private theorem eraseAxis {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ} (hf : Integrable f μ) (ψ : ℕ → α → ℝ)
    (hψ : ∀ k, Measurable (ψ k)) (hb : ∀ k x, 0 ≤ ψ k x ∧ ψ k x ≤ 1)
    (hp : ∀ x, ∀ᶠ k in atTop, ψ k x = 1)
    (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (U A C : ℝ)
    (hest : ∀ k, ∀ δ : ℝ, 0 < δ →
      |∫ x, ψ k x * f x ∂μ| ≤ U + (4 * δ) * A + ((C : ℝ) ^ 2 / δ) * g k) :
    |∫ x, f x ∂μ| ≤ U := by
  have ht : Tendsto (fun k => ∫ x, ψ k x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun k x => ψ k x * f x)
      (fun x => |f x|) (fun k => (hψ k).aestronglyMeasurable.mul hf.1) hf.abs ?_ ?_
    · intro k
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb k x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb k x).2
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hp x] with k hk
      rw [hk,one_mul]
  have hε (δ : ℝ) (hδ : 0 < δ) : |∫ x, f x ∂μ| ≤ U + (4 * δ) * A := by
    have hl : Tendsto (fun k => U + (4 * δ) * A + ((C : ℝ) ^ 2 / δ) * g k) atTop
        (𝓝 (U + (4 * δ) * A)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := U + (4 * δ) * A)).add (hg.const_mul ((C : ℝ) ^ 2 / δ))
    exact le_of_tendsto_of_tendsto' ht.abs hl (fun k => hest k δ hδ)
  have ht' : Tendsto (fun δ : ℝ => U + (4 * δ) * A) (𝓝[>] (0 : ℝ)) (𝓝 U) := by
    have hd : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul, add_zero] using
      (tendsto_const_nhds (x := U)).add ((hd.const_mul 4).mul_const A)
  exact ge_of_tendsto ht' (eventually_mem_nhdsWithin.mono hε)

private theorem eraseEnds {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f W : α → ℝ} (hf : Integrable f μ) (hW : Integrable W μ) (hW₀ : ∀ x, 0 ≤ W x)
    (θ D : ℕ → α → ℝ) (B : ℝ)
    (hθ : ∀ n, Measurable (θ n)) (hb : ∀ n x, 0 ≤ θ n x ∧ θ n x ≤ 1)
    (hD : ∀ n, Measurable (D n)) (hd : ∀ n x, 0 ≤ D n x ∧ D n x ≤ B)
    (hp : ∀ x, ∀ᶠ n in atTop, θ n x = 1 ∧ D n x = 0)
    (hest : ∀ n, |∫ x, θ n x * f x ∂μ| ≤ ∫ x, D n x * W x ∂μ) :
    (∫ x, f x ∂μ) = 0 := by
  have ht : Tendsto (fun n => ∫ x, θ n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => θ n x * f x)
      (fun x => |f x|) (fun n => (hθ n).aestronglyMeasurable.mul hf.1) hf.abs ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb n x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb n x).2
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hp x] with n hn
      rw [hn.1,one_mul]
  have hs : Tendsto (fun n => ∫ x, D n x * W x ∂μ) atTop (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => D n x * W x)
      (fun x => B * W x) (fun n => (hD n).aestronglyMeasurable.mul hW.1)
      (hW.const_mul B) ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd n x).1, abs_of_nonneg (hW₀ x)]
      exact mul_le_mul_of_nonneg_right (hd n x).2 (hW₀ x)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hp x] with n hn
      rw [hn.2,zero_mul]
  rw [integral_zero] at hs
  exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' ht.abs hs hest)

/-- The two ends are removed only after the capacitary cutoff at each fixed
ambient compact support. The bound for the weight is local to this support. -/
private theorem physicalCutoff :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (f H : P → ℝ),
      Integrable f μ → Integrable (fun q => H q ^ 2) μ →
      Integrable (fun q => φ q ^ 2) μ → (∀ q, 0 ≤ H q) → (∀ q, 0 < φ q) →
      (∀ K₀ : Set (Completion.Ambient disk), IsCompact K₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C) →
    ∀ y : P → Fin 4 → ℝ, (∀ q i, |y q i| ≤ φ q * H q) →
      (∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
        let flux := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * y q i
        Integrable (fun q => χ q * f q + flux q) μ ∧
          (∫ q, χ q * f q + flux q ∂μ) = 0) → (∫ q, f q ∂μ) = 0 := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad b Adj Read Tan TanMap fixedTan
    hTan _hφsm f H hf hH2 hφ2 hH hφ hloc y hy hIBP
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  obtain ⟨region, readTime, _anchor, _hregionEq, hdisj, hopen, hregion, _htimeEq,
      _htimeMeas, htime, _⟩ :=
    OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder.the_original_two_open_ends_supply_the_literal_region_time_origins_and_product_measure
      S hGeom
  obtain ⟨Λ, _hAnchor, _hΛ, hcutoffs⟩ :=
    OriginalASDSameMovingFullAxisCutoffSuppliesEveryActualGreenTest.the_same_original_moving_two_end_cutoff_has_compact_full_cover_green_data
      S hTan hGeom region readTime hopen hdisj hregion htime
  dsimp only at hcutoffs
  obtain ⟨_, hcut, hgerm, ⟨B,hB,hderB⟩, hdata, _⟩ := hcutoffs
  let θA := fun (n : ℕ) (x : Completion.Ambient disk) =>
    1 - Λ false (3+(n : ℝ)) x - Λ true (3+(n : ℝ)) x
  let θ := fun (n : ℕ) (q : P) => θA n q.val
  let D := fun n q => ∑ i : Fin 4, |mvfderiv (𝓡 4) (θ n) q (metricFrame g q i)|
  let W := fun q => φ q ^ 2 + H q ^ 2
  have hW : Integrable W μ := hφ2.add hH2
  have hθm (n : ℕ) : Measurable (θ n) := (hcut n).1.continuous.measurable
  have hb (n : ℕ) (q : P) : 0 ≤ θ n q ∧ θ n q ≤ 1 := (hcut n).2.1 q
  have hD (n : ℕ) : Measurable (D n) :=
    Finset.measurable_sum Finset.univ (fun i _ => by
      simpa only [Real.norm_eq_abs] using Measurable.norm ((hdata n).2.2.2.1 i))
  have hd (n : ℕ) (q : P) : 0 ≤ D n q ∧ D n q ≤ 4*B := by
    refine ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
    have hframe (i : Fin 4) : g.tensor q (metricFrame g q i) (metricFrame g q i) = 1 := by
      let e := CFCMetricReadout.originalMetricONB g q
      have hs : inner ℝ (e i) (e i) = 1 := by
        rw [real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one i,one_pow]
      dsimp only [e] at hs
      rw [CFCMetricReadout.originalMetricONB_full_value] at hs
      exact hs
    refine (Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin 4) _ =>
      hderB n q (metricFrame g q i) (hframe i))).trans ?_
    simp
  have hp (q : P) : ∀ᶠ n in atTop, θ n q = 1 ∧ D n q = 0 := by
    filter_upwards [hgerm q, tendsto_natCast_atTop_atTop.eventually
        (eventually_gt_atTop (max (readTime false q) (readTime true q)))] with n hn hle
    refine ⟨hn.eq_of_nhds,?_⟩
    have he : mvfderiv (𝓡 4) (θ n) q = 0 := by
      apply (hcut n).2.2.2.2 q
      intro e h
      have ht : readTime e q < (n : ℝ) := by
        cases e
        · exact (le_max_left _ _).trans_lt hle
        · exact (le_max_right _ _).trans_lt hle
      linarith [h.2.1]
    simp only [D, he, zero_apply, abs_zero, Finset.sum_const_zero]
  refine eraseEnds μ hf hW (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    θ D (4*B) hθm hb hD hd hp ?_
  intro n
  have htf := hf.bdd_mul (c := 1) (hθm n).aestronglyMeasurable
    (ae_of_all μ (fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hb n q).1]; exact (hb n q).2))
  have hdW := hW.bdd_mul (c := 4*B) (hD n).aestronglyMeasurable
    (ae_of_all μ (fun q => by rw [Real.norm_eq_abs, abs_of_nonneg (hd n q).1]; exact (hd n q).2))
  let K₀ := tsupport (θA n)
  have hK₀ : IsCompact K₀ := (hdata n).2.1
  obtain ⟨C,hC,hC'⟩ := hloc K₀ hK₀
  have htφ (q : P) : θ n q * φ q ≤ C := by
    by_cases h : q.val ∈ K₀
    · exact (mul_le_of_le_one_left (hφ q).le (hb n q).2).trans (hC' q h)
    · rw [show θ n q = 0 from image_eq_zero_of_notMem_tsupport (f := θA n) h, zero_mul]
      exact hC
  obtain ⟨ψ,hψ,hnear,hpt,hgInt,hgLim⟩ := actual_compact_axis_capacity S hGeom hTan K₀ hK₀
  let p := fun (k : ℕ) (q : P) => ψ k q.val
  have hsm (k : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (p k) :=
    (hψ k).1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := S.completion.complementOpen))
  let dg := fun k q => (gradDensity g (p k) q).toReal
  have hdm (k : ℕ) : AEMeasurable (gradDensity g (p k)) μ :=
    (gradDensity_measurable g hTan _ (hsm k)).aemeasurable
  have hdg (k : ℕ) : Integrable (dg k) μ :=
    integrable_toReal_of_lintegral_ne_top (hdm k) (hgInt k)
  have hg : Tendsto (fun k => ∫ q, dg k q ∂μ) atTop (𝓝 0) := by
    have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hgLim
    rw [ENNReal.toReal_zero] at hlim
    refine hlim.congr (fun k => ?_)
    exact (integral_toReal (hdm k) (ae_of_all μ (fun q => ENNReal.ofReal_lt_top))).symm
  refine eraseAxis μ htf p (fun k => (hsm k).continuous.measurable)
    (fun k q => (hψ k).2 q.val) hpt _ hg _ (∫ q, H q ^ 2 ∂μ) C ?_
  intro k δ hδ
  let χ := θ n * p k
  have hχ : HasCompactSupport χ := by
    let L := K₀ ∩ tsupport (ψ k)
    have hl : IsCompact L := hK₀.inter_right isClosed_closure
    have hs : L ⊆ Set.range (Subtype.val : P → Completion.Ambient disk) := by
      intro x hx
      have hx' : x ∉ range (Completion.surfaceMap disk) := by
        intro he
        have hz : ψ k =ᶠ[𝓝 x] (0 : Completion.Ambient disk → ℝ) := hnear k x ⟨hx.1,he⟩
        exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx.2
      exact ⟨⟨x,hx'⟩,rfl⟩
    have hk : IsCompact ((Subtype.val : P → Completion.Ambient disk) ⁻¹' L) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hl hs
    apply hk.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hk.isClosed
    intro q hq
    change θ n q * p k q ≠ 0 at hq
    exact ⟨subset_tsupport (θA n) (show θ n q ≠ 0 from left_ne_zero_of_mul hq),
      subset_tsupport (ψ k) (show p k q ≠ 0 from right_ne_zero_of_mul hq)⟩
  let flux := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * y q i
  have hχsm : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    (show ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (θ n) from (hcut n).1).mul (hsm k)
  have hIB := hIBP χ hχsm hχ
  have hχf : Integrable (fun q => χ q * f q) μ := by
    refine hf.bdd_mul (c := 1) hχsm.continuous.measurable.aestronglyMeasurable ?_
    filter_upwards with q
    have hq := (hψ k).2 q.val
    have hpq : 0 ≤ p k q ∧ p k q ≤ 1 := hq
    change ‖θ n q * p k q‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hb n q).1 hpq.1)]
    exact mul_le_one₀ (hb n q).2 hpq.1 hpq.2
  have hflux : Integrable flux μ := by
    have hi : Integrable (fun q => χ q * f q + flux q) μ := hIB.1
    have hh : (fun q => χ q * f q + flux q) - (fun q => χ q * f q) = flux := by
      ext q; simp only [Pi.sub_apply,add_sub_cancel_left]
    rw [← hh]
    exact hi.sub hχf
  have hz : (∫ q, χ q * f q + flux q ∂μ) = 0 := hIB.2
  rw [integral_add hχf hflux] at hz
  have he : (fun q => p k q * (θ n q * f q)) = (fun q => χ q * f q) := by
    funext q; change p k q * (θ n q * f q) = (θ n q * p k q) * f q; ring
  rw [he,eq_neg_of_add_eq_zero_left hz,abs_neg]
  have h1 : Integrable (fun q => D n q * W q + (4 * δ) * H q ^ 2) μ := hdW.add (hH2.const_mul (4 * δ))
  have h2 := (hdg k).const_mul ((C : ℝ) ^ 2 / δ)
  have heq : (∫ q, D n q * W q + (4 * δ) * H q ^ 2 + ((C : ℝ) ^ 2 / δ) * dg k q ∂μ) =
      (∫ q, D n q * W q ∂μ) + (4 * δ) * (∫ q, H q ^ 2 ∂μ) +
        ((C : ℝ) ^ 2 / δ) * (∫ q, dg k q ∂μ) := by
    rw [integral_add h1 h2, integral_add hdW (hH2.const_mul (4 * δ)),
      integral_const_mul, integral_const_mul]
  have h12 : Integrable (fun q => D n q * W q + (4 * δ) * H q ^ 2 + ((C : ℝ) ^ 2 / δ) * dg k q) μ := h1.add h2
  refine (abs_integral_le_integral_abs).trans ((integral_mono hflux.abs h12 ?_).trans heq.le)
  intro q
  have hder := mvfderiv_mul ((hcut n).1.mdifferentiableAt (x := q) (by simp))
    ((hsm k).mdifferentiableAt (x := q) (by simp))
  have he' : dg k q = ∑ i : Fin 4, (mvfderiv (𝓡 4) (p k) q (metricFrame g q i)) ^ 2 :=
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  dsimp only [flux,χ,D,W]
  rw [he']
  change mvfderiv (𝓡 4) (θ n * p k) q = _ at hder
  simp only [hder, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact boundFlux (φ q) (H q) C δ (θ n q) (p k q) (hH q) hδ
    (hb n q).1 (htφ q) (hφ q).le ((hψ k).2 q.val).1 ((hψ k).2 q.val).2
    (fun i => mvfderiv (𝓡 4) (p k) q (metricFrame g q i))
    (fun i => mvfderiv (𝓡 4) (θ n) q (metricFrame g q i)) (y q) (hy q)

/-- The first component of the fixed negative codifferential contributes with
the positive trace. The parallel equation accounts for the rough commutator. -/
private theorem testedCore :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) → (∀ q, 0 < φ q) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    ∀ (T : ASDAdjoint.CovariantTensor E 1) (r₀ : ASDAdjoint.CovariantTensor E 0),
    SmoothTensor ad T → SmoothTensor ad J →
    (∀ᵐ q ∂μ, ∀ s : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ (r₀ q (fun i => Fin.elim0 i)) s =
      ASDLinearization.negativeCodifferentialAction E S.adjoint g Aref Dref a T q s) →
    ∀ f : P → ℝ, (∀ᵐ q ∂μ, inner ℝ (J q 0) (r₀ q 0) = f q) →
    ∀ χ : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ → HasCompactSupport χ →
      let y := fun q i => inner ℝ (T q ![metricFrame g q i]) (J q 0)
      let flux := fun q => ∑ i : Fin 4, mvfderiv (𝓡 4) χ q (metricFrame g q i) * y q i
      Integrable (fun q => χ q * f q + flux q) μ ∧
        (∫ q, χ q * f q + flux q ∂μ) = 0 := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad b Adj Read Tan TanMap fixedTan
    _hTan _hφsm A a _hback J c₀ _hJ _hφ _hJc hpar T r₀ hT hJsm hcod f hf χ hχ hk y flux
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  let W : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • J q
  have hW : SmoothTensor ad W :=
    original_smooth_scalar_mul_tensor E S.adjoint χ hχ 0 J hJsm
  have hw : IsCompact (closure {q : P | W q 0 ≠ 0}) := by
    apply IsCompact.of_isClosed_subset hk isClosed_closure
    apply closure_mono
    intro q hq he
    change χ q = 0 at he
    apply hq
    change χ q • J q 0 = 0
    rw [he,zero_smul]
  let firstT := fun q : P => (T q).toContinuousLinearMap 0 0
  have hfst (q : P) (v : Tan q) : firstT q v = T q ![v] := by
    change T q (Function.update 0 (0 : Fin 1) v) = _
    apply congrArg (T q)
    funext i; fin_cases i; simp
  let jet := fun q => jetAt ad g Dref.val T 1 q
  let tr := fun q => ∑ i : Fin 4, jet q ![metricFrame g q i,metricFrame g q i]
  let J' := Dref.val (fun p => J p 0)
  let Φ := fun q => inner ℝ (-(tr q)) (W q 0)
  let Ξ := fun q => ∑ i : Fin 4, inner ℝ (firstT q (metricFrame g q i))
      (Dref.val (fun p => W p 0) q (metricFrame g q i))
  obtain ⟨hΦ,hΞ,he⟩ := compactGreen S hGeom Aref Dref T W hT hW hw
  change Integrable Φ μ at hΦ
  change Integrable Ξ μ at hΞ
  change (∫ q, Φ q ∂μ) = ∫ q, Ξ q ∂μ at he
  have hJsect := original_smooth_scalar_tensor_has_smooth_native_section E S.adjoint J hJsm
  have heq : (fun q => Ξ q - Φ q) =ᵐ[μ] (fun q => χ q * f q + flux q) := by
    filter_upwards [hpar,hcod,hf] with q hJq hcodq hfq
    let t := tangentFrame (n := 4) q
    let d := metricFrame g q
    let c := (metricGram g q)⁻¹
    have hct : inner ℝ (J q 0) (r₀ q 0) =
        ∑ i : Fin 4, ∑ j : Fin 4, c i j *
          (inner ℝ (jet q ![t i,t j]) (J q 0) + inner ℝ (T q ![t j]) (J' q (t i))) := by
      refine contractTrace _ _ (fun i => a q ![t i]) (fun j => T q ![t j])
        (fun i => J' q (t i)) (fun i j => jet q ![t i,t j]) (fun i j => c i j)
        (fun i s => hJq (t i) s) ?_
      intro s
      rw [show (0 : Fin 0 → Tan q) = (fun i => Fin.elim0 i) from Subsingleton.elim _ _]
      exact hcodq s
    have htr : tr q = ∑ i : Fin 4, ∑ j : Fin 4, c i j • jet q ![t i,t j] := by
      let Z := AdjointFirstCovariantTensor.firstTensor E S.adjoint g Dref.val T hT q
      have hval : ⇑Z = jet q :=
        AdjointFirstCovariantTensor.firstTensor_full_value E S.adjoint g Dref.val T hT q
      have hz := actual_metric_frame_trace g q Z.toMultilinearMap
      change (∑ i : Fin 4, Z ![d i,d i]) = ∑ i : Fin 4, ∑ j : Fin 4,
        c i j • Z ![t i,t j] at hz
      rw [hval] at hz
      exact hz
    have hpair : (∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i))) =
        ∑ i : Fin 4, ∑ j : Fin 4, c i j * inner ℝ (T q ![t j]) (J' q (t i)) := by
      have hb := actual_metric_frame_trace g q
        (ordered_inner (firstT q).toLinearMap (J' q).toLinearMap)
      change (∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i))) =
        ∑ i : Fin 4, ∑ j : Fin 4, c i j * inner ℝ (firstT q (t j)) (J' q (t i)) at hb
      rw [hb]
      simp only [hfst]
    have hf' : f q = inner ℝ (tr q) (J q 0) +
         ∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i)) := by
      rw [← hfq,hct,htr,hpair]
      simp only [sum_inner,real_inner_smul_left,mul_add,Finset.sum_add_distrib]
    have hWder : Dref.val (fun p => W p 0) q =
        χ q • J' q + (mvfderiv (𝓡 4) χ q).smulRight (J q 0) :=
      Dref.val.isCovariantDerivativeOnUniv.leibniz (σ := fun p => J p 0) (g := χ)
        ((hJsect q).mdifferentiableAt (by simp)) (hχ.mdifferentiableAt (by simp))
    have hphi : Φ q = -(χ q * inner ℝ (tr q) (J q 0)) := by
      change inner ℝ (-(tr q)) (χ q • J q 0) = _
      rw [inner_neg_left,real_inner_smul_right]
    have hxi : Ξ q = χ q * (∑ i : Fin 4, inner ℝ (firstT q (d i)) (J' q (d i))) +
        flux q := by
      dsimp only [Ξ,flux,y,d]
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [hWder]
      change inner ℝ (firstT q (metricFrame g q i))
        (χ q • J' q (metricFrame g q i) +
          (mvfderiv (𝓡 4) χ q (metricFrame g q i) : ℝ) • J q 0) = _
      simp only [inner_add_right,real_inner_smul_right,hfst]
    rw [hxi,hphi,hf']
    ring
  refine ⟨(hΞ.sub hΦ).congr heq,?_⟩
  rw [← integral_congr_ae heq,integral_sub hΞ hΦ,he,sub_self]

/-- Compatibility of the actual first row for every element of the original
closed graph; in particular no free Green pairing is used as a hypothesis. -/
theorem the_same_original_closed_coulomb_graph_annihilates_its_physical_parallel_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let ad := ASDAdjoint.AdjointModel
    let b := ASDDomains.coefficientBasis
    let Adj := ASDAdjoint.Fiber E
    let Read := fun (q : P) => CFCMetricReadout.originalTensorReadout (p := 0) (V := Adj) ad g q b
    let Tan := TangentSpace (𝓡 4) (M := P)
    let TanMap := Model 4 →L[ℝ] Model 4
    let fixedTan := fun a q : P =>
      ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q)
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (A : S.Configuration) (a : ASDAdjoint.CovariantTensor E 1),
      ASDLinearization.RepresentsBackground E S.adjoint S.atlas g μ Aref Dref m A a →
    ∀ (J : ASDAdjoint.CovariantTensor E 0)
      (c₀ : ASDLinearization.ScalarCore E S.adjoint S.atlas g μ Aref Dref m),
    (∀ q, ‖J q 0‖ = 1) → (∀ q, 0 < φ q) →
    c₀.val.val = (fun q => φ q • J q) →
    (∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => J p 0) q v) s =
      ASDAdjoint.AdjointFiber.toEnd _ (J q 0) (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s) -
      ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    ∀ w ∈ ASDLinearization.ClosedGraph E S.adjoint S.atlas g μ Aref Dref m φ a,
      let y := (WithLp.ofLp w.2).1.ofLp 0
      Integrable (fun q => φ q * inner ℝ (Read q (J q)) (y q)) μ ∧
      (∫ q, φ q * inner ℝ (Read q (J q)) (y q) ∂μ) = 0 := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref ad b Adj Read Tan TanMap fixedTan
    hTan hφsm A a hback J c₀ hJ hφ hJc hpar
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  let V₀ := fun i : Fin (m-1+1) =>
    ↥(Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 i.val) 2 μ)
  let j : V₀ 0 :=
    (ASDDomains.jetMap E S.adjoint S.atlas g μ Aref.val.val Dref 0 (m-1) c₀).ofLp 0
  have hj : ∀ᵐ q ∂μ, j q = φ q • Read q (J q) := by
    have h0 : ∀ᵐ q ∂μ, j q =
        CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) c₀.val.val 0 q := by
      exact (c₀.val.property.2 (0 : Fin (m-1+1))).coeFn_toLp
    filter_upwards [h0] with q hq
    rw [hq,← map_smul]
    have hq0 : c₀.val.val q = φ q • J q := congrFun hJc q
    rw [← hq0]
    apply WithLp.ofLp_injective 2
    funext i
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b q
       (CovariantSobolev.jetAt ad g Dref.val c₀.val.val 0 q
         (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2 =
       CovariantSobolev.metricFiberCoefficient ad b q
         (c₀.val.val q (fun l => CovariantSobolev.metricFrame g q (i.1 l))) i.2
    rw [one_mul]
    apply congrArg (fun x : Adj q => CovariantSobolev.metricFiberCoefficient ad b q x i.2)
    change c₀.val.val q _ = c₀.val.val q _
    exact congrArg (c₀.val.val q) (Subsingleton.elim _ _)
  have hread (q : P) (x : TangentSpace (𝓡 4) q [×0]→L[ℝ] Adj q) :
      ‖Read q x‖ ^ 2 = ‖x 0‖ ^ 2 := by
    let e₀ := CFCMetricReadout.originalMetricONB g q
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g q b e₀ x).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → TangentSpace (𝓡 4) (M := P) q => ‖x v‖ ^ 2)
      (Subsingleton.elim _ _)
  have hφ2 : Integrable (fun q => φ q ^ 2) μ := by
    refine (Lp.memLp j).norm.integrable_sq.congr ?_
    filter_upwards [hj] with q hq
    change ‖j q‖ ^ 2 = (φ q)^2
    rw [hq,norm_smul,mul_pow,hread,hJ,one_pow,mul_one,Real.norm_eq_abs,sq_abs]
  have hJsm : SmoothTensor ad J := by
    have h := original_smooth_scalar_mul_tensor E S.adjoint (fun q => (φ q)⁻¹)
      (hφsm.inv₀ (fun q => (hφ q).ne')) 0 c₀.val.val c₀.val.property.1
    have he : (fun q => (φ q)⁻¹ • c₀.val.val q) = J := by
      funext q; rw [hJc]; exact inv_smul_smul₀ (hφ q).ne' (J q)
    rw [he] at h
    exact h
  have hloc (K₀ : Set (Completion.Ambient disk)) (hK : IsCompact K₀) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q : P, q.val ∈ K₀ → φ q ≤ C := by
    obtain ⟨C,hC,hC'⟩ := same_scalar_fiber_value_bounded_on_ambient_compact S hGeom
      c₀.val.val c₀.val.property.1 c₀.property K₀ hK
    refine ⟨C,hC,?_⟩
    intro q hq
    have he := hC' q hq
    rw [hJc] at he
    change ‖φ q • J q 0‖ ≤ C at he
    rwa [norm_smul,hJ,mul_one,Real.norm_eq_abs,abs_of_pos (hφ q)] at he
  let X := ASDLinearization.SourceSpace μ m
  let Y := ASDLinearization.TargetSpace μ m
  let p₁ : Y →L[ℝ] ASDDomains.JetSpace μ 0 (m-1) := WithLp.fstL 2 ℝ _ _
  let p₀ : Y →L[ℝ] V₀ 0 := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := V₀) 0).comp p₁
  let Λ := (innerSL ℝ j).comp p₀
  let f := fun z : Y => fun q : P => φ q * inner ℝ (Read q (J q)) (p₀ z q)
  have hphys (z : Y) : Integrable (f z) μ ∧ Λ z = ∫ q, f z q ∂μ := by
    have he : (fun q => inner ℝ (j q) (p₀ z q)) =ᵐ[μ] f z := by
      filter_upwards [hj] with q hq
      dsimp only [f]
      rw [hq,real_inner_smul_left]
    refine ⟨(L2.integrable_inner (𝕜 := ℝ) j (p₀ z)).congr he,?_⟩
    change inner ℝ j (p₀ z) = _
    rw [L2.inner_def, integral_congr_ae he]
  have hcore : ASDLinearization.CoreGraph E S.adjoint S.atlas g μ Aref Dref m φ a ⊆
      {w : X × Y | Λ w.2 = 0} := by
    rintro ⟨x,z⟩ ⟨v,u₀,u₂,r₀,r₂,F,_hx,hz,_ht,hr₀,_hr₂,_hF,hcod,_hr⟩
    change Λ z = 0
    rw [(hphys z).2]
    let T := ASDLinearization.physicalVariation E S.adjoint S.atlas g μ Aref Dref m φ v
    have hT : SmoothTensor ad T :=
      original_smooth_scalar_mul_tensor E S.adjoint φ hφsm 1 v.val.val v.val.property.1
    have hr : ∀ᵐ q ∂μ, Read q (r₀ q) = φ q • p₀ z q := by
      have he : z = WithLp.toLp 2 (u₀.val,u₂.val) := hz
      rw [he]
      filter_upwards [hr₀] with q hq
      refine Eq.trans ?_ hq
      apply WithLp.ofLp_injective 2
      funext i
      change metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2 =
        (1 : ℝ) * metricFiberCoefficient ad b q (r₀ q (fun l => metricFrame g q (i.1 l))) i.2
      rw [one_mul]
    have hf : ∀ᵐ q ∂μ, inner ℝ (J q 0) (r₀ q 0) = f z q := by
      filter_upwards [hr] with q hq
      have hp := hread q (J q + r₀ q)
      rw [map_add,ContinuousMultilinearMap.add_apply,norm_add_sq_real,norm_add_sq_real,
        hread q (J q),hread q (r₀ q)] at hp
      have he : inner ℝ (J q 0) (r₀ q 0) = inner ℝ (Read q (J q)) (Read q (r₀ q)) := by
        linarith only [hp]
      rw [he,hq,real_inner_smul_right]
    let H := fun q : P => ‖weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q‖
    have hH2 : Integrable (fun q => H q ^ 2) μ :=
      (v.val.property.2 (0 : Fin (m+1))).norm.integrable_sq
    let y := fun q i => inner ℝ (T q ![metricFrame g q i]) (J q 0)
    have hbound (q : P) (i : Fin 4) : |y q i| ≤ φ q * H q := by
      let read₁ := CFCMetricReadout.originalTensorReadout (p := 1) (V := Adj) ad g q b
      have he : weightedJet ad g Dref.val b (fun _ => 1) v.val.val 0 q = read₁ (v.val.val q) := by
        apply WithLp.ofLp_injective 2
        funext t
        change (1 : ℝ) * metricFiberCoefficient ad b q (jetAt ad g Dref.val v.val.val 0 q
          (fun l => metricFrame g q (t.1 l))) t.2 = metricFiberCoefficient ad b q
          (v.val.val q (fun l => metricFrame g q (t.1 l))) t.2
        simp only [one_mul,jetAt,iteratedCovariantJet,FiberBundle.extend_apply_self] <;> rfl
      have hsq : ‖v.val.val q ![metricFrame g q i]‖ ^ 2 ≤ H q ^ 2 := by
        dsimp only [H]
        rw [he]
        have hs := CFCMetricReadout.originalTensorReadout_norm_sq
          (V := Adj) ad g q b (CFCMetricReadout.originalMetricONB g q) (v.val.val q)
        simp only [CFCMetricReadout.originalMetricONB_full_value,physicalTensor_apply] at hs
        refine le_trans ?_ hs.ge
        let t : Fin 1 → Fin 4 := fun _ => i
        have hv : ![metricFrame g q i] = (fun l : Fin 1 => metricFrame g q (t l)) := by
          funext l; fin_cases l; rfl
        rw [hv]
        exact Finset.single_le_sum (f := fun e : Fin 1 → Fin 4 =>
          ‖v.val.val q (fun l => metricFrame g q (e l))‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
      have hi : ‖v.val.val q ![metricFrame g q i]‖ ≤ H q := by
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      refine (abs_real_inner_le_norm _ _).trans ?_
      change ‖φ q • v.val.val q ![metricFrame g q i]‖ * ‖J q 0‖ ≤ _
      rw [hJ,mul_one,norm_smul,Real.norm_eq_abs,abs_of_pos (hφ q)]
      exact mul_le_mul_of_nonneg_left hi (hφ q).le
    exact physicalCutoff S hGeom hTan hφsm (f z) H (hphys z).1 hH2 hφ2 (fun _ => norm_nonneg _)
      hφ hloc y hbound (testedCore S hGeom hTan hφsm A a hback J c₀ hJ hφ hJc hpar T r₀
        hT hJsm hcod (f z) hf)
  have hclosed : IsClosed {w : X × Y | Λ w.2 = 0} :=
    isClosed_eq (Λ.continuous.comp continuous_snd) continuous_const
  intro w hw
  have hw' : Λ w.2 = 0 := closure_minimal hcore hclosed hw
  exact ⟨(hphys w.2).1, (hphys w.2).2.symm.trans hw'⟩

end KnotHolonomy.ProofExecution20261113.OriginalCoulombScalarRowAnnihilatesItsSameParallelAxis
