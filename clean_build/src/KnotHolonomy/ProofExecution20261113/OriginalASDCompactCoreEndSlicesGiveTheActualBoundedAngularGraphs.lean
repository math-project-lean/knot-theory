import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreEndSlicesGiveTheActualBoundedAngularGraphs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1246:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent

private abbrev Boundary (K : Representative) (e : Bool) :=
  KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e)

open Lean in
local macro "spatial_vector_read" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `spatialLift_spatial_read))

open Lean in
local macro "metric_pair_with_time" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `end_vector_pair_with_time))

set_option linter.style.haveILetI false in
private theorem compact_ambient_slab {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (a b : ℝ) (ha : 0 < a) :
    ∃ Q : Set (Completion.Ambient disk), IsCompact Q ∧
      ∀ z : UnitS3 × Completion.PositiveTime, z.2.val ∈ Icc a b →
        ASDGeometry.openEndMap (d := disk) e z ∈ Q := by
  let toTime : Icc a b → Completion.PositiveTime :=
    fun t => ⟨t.val,ha.trans_le t.property.1⟩
  let read (z : UnitS3 × Icc a b) : Completion.Ambient disk :=
    ASDGeometry.openEndMap (d := disk) e (z.1,toTime z.2)
  letI : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hTime : Continuous toTime := continuous_subtype_val.subtype_mk _
  have hEnd : Continuous (ASDGeometry.openEndMap (d := disk) e) := by
    cases e
    · exact G.innerOpenEnd_openEmbedding.continuous
    · exact G.outerOpenEnd_openEmbedding.continuous
  have hRead : Continuous read := hEnd.comp (continuous_fst.prodMk (hTime.comp continuous_snd))
  refine ⟨range read,isCompact_range hRead,?_⟩
  intro z hz
  exact ⟨(z.1,⟨z.2.val,hz⟩),rfl⟩

private def spatialVelocity {K : Representative} (e : Bool)
    (tm : Completion.PositiveTime) (y : Boundary K e) (u : TangentSpace (𝓡 3) y) :
    TangentSpace Completion.ambientEndModel (y.val,tm) :=
  (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Boundary K e → UnitS3) y u,0)

private def actualEndFrame {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool) (tm : Completion.PositiveTime)
    (y : Boundary K e) (hp : ASDGeometry.openEndMap (d := disk) e (y.val,tm) ∉ range (Completion.surfaceMap disk))
    (ν : ℝ) (z₀ : Circle) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    Fin 4 → TangentSpace (𝓡 4) (ASDGeometry.endPoint G e (y.val,tm) hp) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact Fin.cons (ASDGeometry.endVector G e (y.val,tm) hp (0,1))
    (fun i => ASDGeometry.endVector G e (y.val,tm) hp
      (spatialVelocity e tm y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) ν z₀ y i)))

set_option linter.style.haveILetI false in
private theorem actualEndFrame_metric {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (D : ASDGeometry.MetricData G) (ν : ℕ)
    (hν : (ν : ℝ) ≠ 0) (hD : ASDGeometry.MetricConditions G ν D)
    (e : Bool) (tm : Completion.PositiveTime) (ht : 1 < tm.val) (y : Boundary K e)
    (hp : ASDGeometry.openEndMap (d := disk) e (y.val,tm) ∉ range (Completion.surfaceMap disk))
    (z₀ : Circle) :
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let q := ASDGeometry.endPoint G e (y.val,tm) hp;
    let W := actualEndFrame G e tm y hp (ν : ℝ) z₀;
    ∀ i j, D.metric.tensor q (W i) (W j) = if i = j then 1 else 0 := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q W i j
  let τ := ASDGeometry.endVector G e (y.val,tm) hp (0,1)
  let lift (v : TangentSpace (𝓡 3) y) :=
    ASDGeometry.endVector G e (y.val,tm) hp (spatialVelocity e tm y v)
  let f := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) z₀ y
  have hTime : D.metric.tensor q τ τ = 1 :=
    metric_pair_with_time G D ν hD e (y.val,tm) ht hp (0,1)
  have hMixed (v : TangentSpace (𝓡 3) y) : D.metric.tensor q (lift v) τ = 0 :=
    metric_pair_with_time G D ν hD e (y.val,tm) ht hp (spatialVelocity e tm y v)
  have hy : ASDGeometry.endBoundaryPoint G e (y.val,tm) hp = y := Subtype.ext rfl
  have hSpace (v w : TangentSpace (𝓡 3) y) : D.metric.tensor q (lift v) (lift w) =
      patchedConeInner (ASDGeometry.endKnot (K := K) e) (ν : ℝ) y v w := by
    have hs := hD.2.2 e (y.val,tm) ht hp (spatialVelocity e tm y v) (spatialVelocity e tm y w)
    change D.metric.tensor q (lift v) (lift w) = 0 * 0 + patchedConeInner
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ) (ASDGeometry.endBoundaryPoint G e (y.val,tm) hp)
      (ASDGeometry.endSpatialVector G e (y.val,tm) hp (spatialVelocity e tm y v))
      (ASDGeometry.endSpatialVector G e (y.val,tm) hp (spatialVelocity e tm y w)) at hs
    have hv : ASDGeometry.endSpatialVector G e (y.val,tm) hp (spatialVelocity e tm y v) = v :=
      spatial_vector_read G e tm y hp v
    have hw : ASDGeometry.endSpatialVector G e (y.val,tm) hp (spatialVelocity e tm y w) = w :=
      spatial_vector_read G e tm y hp w
    rw [hv,hw,hy,zero_mul,zero_add] at hs
    exact hs
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simpa [W,actualEndFrame,τ] using hTime
    · change D.metric.tensor q τ (lift (f j')) = _
      rw [D.metric.symmetric,hMixed,ite_eq_right (Ne.symm (Fin.succ_ne_zero j'))]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · change D.metric.tensor q (lift (f i')) τ = _
      rw [hMixed,ite_eq_right (Fin.succ_ne_zero i')]
    · change D.metric.tensor q (lift (f i')) (lift (f j')) = _
      rw [hSpace,patchedConeFrame_inner _ hν]
      simp only [Fin.succ_inj]

private theorem onb_of_native_frame
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (g : SmoothMetric (n := 4) M) (q : M)
    (W : Fin 4 → TangentSpace (𝓡 4) q)
    (hW : ∀ i j, g.tensor q (W i) (W j) = if i = j then 1 else 0) :
    ∃ bE : OrthonormalBasis (Fin 4) ℝ (PhysicalTangent g q), ∀ i, toNative g q (bE i) = W i := by
  let b : Fin 4 → PhysicalTangent g q := fun i => (toNative g q).symm (W i)
  have ho : Orthonormal ℝ b := orthonormal_iff_ite.mpr hW
  have hc : Fintype.card (Fin 4) = Module.finrank ℝ (PhysicalTangent g q) :=
    (Module.finrank_eq_card_basis (CFCMetricReadout.originalMetricONB g q).toBasis).symm
  let B := basisOfOrthonormalOfCardEqFinrank ho hc
  have hB : (B : Fin 4 → PhysicalTangent g q) = b := coe_basisOfOrthonormalOfCardEqFinrank ho hc
  have ho' : Orthonormal ℝ B := hB.symm ▸ ho
  let bE := B.toOrthonormalBasis ho'
  refine ⟨bE,?_⟩
  intro i
  have hi : bE i = b i := congrFun ((Module.Basis.coe_toOrthonormalBasis B ho').trans hB) i
  rw [hi,show b i = (toNative g q).symm (W i) from rfl,LinearEquiv.apply_symm_apply]

private theorem four_cells_bound {F : Type*} [SeminormedAddCommGroup F]
    (v : Fin 4 → F) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖WithLp.toLp 2 v‖ ≤ 2 * M := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  calc
    _ = ∑ i : Fin 4, ‖v i‖^2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => F) _
    _ ≤ ∑ _ : Fin 4, M^2 := Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hM).mpr (hv i)
    _ = _ := by simp; ring

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_compact_physical_end_core_has_bounded_angular_hessian_graphs :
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μb := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μb;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μb] fun y => FixedCone.zeroFormInclusion (f y)) →
    S.BoundaryIsFlat →
    ∀ (core : Core) (a b : ℝ), 1 < a → a ≤ b →
      let T := core.val.val;
      ∃ M > (0 : ℝ), ∀ tm : Completion.PositiveTime, tm.val ∈ Set.Icc a b →
        ∃ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
          let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
            (idColor (originalActualAdjointEndCoefficient E e p x) : C);
          let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
          let temporalCoeff := fun (y : B) (s : ℝ) =>
            (idColor (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e (fun p => T p 0)
                (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm)).restrictScalars ℝ)) : C);
          let Δb := -(div (d sl));
          let q0 : FixedCone.SmoothExtended Kb := (sl,0);
          let q1 : FixedCone.SmoothExtended Kb := (0,-d sl);
          let q2 : FixedCone.SmoothExtended Kb := (Δb,0);
          let field := FixedCone.smoothNativeField Kb;
          let coord := FixedCone.fieldCoordinates Kb (ν : ℝ) z₀;
          (∀ y : B, sl y = read (q y) (T (q y) 0) ∧
            ContDiffAt ℝ ∞ (temporalCoeff y) tm.val ∧ temporalCoeff y tm.val = sl y ∧
            read (q y) (Δ T (q y) 0) = Δb y - deriv (deriv (temporalCoeff y)) tm.val ∧
            read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
              Δb y - deriv (deriv (temporalCoeff y)) tm.val -
                (2 * κ e) • deriv (temporalCoeff y) tm.val - (κ e)^2 • sl y) ∧
          (∀ y : B, ‖coord (field q0) y‖ ≤ M ∧ ‖coord (field q1) y‖ ≤ M ∧
            ‖coord (field q2) y‖ ≤ M ∧ ‖deriv (temporalCoeff y) tm.val‖ ≤ M ∧
            ‖deriv (deriv (temporalCoeff y)) tm.val‖ ≤ M) ∧
          ∃ (hf : MemLp (fun y : B => sl y) 2 μb)
            (hΔ : MemLp (fun y : B => Δb y) 2 μb)
            (h1 : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (field q1)),
            let v := FixedCone.toH Kb (ν : ℝ) z₀ (field q1) h1;
            (ι (hf.toLp (fun y : B => sl y)),v) ∈ H.graph ∧
            (v,ι (hΔ.toLp (fun y : B => Δb y))) ∈ H.graph ∧
            inner ℝ (ι (hf.toLp (fun y : B => sl y))) (ι (hΔ.toLp (fun y : B => Δb y))) = ‖v‖^2 := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ Core hGeom hWeight e U hU hRegion hν z₀
    Kb B μb EndR EndH A hA hreg cov hcov d div H ι hι hFlat core a b ha _hab T
  let ad := ASDAdjoint.AdjointModel
  have hT : CovariantSobolev.SmoothTensor ad T := core.val.property.1
  have hνNat : 0 < ν := by exact_mod_cast hν
  obtain ⟨Q,hQ,hQRead⟩ := compact_ambient_slab G e a b (zero_lt_one.trans ha)
  obtain ⟨N,hN,hJets⟩ :=
    OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab.the_same_original_core_jets_are_uniformly_bounded_on_actual_compact_subsets
      S hGeom hνNat Q hQ core
  refine ⟨5*N,by positivity,?_⟩
  run_tac liftM (recordBoundary "SAME_PHYSICAL_SLAB")
  intro tm htm
  have ht : 1 < tm.val := ha.trans_le htm.1
  obtain ⟨hp,sl,hSl,hReadback⟩ :=
    OriginalASDEndScalarLaplacianHasItsActualProductSplit.same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors
      S hGeom hWeight e U hU hRegion hν z₀ tm ht T hT
  obtain ⟨hp',sl',hSl',hSpatial⟩ :=
    OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
      S hGeom e tm ht T hT
  have hSame : sl' = sl := by
    apply ContMDiffSection.ext
    intro y
    exact (hSl' y).trans (hSl y).symm
  refine ⟨hp,sl,?_⟩
  intro read q temporalCoeff Δb q0 q1 q2 field coord
  refine ⟨fun y => ⟨hSl y,hReadback y⟩,?_⟩
  run_tac liftM (recordBoundary "SAME_ACTUAL_SCALAR_SPLITS")
  have hBounds (y : B) :
      ‖coord (field q0) y‖ ≤ 5*N ∧ ‖coord (field q1) y‖ ≤ 5*N ∧
      ‖coord (field q2) y‖ ≤ 5*N ∧ ‖deriv (temporalCoeff y) tm.val‖ ≤ 5*N ∧
      ‖deriv (deriv (temporalCoeff y)) tm.val‖ ≤ 5*N := by
    let p := q y
    have hpQ : p.val ∈ Q := hQRead (y.val,tm) htm
    let W := actualEndFrame G e tm y (hp y) (ν : ℝ) z₀
    have hW : ∀ i j, g.tensor p (W i) (W j) = if i = j then 1 else 0 :=
      actualEndFrame_metric G S.metricData ν hν.ne' hGeom.metric e tm ht y (hp y) z₀
    obtain ⟨bE,hBasis⟩ := onb_of_native_frame g p W hW
    let jet (k : ℕ) := CovariantSobolev.jetAt ad g Dref.val T k p
    have hCell (j : Fin 3) (a : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) :
        ‖jet j.val (fun i => W (a i))‖ ≤ N := by
      let Jm := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT j.val p
      have hVal : ⇑Jm = fun v => jet j.val v :=
        AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT j.val p
      have hSq := LiteralJetReadout.weightedJet_norm_sq_of_jetAt ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) T j.val p Jm hVal.symm bE
      have hTerms (k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) :
          physicalTensor g p Jm (fun i => bE (k i)) =
            jet j.val (fun i => W (k i)) := by
        change Jm (fun i => toNative g p (bE (k i))) = _
        rw [hVal]
        simp only [hBasis]
      simp only [one_pow,one_mul] at hSq
      have hSums :
          (∑ k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4,
            ‖physicalTensor g p Jm (fun i => bE (k i))‖^2) =
          ∑ k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4, ‖jet j.val (fun i => W (k i))‖^2 :=
        Finset.sum_congr rfl fun k _ =>
          congrArg (fun x : ASDAdjoint.Fiber E p => ‖x‖^2) (hTerms k)
      apply (sq_le_sq₀ (norm_nonneg _) hN.le).mp
      have hOne : ‖jet j.val (fun i => W (a i))‖^2 ≤
          ∑ k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4, ‖jet j.val (fun i => W (k i))‖^2 :=
        Finset.single_le_sum (f := fun k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4 =>
          ‖jet j.val (fun i => W (k i))‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      rw [← hSums, ← hSq] at hOne
      exact hOne.trans ((sq_le_sq₀ (norm_nonneg _) hN.le).mpr (hJets p hpQ j))
    have hFirst (i : Fin 4) : ‖jet 1 ![W i]‖ ≤ N := by
      have hFn : (fun _ : Fin 1 => W i) = ![W i] := by
        funext k
        fin_cases k
        rfl
      calc
        ‖jet 1 ![W i]‖ = ‖jet 1 (fun _ : Fin 1 => W i)‖ :=
          congrArg (fun w : Fin 1 → TangentSpace (𝓡 4) p => ‖jet 1 w‖) hFn.symm
        _ ≤ N := hCell 1 (fun _ => i)
    have hSecond (i : Fin 4) : ‖jet 2 ![W i,W i]‖ ≤ N := by
      have hFn : (fun _ : Fin 2 => W i) = ![W i,W i] := by
        funext k
        fin_cases k <;> rfl
      calc
        ‖jet 2 ![W i,W i]‖ = ‖jet 2 (fun _ : Fin 2 => W i)‖ :=
          congrArg (fun w : Fin 2 → TangentSpace (𝓡 4) p => ‖jet 2 w‖) hFn.symm
        _ ≤ N := hCell 2 (fun _ => i)
    have hZero : ‖T p 0‖ ≤ N := by
      have hVal : jet 0 (fun _ : Fin 0 => W 0) = T p 0 := by
        change T p (fun x => FiberBundle.extend (Model 4) (W 0) p) = T p 0
        exact congrArg (T p) (Subsingleton.elim _ _)
      have hb := hCell 0 (fun _ => 0)
      change ‖jet 0 (fun _ : Fin 0 => W 0)‖ ≤ N at hb
      rwa [hVal] at hb
    have hReadNorm (x : ASDAdjoint.Fiber E p) : ‖read p x‖ = ‖x‖ := by
      obtain ⟨F,hF⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e (y.val,tm) (hp y)
      exact (idColor.norm_map _).trans ((congrArg norm (hF x)).trans (F.norm_map _))
    have hSlNorm : ‖sl y‖ ≤ N := by
      rw [hSl y]
      change ‖read p (T p 0)‖ ≤ N
      exact (hReadNorm _).trans_le hZero
    obtain ⟨_,_,hD1,hD2,_⟩ :=
      OriginalASDEndScalarHasItsLiteralTimeDerivatives.same_original_scalar_temporal_jets_are_the_exact_color_derivatives
        S hGeom hWeight e U hU hRegion T hT (y.val,tm) (hp y) ht
    have hT1 : deriv (temporalCoeff y) tm.val = read p (jet 1 ![W 0]) := hD1
    have hT2 : deriv (deriv (temporalCoeff y)) tm.val = read p (jet 2 ![W 0,W 0]) := hD2
    have hTime1 : ‖deriv (temporalCoeff y) tm.val‖ ≤ N := by
      rw [hT1,hReadNorm]
      exact hFirst 0
    have hTime2 : ‖deriv (deriv (temporalCoeff y)) tm.val‖ ≤ N := by
      rw [hT2,hReadNorm]
      exact hSecond 0
    let F := patchedConeFrame Kb (ν : ℝ) z₀ y
    have hSpatialNorm (i : Fin 3) : ‖d sl y (F i)‖ ≤ N := by
      have hs := hSpatial y (spatialVelocity e tm y (F i)) rfl
      have hs' : read p (jet 1 ![W i.succ]) =
          cov (fun y' : B => sl' y') y
            (ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) (spatialVelocity e tm y (F i))) := hs
      have hz : ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) (spatialVelocity e tm y (F i)) =
          F i := spatial_vector_read G e tm y (hp y) (F i)
      rw [hz,hSame] at hs'
      change read p (jet 1 ![W i.succ]) = d sl y (F i) at hs'
      rw [← hs',hReadNorm]
      exact hFirst i.succ
    let H2 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2 p
    have hh : ⇑H2 = fun v => jet 2 v :=
      AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT 2 p
    have hTrace : Δ T p 0 = -(∑ i : Fin 4, jet 2 ![W i,W i]) := by
      have h := original_scalar_second_jet_trace E J g Aref Dref T hT p
      calc
        Δ T p 0 = -(∑ i : Fin 4, jet 2
          ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) :=
          congrArg Neg.neg h.symm
        _ = -(∑ i : Fin 4, H2
          ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) :=
          congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => (congrFun hh _).symm))
        _ = -(∑ i : Fin 4, H2 ![W i,W i]) :=
          congrArg Neg.neg (original_metric_trace_equals_actual_orthonormal_frame g p H2 W hW)
        _ = _ := congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => congrFun hh _))
    have hDelta : ‖read p (Δ T p 0)‖ ≤ 4*N := by
      rw [hReadNorm,hTrace,norm_neg]
      calc
        _ ≤ ∑ i : Fin 4, ‖jet 2 ![W i,W i]‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin 4, N := Finset.sum_le_sum fun i _ => hSecond i
        _ = _ := by simp [nsmul_eq_mul]
    have hSplit : read p (Δ T p 0) = Δb y - deriv (deriv (temporalCoeff y)) tm.val :=
      (hReadback y).2.2.1
    have hDeltaB : ‖Δb y‖ ≤ 5*N := by
      rw [← (eq_sub_iff_add_eq.mp hSplit)]
      exact (norm_add_le _ _).trans (by linarith [hDelta,hTime2])
    have hQ0 : ‖coord (field q0) y‖ ≤ N := by
      change ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.nativeZeroForm Kb fun x => sl x) y‖ ≤ N
      rw [FixedCone.nativeZeroForm_coordinates,FixedCone.zeroFormInclusion_norm]
      exact hSlNorm
    have hQ2 : ‖coord (field q2) y‖ ≤ 5*N := by
      change ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.nativeZeroForm Kb fun x => Δb x) y‖ ≤ 5*N
      rw [FixedCone.nativeZeroForm_coordinates,FixedCone.zeroFormInclusion_norm]
      exact hDeltaB
    have hQ1 : ‖coord (field q1) y‖ ≤ 2*N := by
      change ‖WithLp.toLp 2 ![(0 : C),-d sl y (F 0),-d sl y (F 1),-d sl y (F 2)]‖ ≤ 2*N
      apply four_cells_bound _ N hN.le
      intro j
      fin_cases j
      · change ‖(0 : C)‖ ≤ N
        simpa only [norm_zero] using hN.le
      · exact (norm_neg _).trans_le (hSpatialNorm 0)
      · exact (norm_neg _).trans_le (hSpatialNorm 1)
      · exact (norm_neg _).trans_le (hSpatialNorm 2)
    exact ⟨hQ0.trans (by linarith),hQ1.trans (by linarith),hQ2,
      hTime1.trans (by linarith),hTime2.trans (by linarith)⟩
  refine ⟨hBounds,?_⟩
  run_tac liftM (recordBoundary "SAME_NATIVE_CFC_BOUNDS")
  exact
    OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs.the_same_bounded_end_slices_have_their_actual_two_angular_graphs
      S hFlat e hν z₀ ι hι sl (5*N) (by positivity) (fun p =>
        ⟨(hBounds p).1,(hBounds p).2.1,(hBounds p).2.2.1⟩)

run_cmd recordBoundary "SAME_ACTUAL_BOUNDED_ANGULAR_GRAPHS"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreEndSlicesGiveTheActualBoundedAngularGraphs
