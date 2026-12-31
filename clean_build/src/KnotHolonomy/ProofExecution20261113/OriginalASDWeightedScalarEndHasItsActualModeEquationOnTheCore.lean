import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarSquareHasItsActualComplexModeValues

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

open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarEndHasItsActualModeEquationOnTheCore

universe u v

private def recordBoundary (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("B1078_BOUNDARY " ++ name)
  out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem transport_laplacian_toLp
    {α C : Type*} [MeasurableSpace α] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure α} (c : ℝ) (f0 f1 f2 spatial plain weighted : α → C)
    (h0 : MemLp f0 2 μ) (h1 : MemLp f1 2 μ)
    (h2 : MemLp f2 2 μ) (hs : MemLp spatial 2 μ)
    (hPlain : ∀ p, plain p = spatial p - f2 p)
    (hWeighted : ∀ p, weighted p =
      spatial p - f2 p - (2 * c) • f1 p - c^2 • f0 p) :
    ∃ (hu : MemLp plain 2 μ) (hw : MemLp weighted 2 μ),
      hu.toLp plain = hs.toLp spatial - h2.toLp f2 ∧
      hw.toLp weighted = hs.toLp spatial - h2.toLp f2 -
        (2 * c) • h1.toLp f1 - c^2 • h0.toLp f0 := by
  have hU : plain =ᵐ[μ] spatial - f2 := Filter.Eventually.of_forall hPlain
  have hW : weighted =ᵐ[μ] spatial - f2 - (2 * c) • f1 - c^2 • f0 :=
    Filter.Eventually.of_forall hWeighted
  have hs2 : MemLp (spatial - f2) 2 μ := hs.sub h2
  have h1s : MemLp ((2 * c) • f1) 2 μ := h1.const_smul (2 * c)
  have h0s : MemLp (c^2 • f0) 2 μ := h0.const_smul (c^2)
  have hs210 : MemLp (spatial - f2 - (2 * c) • f1 - c^2 • f0) 2 μ :=
    MemLp.sub (MemLp.sub hs2 h1s) h0s
  have hu : MemLp plain 2 μ := (memLp_congr_ae hU).mpr hs2
  have hw : MemLp weighted 2 μ := (memLp_congr_ae hW).mpr hs210
  refine ⟨hu, hw, ?_, ?_⟩
  · calc
      hu.toLp plain = hs2.toLp (spatial - f2) := MemLp.toLp_congr hu hs2 hU
      _ = _ := MemLp.toLp_sub hs h2
  · calc
      hw.toLp weighted = hs210.toLp (spatial - f2 - (2 * c) • f1 - c^2 • f0) :=
        MemLp.toLp_congr hw hs210 hW
      _ = _ := rfl

private theorem encode_laplacian_pair
    {R V : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (R × R)) (c : ℝ)
    (a0 b0 a1 b1 a2 b2 as bs au bu aw bw : R)
    (ha : au = as - a2 ∧ aw = as - a2 - (2 * c) • a1 - c^2 • a0)
    (hb : bu = bs - b2 ∧ bw = bs - b2 - (2 * c) • b1 - c^2 • b0) :
    let encode := fun (a b : R) => readScalar.symm (WithLp.toLp 2 (a, b))
    encode au bu = encode as bs - encode a2 b2 ∧
    encode aw bw = encode as bs - encode a2 b2 -
      (2 * c) • encode a1 b1 - c^2 • encode a0 b0 := by
  let L : R × R →ₗ[ℝ] V :=
    readScalar.symm.toLinearIsometry.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (R × R)).symm.toLinearMap
  change L (au, bu) = L (as, bs) - L (a2, b2) ∧
    L (aw, bw) = L (as, bs) - L (a2, b2) -
      (2 * c) • L (a1, b1) - c^2 • L (a0, b0)
  have hu : (au, bu) = (as, bs) - (a2, b2) := Prod.ext ha.1 hb.1
  have hw : (aw, bw) = (as, bs) - (a2, b2) -
      (2 * c) • (a1, b1) - c^2 • (a0, b0) := Prod.ext ha.2 hb.2
  exact ⟨by rw [hu, map_sub], by simp only [hw, map_sub, map_smul]⟩

private theorem read_laplacian_modes
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (eb : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ) (c : ℝ) :
    letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
    ∀ (x x1 x2 yS yU yW : V), yU = yS - x2 →
      yW = yS - x2 - (2 * c) • x1 - c^2 • x →
      (∀ j, (eb.repr yS) j = (freq j : ℂ)^2 * (eb.repr x) j) →
      ∀ j, (eb.repr yU) j = (freq j : ℂ)^2 * (eb.repr x) j - (eb.repr x2) j ∧
        (eb.repr yW) j = ((freq j : ℂ)^2 - (c : ℂ)^2) * (eb.repr x) j -
          (eb.repr x2) j - (2 * (c : ℂ)) * (eb.repr x1) j := by
  intro x x1 x2 yS yU yW hu hw hs j
  have read_sub (a b : V) : (eb.repr (a - b)) j = (eb.repr a) j - (eb.repr b) j := by
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
  have read_smul (r : ℝ) (a : V) :
      (eb.repr (r • a)) j = (r : ℂ) * (eb.repr a) j := by
    change (eb.repr ((r : ℂ) • a)) j = _
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  refine ⟨by rw [hu, read_sub, hs j], ?_⟩
  simp only [hw, read_sub, read_smul, hs j, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  ring

run_cmd recordBoundary "LP_AND_MODE_HELPERS"

set_option linter.style.haveILetI false in
theorem same_original_end_laplacian_has_weighted_and_unweighted_actual_mode_equations :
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
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  S.GeometryConditions → S.BoundaryIsFlat → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let μ := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μ;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ (f : EndR), (fun p => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) →
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
      ∀ (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR))
        (TB : V →ₗ.[ℂ] V) (eb : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ),
        (∀ x : V, (let c := WithLp.ofLp (readScalar x);
          readScalar ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-c.2,c.1))) →
        let squared := fun (x y : EndR) =>
          ∃ h : EndH, (ι x,h) ∈ H.graph ∧ (h,ι y) ∈ H.graph;
        (∀ x y : V, (x,y) ∈ TB.graph ↔
          squared (WithLp.ofLp (readScalar x)).1 (WithLp.ofLp (readScalar y)).1 ∧
          squared (WithLp.ofLp (readScalar x)).2 (WithLp.ofLp (readScalar y)).2) →
        (∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph) →
        let Tensor := ASDAdjoint.CovariantTensor E 0;
        let timeCurve := fun (y : B) (s : ℝ) =>
          (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
        let coeff := fun (T : Tensor) (y : B) (s : ℝ) => (idColor
          (originalModelAdjointCoefficientRetraction
            ((originalActualAdjointEndSection E e (fun p => T p 0) (timeCurve y s)).restrictScalars ℝ)) : C);
        let value := fun (T : Tensor) (y : B) => coeff T y tm.val;
        let time1 := fun (T : Tensor) (y : B) => deriv (coeff T y) tm.val;
        let time2 := fun (T : Tensor) (y : B) => deriv (deriv (coeff T y)) tm.val;
        ∀ (F G₀ : Tensor),
          CovariantSobolev.SmoothTensor ad F → CovariantSobolev.SmoothTensor ad G₀ →
          HasCompactSupport (value F) → HasCompactSupport (value G₀) →
          ∀ (h1F : MemLp (time1 F) 2 μ) (h1G : MemLp (time1 G₀) 2 μ)
            (h2F : MemLp (time2 F) 2 μ) (h2G : MemLp (time2 G₀) 2 μ),
          ∃ (hp : ∀ y : B, off e (y.val,tm)) (f g₀ : ConeSmoothSection Kb C),
            let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
            let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
              (idColor (originalActualAdjointEndCoefficient E e p x) : C);
            let plain := fun (T : Tensor) (y : B) => read (q y) (Δ T (q y) 0);
            let weighted := fun (T : Tensor) (y : B) =>
              read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0);
            (∀ y : B, f y = value F y ∧ g₀ y = value G₀ y) ∧
            ∀ (h0F : MemLp (value F) 2 μ) (h0G : MemLp (value G₀) 2 μ),
              ∃ (hsF : MemLp (fun y : B => -(div (d f) y)) 2 μ)
                (hsG : MemLp (fun y : B => -(div (d g₀) y)) 2 μ)
                (huF : MemLp (plain F) 2 μ) (huG : MemLp (plain G₀) 2 μ)
                (hwF : MemLp (weighted F) 2 μ) (hwG : MemLp (weighted G₀) 2 μ),
              let encode := fun (a b : EndR) => readScalar.symm (WithLp.toLp 2 (a,b));
              let x := encode (h0F.toLp (value F)) (h0G.toLp (value G₀));
              let x₁ := encode (h1F.toLp (time1 F)) (h1G.toLp (time1 G₀));
              let x₂ := encode (h2F.toLp (time2 F)) (h2G.toLp (time2 G₀));
              let yS := encode (hsF.toLp _) (hsG.toLp _);
              let yU := encode (huF.toLp (plain F)) (huG.toLp (plain G₀));
              let yW := encode (hwF.toLp (weighted F)) (hwG.toLp (weighted G₀));
              (x,yS) ∈ TB.graph ∧
              yU = yS - x₂ ∧
              yW = yS - x₂ - (2 * κ e) • x₁ - (κ e)^2 • x ∧
              ∀ j : ℕ,
                (eb.repr yU) j = (freq j : ℂ)^2 * (eb.repr x) j - (eb.repr x₂) j ∧
                (eb.repr yW) j = ((freq j : ℂ)^2 - (κ e : ℂ)^2) * (eb.repr x) j
                  - (eb.repr x₂) j - (2 * (κ e : ℂ)) * (eb.repr x₁) j
:= by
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
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hFlat hWeight
    e U hU hRegion hν z₀ tm ht Kb B A hA hreg cov hcov d div μ EndR EndH H ι hι
    V vNorm vInner vComplete readScalar TB eb freq hI squared hGraph hBasis
    Tensor timeCurve coeff value time1 time2 F G₀ hF hG hCF hCG h1F h1G h2F h2G
  obtain ⟨hp, f, _, hSplitF⟩ :=
    OriginalASDEndScalarLaplacianHasItsActualProductSplit.same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors
      S hGeom hWeight e U hU hRegion hν z₀ tm ht F hF
  obtain ⟨_, g₀, _, hSplitG⟩ :=
    OriginalASDEndScalarLaplacianHasItsActualProductSplit.same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors
      S hGeom hWeight e U hU hRegion hν z₀ tm ht G₀ hG
  refine ⟨hp, f, g₀, ?_⟩
  intro q read plain weighted
  have hValueF (y : B) : f y = value F y := (hSplitF y).2.1.symm
  have hValueG (y : B) : g₀ y = value G₀ y := (hSplitG y).2.1.symm
  have hPlainF (y : B) : plain F y = -(div (d f) y) - time2 F y :=
    (hSplitF y).2.2.1
  have hPlainG (y : B) : plain G₀ y = -(div (d g₀) y) - time2 G₀ y :=
    (hSplitG y).2.2.1
  have hWeightedF (y : B) : weighted F y = -(div (d f) y) - time2 F y -
      (2 * κ e) • time1 F y - (κ e)^2 • value F y := by
    calc
      weighted F y = -(div (d f) y) - time2 F y -
          (2 * κ e) • time1 F y - (κ e)^2 • f y := (hSplitF y).2.2.2
      _ = _ := by rw [hValueF y]
  have hWeightedG (y : B) : weighted G₀ y = -(div (d g₀) y) - time2 G₀ y -
      (2 * κ e) • time1 G₀ y - (κ e)^2 • value G₀ y := by
    calc
      weighted G₀ y = -(div (d g₀) y) - time2 G₀ y -
          (2 * κ e) • time1 G₀ y - (κ e)^2 • g₀ y := (hSplitG y).2.2.2
      _ = _ := by rw [hValueG y]
  refine ⟨fun y => ⟨hValueF y, hValueG y⟩, ?_⟩
  intro h0F h0G
  have hCompactF : HasCompactSupport (fun y : B => f y) := (funext hValueF) ▸ hCF
  have hCompactG : HasCompactSupport (fun y : B => g₀ y) := (funext hValueG) ▸ hCG
  obtain ⟨_, _, hCore⟩ :=
    OriginalASDBoundaryScalarSquareHasItsActualComplexModeValues.same_original_minimal_hessian_square_has_exact_complex_eigenmode_readout
      S hFlat e hν z₀ ι hι V readScalar TB eb freq hI hGraph hBasis
  obtain ⟨hf, hg, hsF, hsG, hSliceGraph, hSliceModes⟩ := hCore f g₀ hCompactF hCompactG
  obtain ⟨huF, hwF, hLpF⟩ := transport_laplacian_toLp (κ e) _ _ _ _ _ _
    h0F h1F h2F hsF hPlainF hWeightedF
  obtain ⟨huG, hwG, hLpG⟩ := transport_laplacian_toLp (κ e) _ _ _ _ _ _
    h0G h1G h2G hsG hPlainG hWeightedG
  refine ⟨hsF, hsG, huF, huG, hwF, hwG, ?_⟩
  intro encode x x₁ x₂ yS yU yW
  have hLf : hf.toLp (fun y : B => f y) = h0F.toLp (value F) :=
    hf.toLp_congr h0F (Eventually.of_forall hValueF)
  have hLg : hg.toLp (fun y : B => g₀ y) = h0G.toLp (value G₀) :=
    hg.toLp_congr h0G (Eventually.of_forall hValueG)
  let xSlice := encode (hf.toLp (fun y : B => f y)) (hg.toLp (fun y : B => g₀ y))
  have hXS : xSlice = x := congrArg₂ encode hLf hLg
  change (xSlice, yS) ∈ TB.graph at hSliceGraph
  change ∀ j, (eb.repr yS) j = (freq j : ℂ)^2 * (eb.repr xSlice) j at hSliceModes
  rw [hXS] at hSliceGraph hSliceModes
  have hOutputs : yU = yS - x₂ ∧
      yW = yS - x₂ - (2 * κ e) • x₁ - (κ e)^2 • x :=
    encode_laplacian_pair readScalar (κ e) _ _ _ _ _ _ _ _ _ _ _ _ hLpF hLpG
  exact ⟨hSliceGraph, hOutputs.1, hOutputs.2,
    read_laplacian_modes eb freq (κ e) x x₁ x₂ yS yU yW hOutputs.1 hOutputs.2 hSliceModes⟩

run_cmd recordBoundary "ACTUAL_PHYSICAL_MODE_EQUATIONS_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarEndHasItsActualModeEquationOnTheCore
