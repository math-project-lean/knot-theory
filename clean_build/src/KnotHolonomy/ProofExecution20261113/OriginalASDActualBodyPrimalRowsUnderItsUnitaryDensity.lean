import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyUnitaryDensity

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyPrimalRowsUnderItsUnitaryDensity

universe u

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private bodyRowsWithLiteralCoefficients from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients
open private weak_scalar_product from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualOrdinaryBodyUnitaryDensity

private abbrev V4 := Model 4
private abbrev axis (j : Fin 4) : V4 := EuclideanSpace.single j 1

/-- Replacing the weight by its quotient with the density factor changes its logarithmic
derivative by the amount supplied by the product rule. -/
private theorem quotient_drift {U : Set V4} (hU : IsOpen U) {φ ψ : V4 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hφ0 : ∀ x ∈ U, 0 < φ x) (hψ0 : ∀ x ∈ U, 0 < ψ x)
    (x : V4) (hx : x ∈ U) (j : Fin 4) :
    let w := fun y => φ y / ψ y
    fderiv ℝ ψ x (axis j) + ψ x * (fderiv ℝ w x (axis j) / w x) =
      ψ x * (fderiv ℝ φ x (axis j) / φ x) := by
  intro w
  have hwa : ContDiffOn ℝ ∞ w U :=
    hφ.div hψ (fun y hy => (hψ0 y hy).ne')
  have hwd := ((hwa x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hψd := ((hψ x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hw0 : w x ≠ 0 := (div_pos (hφ0 x hx) (hψ0 x hx)).ne'
  have hh (y : V4) (hy : y ∈ U) : ψ y * w y = φ y := by
    change ψ y * (φ y / ψ y) = _
    field_simp [(hψ0 y hy).ne']
  have he : (fun y => ψ y * w y) =ᶠ[𝓝 x] φ := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hh y hy
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_mul hψd hwd] at hd
  have hds : ψ x * fderiv ℝ w x (axis j) + w x * fderiv ℝ ψ x (axis j) =
      fderiv ℝ φ x (axis j) := by
    simpa only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      using congrArg (fun T : V4 →L[ℝ] ℝ => T (axis j)) hd
  calc
    _ = (ψ x * fderiv ℝ w x (axis j) + w x * fderiv ℝ ψ x (axis j)) / w x := by
      field_simp [hw0]
      ring
    _ = fderiv ℝ φ x (axis j) / w x := by rw [hds]
    _ = _ := by
      rw [← hh x hx]
      field_simp [hw0, (hψ0 x hx).ne']

/-- The derivative and order-zero changes cancel for any value and any jet. -/
private theorem conjugate_rows {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A D : Fin 4 → F →L[ℝ] F) (s : ℝ) (ds lw lφ : Fin 4 → ℝ)
    (hlog : ∀ j, ds j + s * lw j = s * lφ j) (v : F) (dv : Fin 4 → F) :
    (∑ j, A j (s • dv j + ds j • v)) +
      (∑ j, (A j).comp (D j + lw j • ContinuousLinearMap.id ℝ F)) (s • v) =
    s • ((∑ j, A j (dv j)) +
      (∑ j, (A j).comp (D j + lφ j • ContinuousLinearMap.id ℝ F)) v) := by
  simp only [_root_.sum_apply, smul_add, Finset.smul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply]
  have hInside :
      (s • dv j + ds j • v) + (D j (s • v) + lw j • (s • v)) =
        s • dv j + s • (D j v + lφ j • v) := by
    rw [(D j).map_smul, smul_smul, smul_add, smul_smul, mul_comm (lw j) s, ← hlog j, add_smul]
    abel
  simpa only [map_add, map_smul] using congrArg (A j) hInside

/-- A continuous field on the compact window defines a bounded pointwise operator on flat L². -/
private theorem window_multiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set V4} (hO : IsOpen O) (hC : IsCompact (closure O))
    (T : V4 → F →L[ℝ] F) (hT : ContinuousOn T (closure O)) :
    let m := (volume : Measure V4).restrict O
    ∃ L : Lp F 2 m →L[ℝ] Lp F 2 m,
      ∀ v : Lp F 2 m, (fun x => L v x) =ᵐ[m] fun x => T x (v x) := by
  intro m
  obtain ⟨K, hK⟩ := hC.exists_bound_of_continuousOn hT
  have hOn : ∀ᵐ x ∂m, x ∈ O := ae_restrict_mem hO.measurableSet
  have hMeas : AEStronglyMeasurable T m :=
    hT.aestronglyMeasurable_of_subset_isCompact hC hO.measurableSet subset_closure
  have hBound (v : Lp F 2 m) : ∀ᵐ x ∂m, ‖T x (v x)‖ ≤ K * ‖v x‖ :=
    hOn.mono fun x hx => (T x).le_opNorm (v x) |>.trans
      (mul_le_mul_of_nonneg_right (hK x (subset_closure hx)) (norm_nonneg _))
  have hMem (v : Lp F 2 m) : MemLp (fun x => T x (v x)) 2 m := by
    have hApp : Continuous (fun p : (F →L[ℝ] F) × F => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (Lp.memLp v).of_le_mul
      (hApp.comp_aestronglyMeasurable₂ (g := fun (A : F →L[ℝ] F) (z : F) => A z)
        hMeas (Lp.aestronglyMeasurable v)) (hBound v)
  let f (v : Lp F 2 m) : Lp F 2 m := (hMem v).toLp _
  have hf (v : Lp F 2 m) : (fun x => f v x) =ᵐ[m] fun x => T x (v x) :=
    (hMem v).coeFn_toLp
  let L : Lp F 2 m →ₗ[ℝ] Lp F 2 m :=
    { toFun := f
      map_add' := fun v z => by
        apply Lp.ext
        filter_upwards [hf (v + z), hf v, hf z, Lp.coeFn_add v z,
          Lp.coeFn_add (f v) (f z)] with x hx hv hz hvz hh
        change f (v + z) x = (f v + f z) x
        rw [hx, hh]
        change T x ((v + z) x) = f v x + f z x
        have hvz' : (v + z) x = v x + z x := hvz
        rw [hvz', hv, hz, map_add]
      map_smul' := fun r v => by
        apply Lp.ext
        filter_upwards [hf (r • v), hf v, Lp.coeFn_smul r v,
          Lp.coeFn_smul r (f v)] with x hx hv hrv hh
        change f (r • v) x = (r • f v) x
        rw [hx, hh]
        change T x ((r • v) x) = r • f v x
        have hrv' : (r • v) x = r • v x := hrv
        rw [hrv', hv, map_smul] }
  have hL (v : Lp F 2 m) : ‖L v‖ ≤ K * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf v, hBound v] with x h1 h2
    change ‖f v x‖ ≤ K * ‖v x‖
    rwa [h1]
  exact ⟨L.mkContinuous K hL, hf⟩

private theorem lp_sum_ae {F : Type*} [NormedAddCommGroup F] {m : Measure V4}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Lp F 2 m) :
    (fun x => (∑ i ∈ s, f i : Lp F 2 m) x) =ᵐ[m]
      fun x => ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero F 2 m] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hadd.trans (congrArg ((f a : Lp F 2 m) x + ·) hsum)

private def expectedType : Prop :=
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let _μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ q : P, 0 < S.weight q) →
  let V := Model 4;
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
  let b := stdOrthonormalBasis ℝ ad;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let T0 := ASDAdjoint.CovariantTensor E 0;
  ∀ (hcolor : Module.finrank ℝ ad = 3),
  let colorIdx := fun i : Fin 3 => Fin.cast hcolor.symm i;
  let κ := fun (i j l : Fin 3) =>
    b.repr (originalModelCommutatorBilinear (b (colorIdx j)) (b (colorIdx l))) (colorIdx i);
  ∀ (a₀ : P) (L : V ≃L[ℝ] V) (Uhat O : Set V),
    let c := extChartAt (𝓡 4) a₀;
    let coord := fun x : V => c a₀ + L x;
    let qMap := fun x : V => c.symm (coord x);
    let U := coord ⁻¹' (AdjointTensorChartReadout.chartDomain E J a₀);
    let fiber := fun x : V =>
      (trivializationAt ad (ASDAdjoint.Fiber E) a₀).continuousLinearMapAt ℝ (qMap x);
    let read0 := fun (T : T0) (x : V) => b.repr (fiber x (T (qMap x) 0));
    let dir := fun (x : V) (i : Fin 4) =>
      mfderiv (𝓘(ℝ, V)) (𝓡 4) qMap x (d i);
    let gram : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V =>
      (fun i j : Fin 4 => g.tensor (qMap x) (dir x i) (dir x j) : Matrix (Fin 4) (Fin 4) ℝ);
    IsOpen Uhat → IsCompact (closure Uhat) → closure Uhat ⊆ U →
    IsOpen O → IsCompact (closure O) → closure O ⊆ Uhat →
    let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
    let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a₀ (coord x);
    let ψ := fun x : V => Real.sqrt (ρ x);
    ContDiffOn ℝ ∞ ρ Uhat → (∀ x ∈ Uhat, 0 < ρ x) →

    let T1 := ASDAdjoint.CovariantTensor E 1;
    let read1 := fun (T : T1) (i : Fin 4) (x : V) =>
      b.repr (fiber x (T (qMap x) ![dir x i]));
    let frameMat : V → Matrix (Fin 4) (Fin 4) ℝ := fun x : V => (fun i j : Fin 4 =>
      ((ASDGeometry.tangentCoordinates G (qMap x)) (dir x j)).ofLp i : Matrix (Fin 4) (Fin 4) ℝ);
    (∀ x ∈ Uhat, ASDGeometry.volumeCoefficient G g (qMap x) * Matrix.det (frameMat x) =
      Real.sqrt (Matrix.det (gram x))) →
    let I := Fin 3 × Fin 4;
    let C := EuclideanSpace ℝ I;
    let G4 := Matrix (Fin 4) (Fin 4) ℝ;
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let loPair := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = loPair q then 1 else 0) + Hodge g (loPair q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let Aphys := fun (j : Fin 4) (x : V) => a (gram x) j;
    let φ := fun x : V => S.weight (qMap x);
    let read := fun (T : T1) (x : V) =>
      (WithLp.toLp 2 (fun r : I => read1 T r.2 x (colorIdx r.1)) : C);
    let target := fun (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E) (x : V) =>
      (WithLp.toLp 2 (fun r : I =>
        Fin.cases (read0 r₀ x (colorIdx r.1))
          (fun j : Fin 3 => 2 * b.repr (fiber x ((ASDClosedGraph.selfDualPart E g r₂)
            (qMap x) ![dir x (ASDGeometry.pairFirst (loPair j)),dir x (ASDGeometry.pairSecond (loPair j))]))
            (colorIdx r.1)) r.2) : C);
    ∃ (gV : SmoothMetric (n := 4) V) (A₀ : V → Fin 3 → Fin 4 → ℝ),
      ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, Matrix.PosDef (gram x)) ∧
      (∀ x ∈ Uhat, ∀ i j : Fin 4,
        gV.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (d j)) = gram x i j) ∧
      ContDiffOn ℝ ∞ φ Uhat ∧ (∀ x ∈ Uhat, 0 < φ x) ∧
      ContDiffOn ℝ ∞ A₀ Uhat ∧
      (∀ x ∈ Uhat, ∀ (j : Fin 4) (i l : Fin 3),
        AdjointConnectionCoordinates.connectionCoefficient E J S.reference.val.val Dref a₀ b
          (colorIdx i) (colorIdx l) (qMap x) (dir x j) =
          ∑ c : Fin 3, κ i c l * A₀ x c j) ∧
      let Γ := fun (x : V) (i j k : Fin 4) =>
        (originalCoverChristoffelLinear gV x (d i) (d j)).ofLp k;
      ContDiffOn ℝ ∞ Γ Uhat ∧
      ∀ (aPhys : T1) (freeze : P → ℝ), CovariantSobolev.SmoothTensor ad aPhys →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ freeze →
        let frozen : T1 := fun q => freeze q • aPhys q;
        let Aref := fun (x : V) (c : Fin 3) (j : Fin 4) =>
          A₀ x c j + freeze (qMap x) * read1 aPhys j x (colorIdx c);
        let cov := fun (j : Fin 4) (x : V) =>
          Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ) (fun (r s : I) =>
            (if r.2 = s.2 then ∑ c : Fin 3, κ r.1 c s.1 * Aref x c j else 0) -
            (if r.1 = s.1 then Γ x j r.2 s.2 else 0));
        let w := fun x => φ x / ψ x;
        let lower := fun x => ∑ j : Fin 4, (Aphys j x).comp
          (cov j x + (fderiv ℝ w x (d j) / w x) • ContinuousLinearMap.id ℝ C);
        let δ := fun (j : Fin 4) (f : V → C) x => fderiv ℝ f x (d j);
        let flat := (volume : Measure V).restrict O;
        let H := Lp C 2 flat;
        let Weak1 := fun (z : H) (dz : Fin 4 → H) =>
          ∀ (j : Fin 4) (test : V → C), ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ O →
            (∫ x : V, inner ℝ (dz j x) (test x) ∂flat) =
              -(∫ x : V, inner ℝ (z x) (δ j test x) ∂flat);
        ContDiffOn ℝ ∞ Aref Uhat ∧
        (∀ j, ContDiffOn ℝ ∞ (Aphys j) Uhat) ∧ ContDiffOn ℝ ∞ lower Uhat ∧
        (∀ (k : ℕ) (T : ASDLinearization.InputCore E J S.atlas g S.measure S.reference Dref k),
          let u := T.val.val;
          let v := ASDLinearization.physicalVariation E J S.atlas g S.measure S.reference Dref k S.weight T;
          ∃ (r₀ : T0) (r₂ : ASDClosedGraph.TwoForm E),
            ASDLinearization.ExteriorDerivativeRepresents E J g S.measure S.reference Dref frozen v r₂ ∧
            (∀ q : P, ∀ t : E.Fiber q,
              ASDAdjoint.AdjointFiber.toEnd _ (r₀ q 0) t =
                ASDLinearization.negativeCodifferentialAction E J g S.reference Dref frozen v q t) ∧
            ∀ x ∈ Uhat,
              ψ x • ((φ x)⁻¹ • target r₀ r₂ x) =
                (∑ j : Fin 4, Aphys j x (δ j (fun y => ψ y • read u y) x)) +
                  lower x (ψ x • read u x)) ∧
        ∃ (M : H →L[ℝ] H) (Mp : Fin 4 → H →L[ℝ] H)
          (A : Fin 4 → H →L[ℝ] H) (B : H →L[ℝ] H),
          (∀ z : H, (fun x : V => M z x) =ᵐ[flat] fun x => ψ x • z x) ∧
          (∀ j (z : H), (fun x : V => Mp j z x) =ᵐ[flat]
            fun x => fderiv ℝ ψ x (d j) • z x) ∧
          (∀ j (z : H), (fun x : V => A j z x) =ᵐ[flat] fun x => Aphys j x (z x)) ∧
          (∀ z : H, (fun x : V => B z x) =ᵐ[flat] fun x => lower x (z x)) ∧
          (∀ (z : H) (dz : Fin 4 → H), Weak1 z dz →
            Weak1 (M z) (fun j => M (dz j) + Mp j z)) ∧
          ∀ (z : H) (dz : Fin 4 → H), Weak1 z dz →
            let y := (∑ j : Fin 4, A j (M (dz j) + Mp j z)) + B (M z);
            (fun x : V => y x) =ᵐ[flat] fun x =>
              ψ x • ((∑ j : Fin 4, Aphys j x (dz j x)) +
                (∑ j : Fin 4, (Aphys j x).comp
                  (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)) (z x))

/-- The physical primal rows on the ordinary body under the same square-root density
as the body unitary, both on the smooth core and on its flat L² weak graph. -/
theorem the_actual_body_primal_graph_has_its_exact_density_conjugated_rows :
    expectedType := by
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
  letI : MeasurableSpace P := borel P
  intro E J g Dref _μ ad hGeo hWeight hWeightPos V F b d T0 hColor colorIdx κ
    a₀ L Uhat O c coord qMap U fiber read0 dir gram hOpen hCompact hClosure hO hCO hCOU
    jac ρ ψ hρ hρPos T1 read1 frameMat hOriented I C G4 Hodge loPair raw a Aphys φ read target

  obtain ⟨gV, A₀, hGram, hPos, hMetric, hφ, hφ0, hA₀, hCoefficient, hΓ, hRemain⟩ :=
    OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients.the_actual_ordinary_body_connection_and_P0_rows_are_the_same_periodic_coefficients
      S hGeo hWeight hWeightPos hColor a₀ L Uhat hOpen hCompact hClosure hOriented
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hReadSmooth, _⟩ :=
    bodyRowsWithLiteralCoefficients S hGeo hWeight hWeightPos a₀ L Uhat
      hOpen hCompact hClosure hOriented
  have hψ : ContDiffOn ℝ ∞ ψ Uhat := hρ.sqrt (fun x hx => (hρPos x hx).ne')
  have hψ0 (x : V) (hx : x ∈ Uhat) : 0 < ψ x := Real.sqrt_pos.2 (hρPos x hx)
  refine ⟨gV, A₀, hGram, hPos, hMetric, hφ, hφ0, hA₀, hCoefficient, ?_⟩
  intro Γ
  refine ⟨hΓ, ?_⟩
  intro aPhys freeze hA hFreeze frozen Aref cov w lower δ flat H Weak1
  obtain ⟨hAref, hPrincipal, _, hRows⟩ := hRemain aPhys freeze hA hFreeze
  have hW : ContDiffOn ℝ ∞ w Uhat := hφ.div hψ (fun x hx => (hψ0 x hx).ne')
  have hDPsi (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ψ x (d j)) Uhat :=
    (hψ.fderiv_of_isOpen (m := ∞) hOpen (by simp)).clm_apply contDiffOn_const
  have hDrift (j : Fin 4) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (d j) / w x) Uhat :=
    ((hW.fderiv_of_isOpen (m := ∞) hOpen (by simp)).clm_apply contDiffOn_const).div hW
      (fun x hx => (div_pos (hφ0 x hx) (hψ0 x hx)).ne')
  let matrixMap : Matrix I I ℝ →L[ℝ] (C →L[ℝ] C) :=
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.toContinuousLinearMap
  have hCov (j : Fin 4) : ContDiffOn ℝ ∞ (cov j) Uhat := by
    apply matrixMap.contDiff.comp_contDiffOn
    apply contDiffOn_pi.2
    intro r
    apply contDiffOn_pi.2
    intro s
    apply ContDiffOn.sub
    · by_cases hrs : r.2 = s.2
      · simp only [hrs, ite_true]
        exact ContDiffOn.sum fun c _ => contDiffOn_const.mul
          (contDiffOn_pi.mp (contDiffOn_pi.mp hAref c) j)
      · simp only [hrs, ite_false]
        exact contDiffOn_const
    · by_cases hrs : r.1 = s.1
      · simp only [hrs, ite_true]
        exact contDiffOn_pi.mp (contDiffOn_pi.mp (contDiffOn_pi.mp hΓ j) r.2) s.2
      · simp only [hrs, ite_false]
        exact contDiffOn_const
  have hLower : ContDiffOn ℝ ∞ lower Uhat :=
    ContDiffOn.sum fun j _ => (hPrincipal j).clm_comp ((hCov j).add
      ((hDrift j).smul contDiffOn_const))

  let oldLower (x : V) := ∑ j : Fin 4, (Aphys j x).comp
    (cov j x + (fderiv ℝ φ x (d j) / φ x) • ContinuousLinearMap.id ℝ C)
  have hConjugate (x : V) (hx : x ∈ Uhat) (v : C) (dv : Fin 4 → C) :
      (∑ j : Fin 4, Aphys j x (ψ x • dv j + fderiv ℝ ψ x (d j) • v)) +
        lower x (ψ x • v) =
      ψ x • ((∑ j : Fin 4, Aphys j x (dv j)) + oldLower x v) :=
    conjugate_rows (fun j => Aphys j x) (fun j => cov j x) (ψ x)
      (fun j => fderiv ℝ ψ x (d j)) (fun j => fderiv ℝ w x (d j) / w x)
      (fun j => fderiv ℝ φ x (d j) / φ x) (quotient_drift hOpen hφ hψ hφ0 hψ0 x hx) v dv

  refine ⟨hAref, hPrincipal, hLower, ?_, ?_⟩
  · intro k T u v
    obtain ⟨r₀, r₂, hr₂, hr₀, hRow⟩ := hRows k T
    refine ⟨r₀, r₂, hr₂, hr₀, ?_⟩
    intro x hx
    have huSmooth : CovariantSobolev.SmoothTensor ad u := T.val.property.1
    have hu : DifferentiableAt ℝ (read u) x := by
      apply (differentiableAt_piLp 2).2
      rintro ⟨i,j⟩
      let Pj : F →L[ℝ] ℝ := PiLp.proj 2 _ (colorIdx i)
      have hs : ContDiffOn ℝ ∞ (fun y => read1 u j y (colorIdx i)) Uhat :=
        Pj.contDiff.comp_contDiffOn (hReadSmooth u huSmooth j)
      exact ((hs x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hψd := ((hψ x hx).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hDeriv (j : Fin 4) :
        δ j (fun y => ψ y • read u y) x =
          ψ x • δ j (read u) x + fderiv ℝ ψ x (d j) • read u x := by
      change fderiv ℝ (fun y => ψ y • read u y) x (d j) = _
      rw [fderiv_fun_smul hψd hu]
      rfl
    rw [hRow x hx]
    simp only [hDeriv]
    exact (hConjugate x hx (read u x) (fun j => δ j (read u) x)).symm

  · have hSub : O ⊆ Uhat := subset_closure.trans hCOU
    have hOn : ∀ᵐ x ∂flat, x ∈ O := ae_restrict_mem hO.measurableSet
    have hS (s : V → ℝ) (hs : ContDiffOn ℝ ∞ s Uhat) :
        ∃ M : H →L[ℝ] H, ∀ z : H, (fun x => M z x) =ᵐ[flat] fun x => s x • z x := by
      have hT : ContDiffOn ℝ ∞ (fun x => s x • ContinuousLinearMap.id ℝ C) Uhat :=
        hs.smul contDiffOn_const
      obtain ⟨M, hM⟩ := window_multiplier hO hCO _ (hT.continuousOn.mono hCOU)
      exact ⟨M, fun z => hM z⟩
    obtain ⟨M, hM⟩ := hS ψ hψ
    choose Mp hMp using (fun j => hS (fun x => fderiv ℝ ψ x (d j)) (hDPsi j))
    have hAField (j : Fin 4) : ∃ A : H →L[ℝ] H,
        ∀ z : H, (fun x => A z x) =ᵐ[flat] fun x => Aphys j x (z x) :=
      window_multiplier hO hCO _ ((hPrincipal j).continuousOn.mono hCOU)
    choose A hAFieldValue using hAField
    obtain ⟨B, hB⟩ := window_multiplier hO hCO _ (hLower.continuousOn.mono hCOU)
    refine ⟨M, Mp, A, B, hM, hMp, hAFieldValue, hB, ?_, ?_⟩
    · intro z dz hz j test ht hct hOt
      have hJet :
          (fun x => (M (dz j) + Mp j z) x) =ᵐ[flat]
            fun x => fderiv ℝ ψ x (d j) • z x + ψ x • dz j x := by
        filter_upwards [Lp.coeFn_add (M (dz j)) (Mp j z), hM (dz j), hMp j z] with x hx h1 h2
        change _ = _
        rw [show (M (dz j) + Mp j z) x = M (dz j) x + Mp j z x from hx, h1, h2, add_comm]
      have hWeak := weak_scalar_product hO j (hψ.mono hSub)
        (Lp.memLp z) (Lp.memLp (dz j)) (hz j) test ht hct hOt
      calc
        _ = ∫ x, inner ℝ (fderiv ℝ ψ x (d j) • z x + ψ x • dz j x) (test x) ∂flat :=
          integral_congr_ae (hJet.mono fun x hx =>
            congrArg (fun y : C => inner ℝ y (test x)) hx)
        _ = -(∫ x, inner ℝ (ψ x • z x) (δ j test x) ∂flat) := hWeak
        _ = _ := congrArg Neg.neg (integral_congr_ae ((hM z).mono fun x hx =>
          congrArg (fun y : C => inner ℝ y (δ j test x)) hx.symm))
    · intro z dz _hz y
      let terms (j : Fin 4) := A j (M (dz j) + Mp j z)
      have hTerms : ∀ᵐ x ∂flat, ∀ j : Fin 4,
          terms j x = Aphys j x (ψ x • dz j x + fderiv ℝ ψ x (d j) • z x) := by
        apply Filter.eventually_all.2
        intro j
        filter_upwards [hAFieldValue j (M (dz j) + Mp j z),
          Lp.coeFn_add (M (dz j)) (Mp j z), hM (dz j), hMp j z] with x h1 h2 h3 h4
        change A j (M (dz j) + Mp j z) x = _
        rw [h1, show (M (dz j) + Mp j z) x = M (dz j) x + Mp j z x from h2, h3, h4]
      filter_upwards [hOn, hTerms, lp_sum_ae Finset.univ terms,
        Lp.coeFn_add (∑ j, terms j) (B (M z)), hB (M z), hM z] with x hx ht hs hadd hbx hmx
      change y x = _
      have hy : y x = (∑ j, terms j) x + B (M z) x := hadd
      have hsum :
          (∑ j, terms j) x =
            ∑ j, Aphys j x (ψ x • dz j x + fderiv ℝ ψ x (d j) • z x) :=
        hs.trans (Finset.sum_congr rfl fun j _ => ht j)
      rw [hy, hsum, hbx, hmx]
      exact hConjugate x (hSub hx) (z x) (fun j => dz j x)


end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyPrimalRowsUnderItsUnitaryDensity
