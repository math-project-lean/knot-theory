import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget
import KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestHasActualDeletedAxisH1Approximants

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

-- Exact checked B1001 full lift for the genuine deleted-axis scalar.
elab "fullAxisLift1001" : term => do
  let root := Lean.Name.num `_private.KnotHolonomy.ProofExecution20261113.OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str "OriginalASDSmoothScalarL2BelongsToItsLiteralOrderZeroTarget"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "smooth_cutoff_tensor_has_full_axis_lift")

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1076:{stage}:NOT_PASS"
  err.flush

run_cmd recordBoundary "ACTUAL_B1001_AND_B1059"

private theorem normed_scalar_multiplier_memLp
    {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure P} (a : P → ℝ) (ha : Measurable a) (haRange : ∀ p, 0 ≤ a p ∧ a p ≤ 1)
    (f : P → F) (hf : MemLp f 2 μ) :
    MemLp (fun p => a p • f p) 2 μ := by
  refine hf.of_le_mul (c := 1) (ha.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun p => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (haRange p).1]
    exact mul_le_mul_of_nonneg_right (haRange p).2 (norm_nonneg _)

private theorem bounded_native_coefficient_product_memLp
    {P : Type*} [MeasurableSpace P] {μ : Measure P} (r : ℕ)
    (d : P → Fin 4 → ℝ) (hd : Measurable d)
    (B : ℝ) (hB : 0 ≤ B) (hdB : ∀ p i, |d p i| ≤ B)
    (f : P → EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r)) (hf : MemLp f 2 μ) :
    MemLp (fun p => (WithLp.toLp 2 (fun idx : (Fin 1 → Fin 4) × Fin r =>
      d p (idx.1 0) * f p (0, idx.2)) : EuclideanSpace ℝ _)) 2 μ := by
  let I := (Fin 1 → Fin 4) × Fin r
  let e : P → EuclideanSpace ℝ I := fun p =>
    WithLp.toLp 2 (fun idx => d p (idx.1 0) * f p (0, idx.2))
  have hCoord (idx : I) : AEMeasurable (fun p => d p (idx.1 0) * f p (0,idx.2)) μ :=
    ((measurable_pi_apply (idx.1 0)).comp hd).aemeasurable.mul
      ((PiLp.continuous_apply (p := 2) (β := fun _ : (Fin 0 → Fin 4) × Fin r => ℝ) (0,idx.2)).measurable.comp_aemeasurable
        hf.aestronglyMeasurable.aemeasurable)
  have hVec : AEMeasurable (fun p => fun idx : I => d p (idx.1 0) * f p (0,idx.2)) μ :=
    AEMeasurable.of_eval hCoord
  have hMem : AEStronglyMeasurable e μ :=
    ((PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.comp_aemeasurable hVec).aestronglyMeasurable
  let C := Real.sqrt (Fintype.card I : ℝ) * B
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hB
  show MemLp e 2 μ
  apply hf.of_le_mul (c := C) hMem
  apply Eventually.of_forall
  intro p
  have hEntry (idx : I) : ‖e p idx‖ ≤ B * ‖f p‖ := by
    change ‖d p (idx.1 0) * f p (0, idx.2)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (d p (idx.1 0))]
    exact mul_le_mul (hdB p (idx.1 0)) (PiLp.norm_apply_le (f p) _)
      (norm_nonneg _) hB
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _idx : I, (B * ‖f p‖)^2 := Finset.sum_le_sum fun idx _ =>
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mpr (hEntry idx)
    _ = (C * ‖f p‖)^2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [C, mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

private theorem memLp_of_fixed_isometry
    {P F H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure P} (L : F ≃ₗᵢ[ℝ] H) (f : P → F) (hf : MemLp f 2 μ) :
    MemLp (fun p => L (f p)) 2 μ :=
  hf.congr_norm (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun p => (L.norm_map (f p)).symm)

private theorem memLp_from_fixed_isometry
    {P F H : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure P} (L : F ≃ₗᵢ[ℝ] H) (f : P → F) (hf : MemLp (fun p => L (f p)) 2 μ) :
    MemLp f 2 μ := by
  have h := memLp_of_fixed_isometry L.symm (fun p => L (f p)) hf
  exact (memLp_congr_ae (Eventually.of_forall fun p => L.symm_apply_apply (f p))).mp h

private theorem same_smooth_scalar_square_differential
    {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P] [IsManifold (𝓡 4) ∞ P]
    (χ : P → ℝ) (hχ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ) (q : P) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun p => (χ p)^2) q v = 2 * χ q * mvfderiv (𝓡 4) χ q v := by
  have hF : (fun p => (χ p)^2) = χ*χ := funext fun p => pow_two (χ p)
  rw [hF,mvfderiv_mul (hχ.mdifferentiableAt (x := q) (by simp)) (hχ.mdifferentiableAt (x := q) (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

run_cmd recordBoundary "COEFFICIENT_LEMMAS_DONE"

set_option linter.style.haveILetI false in
theorem the_same_locally_bounded_native_scalar_cutoff_has_both_actual_deleted_axis_core_jet_limits :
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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  let fixedTan := fun a q : P =>
    ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q);
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap) (fixedTan a)) →
  S.GeometryConditions →
  ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (DA : ASDAdjoint.NativeAdjointConnection E J A.val.val),
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1;
    let ad := ASDAdjoint.AdjointModel;
    let β := ASDDomains.coefficientBasis;
    let r := ASDDomains.coefficientDimension;
    let iso := originalScalarGradientCoefficientIsometry r;
    let ambient := fun p : P => (p.val : Completion.Ambient disk);
    let zero := fun (T : ASDAdjoint.CovariantTensor E 0) =>
      CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (0 : ℕ);
    let grad := fun (T : ASDAdjoint.CovariantTensor E 0) (p : P) =>
      iso (CovariantSobolev.weightedJet ad g DA.val β (fun _ => 1) T (1 : ℕ) p);
    ∀ χA : Completion.Ambient disk → ℝ,
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χA → HasCompactSupport χA →
      let χ : P → ℝ := fun q => χA (ambient q);
      let K₀ := tsupport χA;
      let μK := μ.restrict (ambient ⁻¹' K₀);
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin 4) (q : P),
        |mvfderiv (𝓡 4) χ q (CovariantSobolev.metricFrame g q i)| ≤ C) →
      ∀ T : ASDAdjoint.CovariantTensor E 0,
        CovariantSobolev.SmoothTensor ad T →
        (∃ B : ℝ, 0 ≤ B ∧ ∀ q : P, ambient q ∈ K₀ → ‖T q 0‖ ≤ B) →
        MemLp (zero T) 2 μK → MemLp (grad T) 2 μK →
        let U : ASDAdjoint.CovariantTensor E 0 := fun q => (χ q)^2 • T q;
        CovariantSobolev.SmoothTensor ad U ∧ MemLp (zero U) 2 μ ∧ MemLp (grad U) 2 μ ∧
        ∃ W : ℕ → Core,
          (∀ n,
            let Kₙ := closure (ambient '' {q : P | (W n).val.val q 0 ≠ 0});
            IsCompact Kₙ ∧ Kₙ ⊆ K₀ ∧
              Disjoint Kₙ (range (Completion.surfaceMap disk))) ∧
          (∀ q : P, ∀ᶠ n in atTop, (W n).val.val q = U q) ∧
          Tendsto (fun n => eLpNorm (zero (W n).val.val - zero U) 2 μ) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (grad (W n).val.val - grad U) 2 μ) atTop (𝓝 0) := by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let X := Completion.Ambient disk
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  dsimp only
  intro hB hS A DA χA hχA hχAC hχRange hχBound T hT hLocalBound hfK hGradK
  let ad := ASDAdjoint.AdjointModel
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let iso := originalScalarGradientCoefficientIsometry r
  let J0 := CovariantSobolev.JetValue (n := 4) (r := r) 0 0
  let J1 := CovariantSobolev.JetValue (n := 4) (r := r) 0 1
  let Jv := fun (Z : ASDAdjoint.CovariantTensor E 0) (k : ℕ) =>
    CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) Z k
  let grad := fun (Z : ASDAdjoint.CovariantTensor E 0) (p : P) => iso (Jv Z 1 p)
  let χ : P → ℝ := fun p => χA p.val
  let K₀ := tsupport χA
  let ambient : P → X := fun p => p.val
  let s : Set P := ambient ⁻¹' K₀
  let μK := μ.restrict s
  let θ : P → ℝ := fun p => (χ p)^2
  let U : ASDAdjoint.CovariantTensor E 0 := fun p => θ p • T p
  let d (a : P → ℝ) (p : P) (i : Fin 4) :=
    mvfderiv (𝓡 4) a p (CovariantSobolev.metricFrame g p i)
  let product (a : P → ℝ) (f : P → J0) (p : P) : J1 :=
    WithLp.toLp 2 (fun k : (Fin 1 → Fin 4) × Fin r => d a p (k.1 0) * f p (0,k.2))
  have hSmoothSmul (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (Z : ASDAdjoint.CovariantTensor E 0) (hZ : CovariantSobolev.SmoothTensor ad Z) :
      CovariantSobolev.SmoothTensor ad (fun p => a p • Z p) := by
    intro q index
    have hs : ContDiffOn ℝ ∞ (a ∘ (extChartAt (𝓡 4) q).symm) (extChartAt (𝓡 4) q).target :=
      (ha.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
    apply ((hs.mono inter_subset_left).smul (hZ q index)).congr
    intro z hz
    exact ((trivializationAt ad (ASDAdjoint.Fiber E) q).linear ℝ hz.2).2 _ _
  have hRead0 (Z : ASDAdjoint.CovariantTensor E 0)
      (hZ : CovariantSobolev.SmoothTensor ad Z) (p : P) :
      Jv Z 0 p = CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g p b (Z p) :=
    original_unweighted_native_smooth_jet_is_original_CFC_readout E J g A.val.val DA 0 Z hZ 0 p
  have hProduct (a : P → ℝ) (ha : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ a)
      (Z : ASDAdjoint.CovariantTensor E 0) (hZ : CovariantSobolev.SmoothTensor ad Z) :
      let Z' : ASDAdjoint.CovariantTensor E 0 := fun p => a p • Z p
      let f : P → J0 := Jv Z 0
      let df : P → J1 := Jv Z 1
      Jv Z' 0 = (fun p => a p • f p) ∧
        Jv Z' 1 = (fun p => a p • df p + product a f p) := by
    intro Z' f df
    have hZ' := hSmoothSmul a ha Z hZ
    have hσ := original_smooth_scalar_tensor_has_smooth_native_section E J Z hZ
    have hLeibniz (p : P) (v : TangentSpace (𝓡 4) p) :
        CovariantSobolev.jetAt ad g DA.val Z' 1 p (fun _ => v) =
          a p • CovariantSobolev.jetAt ad g DA.val Z 1 p (fun _ => v) +
            mvfderiv (𝓡 4) a p v • Z p 0 := by
      have hV := original_adjoint_scalar_first_native_jet_value E J g DA.val Z' p v
      have hW := original_adjoint_scalar_first_native_jet_value E J g DA.val Z p v
      have hD := DA.val.isCovariantDerivativeOnUniv.leibniz
        ((hσ p).mdifferentiableAt (by simp)) (ha.mdifferentiableAt (x := p) (by simp))
      exact hV.trans ((DFunLike.congr_fun hD v).trans
        (congrArg (fun z => a p • z + mvfderiv (𝓡 4) a p v • Z p 0) hW.symm))
    constructor
    · funext p
      let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g p b
      calc
        _ = R (a p • Z p) := hRead0 Z' hZ' p
        _ = a p • R (Z p) := map_smul R _ _
        _ = _ := congrArg (fun x => a p • x) (hRead0 Z hZ p).symm
    · funext p
      apply WithLp.ofLp_injective 2
      funext k
      let i : Fin 4 := k.1 (0 : Fin 1)
      let v := CovariantSobolev.metricFrame g p i
      let R := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad p b
      have hv : (fun j : Fin 1 => CovariantSobolev.metricFrame g p (k.1 j)) = fun _ => v := by
        funext j
        rw [Subsingleton.elim j (0 : Fin 1)]
      have hW0 : f p (0,k.2) = R (Z p 0) k.2 := by
        have hExact := congrArg (fun (x : J0) => x (0,k.2)) (hRead0 Z hZ p)
        refine hExact.trans ?_
        let q0 : Fin 0 → TangentSpace (𝓡 4) p := fun j =>
          CovariantSobolev.metricFrame g p ((0 : Fin 0 → Fin 4) j)
        change (R (Z p q0)) k.2 = (R (Z p 0)) k.2
        exact congrArg (fun x : Fin 0 → TangentSpace (𝓡 4) p => (R (Z p x)) k.2)
          (Subsingleton.elim q0 0)
      have hRead (H : ASDAdjoint.CovariantTensor E 0) :
          (Jv H 1 p) k = (R (CovariantSobolev.jetAt ad g DA.val H 1 p (fun _ => v))) k.2 := by
        change 1 * CovariantSobolev.metricFiberCoefficient ad b p
          (CovariantSobolev.jetAt ad g DA.val H 1 p
            (fun j => CovariantSobolev.metricFrame g p (k.1 j))) k.2 = _
        rw [one_mul]
        exact congrArg (fun x : Fin 1 → TangentSpace (𝓡 4) p =>
          (R (CovariantSobolev.jetAt ad g DA.val H 1 p x)) k.2) hv
      have heVal : product a f p k = d a p i * f p (0,k.2) := rfl
      change (Jv Z' 1 p) k = (a p • df p + product a f p) k
      rw [PiLp.add_apply,PiLp.smul_apply,heVal,hW0,hRead Z']
      have hdfRead := hRead Z
      change df p k = _ at hdfRead
      rw [hdfRead]
      have hs := congrArg (fun x => (R x) k.2) (hLeibniz p v)
      simpa only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,d,v,i] using hs
  have hχS : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ χ :=
    hχA.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hθS : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ θ := hχS.pow 2
  have hθM : Measurable θ := hθS.continuous.measurable
  have hθRange (p : P) : 0 ≤ θ p ∧ θ p ≤ 1 := by
    change 0 ≤ (χ p)^2 ∧ (χ p)^2 ≤ 1
    exact ⟨sq_nonneg _, by simpa using
      (sq_le_sq₀ (hχRange p).1 zero_le_one).mpr (hχRange p).2⟩
  have hθD (p : P) (i : Fin 4) : d θ p i = 2 * χ p * d χ p i :=
    same_smooth_scalar_square_differential χ hχS p (CovariantSobolev.metricFrame g p i)
  obtain ⟨C,hC,hCB⟩ := hχBound
  have hθBound (p : P) (i : Fin 4) : |d θ p i| ≤ 2*C := by
    rw [hθD, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (hχRange p).1, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hχRange p).2).trans (hCB i p)) (by norm_num)
  have hθDMeas : Measurable (d θ) :=
    original_actual_preferred_scalar_differential_coefficients_measurable g hB _ hθS
  have hU : CovariantSobolev.SmoothTensor ad U := hSmoothSmul θ hθS T hT
  obtain ⟨hU0,hU1⟩ := hProduct θ hθS T hT
  have hTK : MemLp (Jv T 1) 2 μK := memLp_from_fixed_isometry iso (Jv T 1) hGradK
  have hfUK : MemLp (Jv U 0) 2 μK := by
    rw [hU0]
    exact normed_scalar_multiplier_memLp θ hθM hθRange (Jv T 0) hfK
  have hdfUK : MemLp (Jv U 1) 2 μK := by
    rw [hU1]
    exact (normed_scalar_multiplier_memLp θ hθM hθRange (Jv T 1) hTK).add
      (bounded_native_coefficient_product_memLp r (d θ) hθDMeas (2*C) (by positivity)
        hθBound (Jv T 0) hfK)
  have hK : IsCompact K₀ := hχAC
  have hsClosed : IsClosed s :=
    (show IsClosed (tsupport χA) from isClosed_closure).preimage continuous_subtype_val
  have hs : @MeasurableSet P (borel P) s :=
    @IsClosed.measurableSet P s _ (borel P) (by infer_instance) hsClosed
  have hχOff (p : P) (hp : p.val ∉ K₀) : χ p = 0 :=
    image_eq_zero_of_notMem_tsupport (f := χA) hp
  have hθOff (p : P) (hp : p.val ∉ K₀) : θ p = 0 := by
    simp only [θ,hχOff p hp,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hExtend {F : Type} [NormedAddCommGroup F] (f : P → F) (hf : MemLp f 2 μK)
      (h0 : ∀ p, p ∉ s → f p = 0) : MemLp f 2 μ := by
    have h : MemLp (s.indicator f) 2 μ :=
      (memLp_indicator_iff_restrict (μ := μ) (p := 2) (f := f) hs).mpr
        (show MemLp f 2 (μ.restrict s) from hf)
    refine (memLp_congr_ae (Eventually.of_forall ?_)).mp h
    intro p
    by_cases hp : p ∈ s
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, h0 p hp]
  have hfU : MemLp (Jv U 0) 2 μ :=
    hExtend _ hfUK fun p hp => by rw [hU0]; simp only [hθOff p hp,zero_smul]
  have hdfU : MemLp (Jv U 1) 2 μ := hExtend _ hdfUK fun p hp => by
    have hdOff (i : Fin 4) : d θ p i = 0 := by rw [hθD,hχOff p hp,mul_zero,zero_mul]
    rw [hU1]
    change θ p • Jv T 1 p + product θ (Jv T 0) p = 0
    rw [hθOff p hp,zero_smul,zero_add]
    apply PiLp.ext
    intro k
    change d θ p (k.1 ⟨0, by decide⟩) * Jv T 0 p (0,k.2) = 0
    rw [hdOff,zero_mul]
  have hGradU : MemLp (grad U) 2 μ := memLp_of_fixed_isometry iso (Jv U 1) hdfU
  obtain ⟨φ,hφ,hφZero,hφOne,hEnergyFin,hEnergy⟩ :=
    (scalar1043% "actual_compact_axis_capacity") S hS hB K₀ hK
  let η (n : ℕ) (p : P) := φ n p.val
  have hη (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η n) :=
    (hφ n).1.comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))
  have hηMeas (n : ℕ) : Measurable (η n) := (hη n).continuous.measurable
  have hηRange (n : ℕ) (p : P) : 0 ≤ η n p ∧ η n p ≤ 1 := (hφ n).2 p.val
  let Q (n : ℕ) := K₀ \ interior (φ n ⁻¹' ({0} : Set ℝ))
  have hQCompact (n : ℕ) : IsCompact (Q n) := hK.diff isOpen_interior
  have hQAxis (n : ℕ) : Disjoint (Q n) (range (Completion.surfaceMap disk)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hx.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hφZero n x ⟨hx.1,hy⟩] with y hyZero
    exact hyZero
  let Z (n : ℕ) : ASDAdjoint.CovariantTensor E 0 := fun p => η n p • U p
  have hZOff (n : ℕ) (p : P) (hp : p.val ∉ Q n) : Z n p 0 = 0 := by
    change η n p • (θ p • T p 0) = 0
    by_cases hpK : p.val ∈ K₀
    · have hpI : p.val ∈ interior (φ n ⁻¹' ({0} : Set ℝ)) := by
        by_contra hn
        exact hp ⟨hpK, hn⟩
      have hp0 : p.val ∈ (φ n) ⁻¹' ({0} : Set ℝ) := interior_subset hpI
      have h0 : η n p = 0 := hp0
      rw [h0, zero_smul]
    · rw [hθOff p hpK, zero_smul, smul_zero]
  let ψA (n : ℕ) (x : X) := φ n x * (χA x)^2
  have hψA (n : ℕ) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ψA n) :=
    (hφ n).1.mul (hχA.pow 2)
  have hZEq (n : ℕ) : (fun p : P => ψA n p.val • T p) = Z n := by
    funext p
    change (η n p * θ p) • T p = η n p • (θ p • T p)
    exact mul_smul _ _ _
  have hψSupport (n : ℕ) : tsupport (ψA n) ⊆ Q n := by
    apply closure_minimal _ (hQCompact n).isClosed
    intro x hx
    have hψ : ψA n x ≠ 0 := mem_support.mp hx
    refine ⟨?_, ?_⟩
    · by_contra hk
      have hχ : χA x = 0 := notMem_support.mp (fun hs => hk (subset_tsupport χA hs))
      exact hψ (by simp [ψA, hχ])
    · intro hi
      have hx0 : x ∈ φ n ⁻¹' ({0} : Set ℝ) := interior_subset hi
      have hφ : φ n x = 0 := hx0
      exact hψ (by simp [ψA, hφ])
  have hZ (n : ℕ) : CovariantSobolev.SmoothTensor ad (Z n) ∧
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 (Z n) := by
    have hs : CovariantSobolev.SmoothTensor ad (Z n) := by
      rw [← hZEq n]
      exact hSmoothSmul (fun p => ψA n p.val)
        ((hψA n).comp (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen))) T hT
    refine ⟨hs, fun i => fullAxisLift1001 E J (S.atlas.charts i) (Z n) hs (ψA n) ?_ ?_⟩
    · intro x hx hsx
      exact (Set.disjoint_left.mp (hQAxis n) (hψSupport n hsx)) hx
    · intro p hp
      rw [← hZEq n]
      change ψA n p.val • T p = 0
      rw [hp]
      apply ContinuousMultilinearMap.ext
      intro v
      change (0 : ℝ) • T p v = (0 : ASDAdjoint.Fiber E p)
      exact zero_smul ℝ (T p v)
  let f : P → J0 := Jv U 0
  let df : P → J1 := Jv U 1
  obtain ⟨B,hB0,hBbound⟩ := hLocalBound
  have hfBound (p : P) : ‖f p‖ ≤ B := by
    have hfRead : f p = θ p • Jv T 0 p := congrFun hU0 p
    have hTNorm : ‖Jv T 0 p‖ = ‖T p 0‖ :=
      (congrArg norm (hRead0 T hT p)).trans
        (original_native_scalar_CFC_readout_norm_eq_actual_fiber_norm E J g p (T p))
    rw [hfRead, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθRange p).1, hTNorm]
    by_cases hp : p.val ∈ K₀
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hθRange p).2).trans (hBbound p hp)
    · rwa [hθOff p hp, zero_mul]
  have hd (n : ℕ) : Measurable (d (η n)) :=
    original_actual_preferred_scalar_differential_coefficients_measurable g hB _ (hη n)
  let e (n : ℕ) : P → J1 := product (η n) f
  have hProductConvergence : (∀ n, MemLp (e n) 2 μ) ∧
      Tendsto (fun n => eLpNorm (e n) 2 μ) atTop (𝓝 0) :=
    (scalar1043% "product_jet_coefficients_tendsto")
      μ r (fun n => d (η n)) hd f hfU B hB0 hfBound hEnergyFin hEnergy
  obtain ⟨he,heLim⟩ := hProductConvergence
  have hZ0 (n : ℕ) : Jv (Z n) 0 = fun p => η n p • f p :=
    (hProduct (η n) (hη n) U hU).1
  have hZ1 (n : ℕ) : Jv (Z n) 1 = fun p => η n p • df p + e n p :=
    (hProduct (η n) (hη n) U hU).2
  obtain ⟨hfZ,hfLim⟩ := (scalar1043% "scalar_cut_tends_in_original_L2") μ η hηMeas hηRange hφOne f hfU
  obtain ⟨hdfZ,hdfLim⟩ := (scalar1043% "scalar_cut_tends_in_original_L2") μ η hηMeas hηRange hφOne df hdfU
  have hZ1Mem (n : ℕ) : MemLp (Jv (Z n) 1) 2 μ := (hZ1 n).symm ▸ (hdfZ n).add (he n)
  have hZMem (n : ℕ) (j : Fin 2) : MemLp (Jv (Z n) j.val) 2 μ := by
    fin_cases j
    · exact (hZ0 n).symm ▸ hfZ n
    · exact hZ1Mem n
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ A.val.val DA 0 1
  let W (n : ℕ) : Core := ⟨⟨Z n,(hZ n).1,hZMem n⟩,(hZ n).2⟩
  have hDiff0 (n : ℕ) : Jv (Z n) 0 - Jv U 0 = fun p => (η n p-1) • f p := by
    rw [hZ0 n]
    funext p
    simp [f,sub_smul]
  have hDiff1 (n : ℕ) :
      Jv (Z n) 1 - Jv U 1 = (fun p => (η n p-1) • df p) + e n := by
    rw [hZ1 n]
    funext p
    simp only [df,Pi.sub_apply,Pi.add_apply,sub_smul,one_smul]
    abel
  have hFirstLim : Tendsto (fun n => eLpNorm (Jv (Z n) 1 - Jv U 1) 2 μ) atTop (𝓝 0) := by
    have hTop := hdfLim.add heLim
    rw [add_zero] at hTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTop (fun _ => zero_le)
    intro n
    change eLpNorm (Jv (Z n) 1 - Jv U 1) 2 μ ≤
      eLpNorm (fun p => (η n p-1) • df p) 2 μ + eLpNorm (e n) 2 μ
    rw [hDiff1 n]
    exact eLpNorm_add_le (by norm_num)
  have hFirstIsoLim : Tendsto (fun n => eLpNorm (grad (Z n) - grad U) 2 μ) atTop (𝓝 0) := by
    apply hFirstLim.congr'
    apply Eventually.of_forall
    intro n
    have hGradZn : MemLp (grad (Z n)) 2 μ := memLp_of_fixed_isometry iso (Jv (Z n) 1) (hZ1Mem n)
    apply eLpNorm_congr_norm_ae ((hZ1Mem n).sub hdfU).aestronglyMeasurable
      (hGradZn.sub hGradU).aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    change ‖Jv (Z n) 1 p - Jv U 1 p‖ = ‖iso (Jv (Z n) 1 p) - iso (Jv U 1 p)‖
    rw [← map_sub,iso.norm_map]
  refine ⟨hU,hfU,hGradU,W,?_,?_,?_,hFirstIsoLim⟩
  · intro n
    let Kn := closure ((Subtype.val : P → X) '' {p : P | Z n p 0 ≠ 0})
    have hKnQ : Kn ⊆ Q n := closure_minimal (by
      rintro x ⟨p,hp,rfl⟩
      exact Classical.byContradiction fun h => hp (hZOff n p h)) (hQCompact n).isClosed
    exact ⟨(hQCompact n).of_isClosed_subset isClosed_closure hKnQ,
      hKnQ.trans (fun _ hp => hp.1), (hQAxis n).mono_left hKnQ⟩
  · intro p
    filter_upwards [hφOne p] with n hn
    change η n p • U p = U p
    rw [show η n p = 1 from hn, one_smul]
  · exact hfLim.congr' (Eventually.of_forall fun n =>
      congrArg (fun h : P → J0 => eLpNorm h 2 μ) (hDiff0 n).symm)

run_cmd recordBoundary "THE_SAME_CUTOFF_AND_BOTH_DELETED_AXIS_JET_LIMITS_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalAmbientCutoffTestOfBoundedSmoothScalarHasActualCoreApproximants
