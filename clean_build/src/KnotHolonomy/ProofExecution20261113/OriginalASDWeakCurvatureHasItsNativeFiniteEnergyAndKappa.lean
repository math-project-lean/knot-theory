import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 750000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
universe u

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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let TForm := ASDClosedGraph.TwoForm E;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap);
  let Energy := fun (F : TForm) (q : P) => ‖read F q‖ ^ 2;
  let Kappa := ASDClosedGraph.curvatureKappaDensity E g;
  let ASD := fun (F : TForm) => ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0;
  let Finite := fun (F : TForm) => MemLp (read F) 2 μ;
  let Repr := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order;
  let Relation := ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order;
  (∀ (F : TForm) (q : P), ASDClosedGraph.selfDualPart E g F q = 0 →
    Kappa F q = Energy F q / (8 * Real.pi ^ 2)) ∧
  (∀ (F : TForm), Finite F → Integrable (Energy F) μ ∧
    (ASD F → Integrable (Kappa F) μ ∧
      (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2) ∧
      0 ≤ ∫ q, Kappa F q ∂μ)) ∧
  (∀ (Fs : ℕ → TForm) (F : TForm), (∀ n, Finite (Fs n)) → Finite F →
    Tendsto (fun n => eLpNorm (fun q => read (Fs n) q - read F q) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fun q => Energy (Fs n) q - Energy F q) 1 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ q, Energy (Fs n) q ∂μ) atTop (𝓝 (∫ q, Energy F q ∂μ)) ∧
    ((∀ n, ASD (Fs n)) → ASD F →
      Tendsto (fun n => eLpNorm (fun q => Kappa (Fs n) q - Kappa F q) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ q, Kappa (Fs n) q ∂μ) atTop (𝓝 (∫ q, Kappa F q ∂μ)))) ∧
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let m := S.order;
    let A := X 1 (m-1);
    let Y := X 2 (m-2);
    let incRead : Y → P → VRead :=
      fun c => c.val ⟨0, Nat.succ_pos (m-2)⟩;
    ∀ (Fref : TForm), ASDClosedGraph.CurvatureRepresents E Aref Fref → Finite Fref →
      ∃ inc : A → Y, Continuous inc ∧
        (∀ x : A, ∃ F : TForm,
          Repr (enc 1 (m-1) x) F ∧ Finite F ∧
          (read F =ᵐ[μ] fun q => @Add.add VRead _ (read Fref q) (incRead (inc x) q))) ∧
        (ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1) →
          (∀ x : A, ASDClosedGraph.IsSolution E J S.atlas g μ S.reference Dref m
            (fun _ => 1) (enc 1 (m-1) x) →
            ∃ F : TForm, Repr (enc 1 (m-1) x) F ∧ ASD F ∧ Finite F ∧
              (read F =ᵐ[μ] fun q => @Add.add VRead _ (read Fref q) (incRead (inc x) q)) ∧
              Integrable (Kappa F) μ ∧
              Relation (enc 1 (m-1) x) (∫ q, Kappa F q ∂μ) ∧
              (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2)) ∧
          ASDClosedGraph.OriginalASDKappaExistenceGoal E J S.atlas g μ S.reference Dref m)

open PhysicalTangentMetric PhysicalTangent
open scoped InnerProductSpace
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

private theorem pair_eta {V : Type*} (v : Fin 2 → V) : ![v 0, v 1] = v := by
  funext i
  fin_cases i <;> rfl

private def alternatingPair {U W : Type*}
    [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]
    [AddCommMonoid W] [Module ℝ W] [TopologicalSpace W]
    (c : U [×2]→L[ℝ] W) (h : ∀ v : U, c ![v,v] = 0) : U [⋀^Fin 2]→L[ℝ] W := by
  refine ⟨c, ?_⟩
  intro v i j he hij
  have h01 : v 0 = v 1 := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact he
    · exact he.symm
    · exact (hij rfl).elim
  rw [← pair_eta v, ← h01]
  exact h _

private theorem double_pair_sum {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : V [⋀^Fin 2]→L[ℝ] W) (v : Fin 4 → V) :
    (∑ a : Fin 2 → Fin 4, ‖F (v ∘ a)‖ ^ 2) =
      2 * ∑ l : Fin 6, ‖F ![v (ASDGeometry.pairFirst l), v (ASDGeometry.pairSecond l)]‖ ^ 2 := by
  classical
  let h (i j : Fin 4) : ℝ := ‖F ![v i,v j]‖ ^ 2
  have hDiag (i : Fin 4) : h i i = 0 := by
    have he : F ![v i,v i] = 0 :=
      F.map_eq_zero_of_eq ![v i,v i] (i := 0) (j := 1) rfl (by decide)
    simp [h, he]
  have hSwap (i j : Fin 4) : h i j = h j i := by
    have he : ![v j,v i] = (![v i,v j] : Fin 2 → V) ∘ Equiv.swap 0 1 := by
      funext a
      fin_cases a <;> rfl
    change ‖F ![v i,v j]‖ ^ 2 = ‖F ![v j,v i]‖ ^ 2
    rw [he]
    have hs : F ((![v i,v j] : Fin 2 → V) ∘ Equiv.swap 0 1) = -F ![v i,v j] :=
      F.toAlternatingMap.map_swap _ (by decide : (0 : Fin 2) ≠ 1)
    rw [hs, norm_neg]
  calc
    _ = ∑ a : Fin 2 → Fin 4, h (a 0) (a 1) := by
      apply Finset.sum_congr rfl
      intro a _
      change ‖F (v ∘ a)‖ ^ 2 = ‖F ![(v ∘ a) 0,(v ∘ a) 1]‖ ^ 2
      rw [pair_eta]
    _ = ∑ ij : Fin 4 × Fin 4, h ij.1 ij.2 := by
      let equiv : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
        ⟨fun a => (a 0,a 1), fun ij => ![ij.1,ij.2], pair_eta, fun _ => rfl⟩
      exact equiv.sum_comp (fun ij => h ij.1 ij.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ i : Fin 4, ∑ j : Fin 4, h i j) =
        2 * ∑ l : Fin 6, h (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l)
      simp only [Fin.sum_univ_four, Fin.sum_univ_six, ASDGeometry.pairFirst, ASDGeometry.pairSecond,
        Matrix.cons_val_zero]
      change (h 0 0 + h 0 1 + h 0 2 + h 0 3) + (h 1 0 + h 1 1 + h 1 2 + h 1 3) +
        (h 2 0 + h 2 1 + h 2 2 + h 2 3) + (h 3 0 + h 3 1 + h 3 2 + h 3 3) =
        2 * (h 0 1 + h 0 2 + h 0 3 + h 2 3 + h 3 1 + h 1 2)
      simp only [hDiag]
      rw [hSwap 1 0, hSwap 2 0, hSwap 3 0, hSwap 2 1, hSwap 1 3, hSwap 3 2]
      ring

private theorem frobenius_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] (o : OrthonormalBasis (Fin 2) ℂ V)
    (A : ASDAdjoint.AdjointFiber V) :
    (∑ i : Fin 2, ∑ j : Fin 2, ‖o.repr (ASDAdjoint.AdjointFiber.toEnd V A (o j)) i‖ ^ 2) =
      2 * ‖A‖ ^ 2 := by
  let T := ASDAdjoint.AdjointFiber.toEnd V A
  have hTrace : (LinearMap.trace ℂ V (T.adjoint.comp T).toLinearMap).re =
      ∑ j : Fin 2, ‖T (o j)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ o, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (inner ℂ (o j) (T.adjoint (T (o j)))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  change (∑ i : Fin 2, ∑ j : Fin 2, ‖o.repr (T (o j)) i‖ ^ 2) = 2 * ‖A‖ ^ 2
  rw [Finset.sum_comm, ASDAdjoint.AdjointFiber.norm_sq_trace, hTrace]
  have hParseval (j : Fin 2) :
      (∑ i : Fin 2, ‖o.repr (T (o j)) i‖ ^ 2) = ‖T (o j)‖ ^ 2 := by
    rw [← EuclideanSpace.norm_sq_eq, o.repr.norm_map]
  simp_rw [hParseval]
  ring

set_option linter.style.haveILetI false in
private def positiveMetricBasis {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    {b : OrthonormalBasis (Fin 4) ℝ (PhysicalTangent g q) //
      0 < ASDGeometry.orientationForm G q (fun i => toNative g q (b i))} := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  let O := ASDGeometry.orientationForm G q
  let b := CFCMetricReadout.originalMetricONB g q
  let B := b.toBasis.map (toNative g q)
  have hne : O B ≠ 0 := by
    intro hz
    have hO : O.toAlternatingMap = 0 := by
      rw [AlternatingMap.eq_smul_basis_det B O.toAlternatingMap]
      change O B • B.det = 0
      rw [hz, zero_smul]
    have hvanishes := congrArg (fun F => F (ASDGeometry.tangentFrame G q)) hO
    exact native_ambient_inclusion_orientation_ne_zero G q hvanishes
  change O (fun i => toNative g q (b i)) ≠ 0 at hne
  by_cases h : 0 < O (fun i => toNative g q (b i))
  · exact ⟨b, h⟩
  · let swap := Equiv.swap (0 : Fin 4) 1
    refine ⟨b.reindex swap.symm, ?_⟩
    change 0 < O (fun i => toNative g q (b.reindex swap.symm i))
    simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    have hm : O ((fun i => toNative g q (b i)) ∘ swap) =
        -O (fun i => toNative g q (b i)) :=
      O.toAlternatingMap.map_swap _ (by decide : (0 : Fin 4) ≠ 1)
    change 0 < O ((fun i => toNative g q (b i)) ∘ swap)
    rw [hm]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hne)

section EnergyLimits

variable {P V : Type*} [MeasurableSpace P] {μ : Measure P} [NormedAddCommGroup V]

private theorem norm_sq_integrable {f : P → V} (hf : MemLp f 2 μ) :
    Integrable (fun q => ‖f q‖ ^ 2) μ := by
  exact hf.integrable_norm_pow (p := 2) (by decide)

private theorem norm_sq_l1_limit {fs : ℕ → P → V} {f : P → V}
    (hfs : ∀ n, MemLp (fs n) 2 μ) (hf : MemLp f 2 μ)
    (hL2 : Tendsto (fun n => eLpNorm (fun q => fs n q - f q) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun q => ‖fs n q‖ ^ 2 - ‖f q‖ ^ 2) 1 μ) atTop (𝓝 0) := by
  let δ n (q : P) := ‖fs n q - f q‖
  let s n (q : P) := ‖fs n q‖ + ‖f q‖
  let base := eLpNorm f 2 μ
  have htop : base ≠ (∞ : ℝ≥0∞) := hf.eLpNorm_ne_top
  have hBound (n : ℕ) :
      eLpNorm (fun q => ‖fs n q‖ ^ 2 - ‖f q‖ ^ 2) 1 μ ≤
        eLpNorm (fun q => fs n q - f q) 2 μ *
          (eLpNorm (fun q => fs n q - f q) 2 μ + base + base) := by
    have hδ := ((hfs n).sub hf).norm
    have hs := (hfs n).norm.add hf.norm
    have hsn : eLpNorm (s n) 2 μ ≤ eLpNorm (fun q => fs n q - f q) 2 μ + base + base := by
      calc
        _ ≤ eLpNorm (fs n) 2 μ + base := by
          have hadd := eLpNorm_add_le (μ := μ) (p := 2) (f := fun q => ‖fs n q‖)
            (g := fun q => ‖f q‖) (by norm_num)
          change eLpNorm (s n) 2 μ ≤ _ at hadd
          rw [eLpNorm_norm _ (hfs n).aestronglyMeasurable,
            eLpNorm_norm _ hf.aestronglyMeasurable] at hadd
          exact hadd
        _ ≤ _ := by
          apply add_le_add _ le_rfl
          change eLpNorm (fs n) 2 μ ≤ eLpNorm (fs n - f) 2 μ + base
          simpa only [sub_add_cancel] using
            (eLpNorm_add_le (μ := μ) (p := 2) (f := fs n - f) (g := f) (by norm_num))
    calc
      _ ≤ eLpNorm (δ n * s n) 1 μ := by
        refine eLpNorm_mono ((norm_sq_integrable (hfs n)).sub (norm_sq_integrable hf)).1 ?_
        intro q
        rw [Pi.mul_apply, show ‖fs n q‖ ^ 2 - ‖f q‖ ^ 2 =
            (‖fs n q‖ - ‖f q‖) * (‖fs n q‖ + ‖f q‖) by ring]
        simp only [norm_mul]
        rw [Real.norm_eq_abs (‖fs n q‖ - ‖f q‖), show ‖δ n q‖ = δ n q from norm_norm _,
          show ‖s n q‖ = s n q by
          exact Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ eLpNorm (δ n) 2 μ * eLpNorm (s n) 2 μ := by
        change eLpNorm (fun q => δ n q * s n q) 1 μ ≤ _
        simpa only [ENNReal.coe_one, one_mul] using
          (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1)
            (f := δ n) (g := s n) (· * ·) 1 continuous_mul
            hδ.aestronglyMeasurable hs.aestronglyMeasurable
            (Eventually.of_forall (fun _ : P => by simp [norm_mul])))
      _ ≤ _ := by
        have hδnorm : eLpNorm (δ n) 2 μ = eLpNorm (fs n - f) 2 μ :=
          eLpNorm_norm _ ((hfs n).sub hf).aestronglyMeasurable
        rw [hδnorm]
        exact mul_le_mul_right hsn _
  have hsum : Tendsto (fun n => eLpNorm (fun q => fs n q - f q) 2 μ + base + base)
      atTop (𝓝 (base + base)) := by
    simpa only [zero_add] using (hL2.add tendsto_const_nhds).add tendsto_const_nhds
  have hprod := ENNReal.Tendsto.mul hL2 (Or.inr (ENNReal.add_ne_top.mpr ⟨htop,htop⟩))
    hsum (Or.inr ENNReal.zero_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using hprod) (fun _ => zero_le) hBound

end EnergyLimits

set_option linter.style.haveILetI false in
private theorem curvature_kappa_pointwise :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let TForm := ASDClosedGraph.TwoForm E;
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap);
  let Energy := fun (F : TForm) (q : P) => ‖read F q‖ ^ 2;
  (∀ (F : TForm) (q : P), ASDClosedGraph.selfDualPart E g F q = 0 →
    ASDClosedGraph.curvatureKappaDensity E g F q = Energy F q / (8 * Real.pi ^ 2)) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hν hGeom TForm VRead read Energy
  let b (q : P) := (positiveMetricBasis G g q).val
  let e (q : P) : Model 4 ≃L[ℝ] Tan q :=
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv ((b q).toBasis.map (toNative g q))
      (Equiv.refl (Fin 4))).toContinuousLinearEquiv
  let v (q : P) (i : Fin 4) : Tan q := toNative g q (b q i)
  have he (q : P) (i : Fin 4) : e q (EuclideanSpace.single i (1 : ℝ)) = v q i := by
    rw [← EuclideanSpace.basisFun_apply]
    change ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.equiv ((b q).toBasis.map (toNative g q))
      (Equiv.refl (Fin 4))) ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) = _
    rw [Basis.equiv_apply]
    rfl
  have hGram (q : P) (i j : Fin 4) :
      g.tensor q (e q (EuclideanSpace.single i (1 : ℝ))) (e q (EuclideanSpace.single j (1 : ℝ))) =
        if i = j then 1 else 0 := by
    rw [he, he]
    exact (orthonormal_iff_ite.mp (b q).orthonormal i j)
  have hOrient (q : P) :
      0 < ASDGeometry.orientationForm G q (fun i => e q (EuclideanSpace.single i (1 : ℝ))) := by
    simp only [he]
    exact (positiveMetricBasis G g q).property
  let o (q : P) : OrthonormalBasis (Fin 2) ℂ (E.Fiber q) :=
    (stdOrthonormalBasis ℂ (E.Fiber q)).reindex (finCongr (by
      let f := VectorBundle.continuousLinearEquivAt ℂ SU2Model E.Fiber q
      simpa [SU2Model] using f.toLinearEquiv.finrank_eq))
  let M (F : TForm) (q : P) (l : Fin 6) (i j : Fin 2) : ℂ :=
    (o q).repr (ASDAdjoint.AdjointFiber.toEnd _
      (F q ![e q (EuclideanSpace.single (ASDGeometry.pairFirst l) 1),
        e q (EuclideanSpace.single (ASDGeometry.pairSecond l) 1)]) (o q j)) i
  let coeff := ASDDomains.coefficientBasis
  let reader (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q coeff
  have hRead (F : TForm) (q : P) : read F q = reader q (F q).toContinuousMultilinearMap := by
    exact unweighted_tensor_readout coeff g (fun q => (F q).toContinuousMultilinearMap) q
  have hEnergy (F : TForm) (q : P) :
      Energy F q = ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖M F q l i j‖ ^ 2 := by
    calc
      Energy F q = ∑ a : Fin 2 → Fin 4, ‖F q (v q ∘ a)‖ ^ 2 := by
        change ‖read F q‖ ^ 2 = _
        rw [hRead]
        exact CFCMetricReadout.originalTensorReadout_norm_sq ad g q coeff (b q)
          (F q).toContinuousMultilinearMap
      _ = 2 * ∑ l : Fin 6, ‖F q ![v q (ASDGeometry.pairFirst l),v q (ASDGeometry.pairSecond l)]‖ ^ 2 :=
        double_pair_sum (F q) (v q)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        simp only [M, he q (ASDGeometry.pairFirst l), he q (ASDGeometry.pairSecond l)]
        exact (frobenius_sum (o q) (F q ![v q (ASDGeometry.pairFirst l),v q (ASDGeometry.pairSecond l)])).symm
  have hKappaPoint (F : TForm) (q : P) (hASD : ASDClosedGraph.selfDualPart E g F q = 0) :
      ASDClosedGraph.curvatureKappaDensity E g F q = Energy F q / (8 * Real.pi ^ 2) := by
    let parent :=
      OriginalASDPhysicalCurvatureHasItsActualKappaAndEnergy.the_same_original_curvature_supplies_its_kappa_energy_and_integral_limits
        S hν hGeom
    have hp := (parent.2.2.2 e o hGram hOrient).1 F q
    have h := hp.2 hASD
    rw [hEnergy]
    exact h
  exact hKappaPoint

private theorem finite_energy_rows {P V Fm : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] {μ : Measure P}
    (read : Fm → P → V) (Kappa : Fm → P → ℝ) (asd : Fm → P → Prop)
    (hKappaPoint : ∀ F q, asd F q → Kappa F q = ‖read F q‖ ^ 2 / (8 * Real.pi ^ 2)) :
  let Energy := fun (F : Fm) (q : P) => ‖read F q‖ ^ 2;
  let Finite := fun F => MemLp (read F) 2 μ;
  let ASD := fun F => ∀ᵐ q ∂μ, asd F q;
  (∀ (F : Fm), Finite F → Integrable (Energy F) μ ∧
    (ASD F → Integrable (Kappa F) μ ∧
      (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2) ∧
      0 ≤ ∫ q, Kappa F q ∂μ)) ∧
  (∀ (Fs : ℕ → Fm) (F : Fm), (∀ n, Finite (Fs n)) → Finite F →
    Tendsto (fun n => eLpNorm (fun q => read (Fs n) q - read F q) 2 μ) atTop (𝓝 0) →
    Tendsto (fun n => eLpNorm (fun q => Energy (Fs n) q - Energy F q) 1 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ q, Energy (Fs n) q ∂μ) atTop (𝓝 (∫ q, Energy F q ∂μ)) ∧
    ((∀ n, ASD (Fs n)) → ASD F →
      Tendsto (fun n => eLpNorm (fun q => Kappa (Fs n) q - Kappa F q) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ q, Kappa (Fs n) q ∂μ) atTop (𝓝 (∫ q, Kappa F q ∂μ)))) := by
  intro Energy Finite ASD
  let scale : ℝ := 8 * Real.pi ^ 2
  have hAe (F : Fm) (hASD : ASD F) :
      Kappa F =ᵐ[μ] fun q => scale⁻¹ * Energy F q := by
    filter_upwards [hASD] with q hq
    rw [hKappaPoint F q hq, div_eq_inv_mul]
  have hInt (F : Fm) (hf : Finite F) (hASD : ASD F) :
      Integrable (Kappa F) μ ∧ (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / scale ∧
        0 ≤ ∫ q, Kappa F q ∂μ := by
    have hi := norm_sq_integrable hf
    have heq := hAe F hASD
    refine ⟨(hi.const_mul _).congr heq.symm, ?_, ?_⟩
    · rw [integral_congr_ae heq, integral_const_mul, div_eq_inv_mul]
    · rw [integral_congr_ae heq]
      exact integral_nonneg (fun q => mul_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ scale))
        (sq_nonneg ‖read F q‖))
  refine ⟨fun F hf => ⟨norm_sq_integrable hf, hInt F hf⟩, ?_⟩
  intro Fs F hfs hf hL2
  have hEnergyL1 := norm_sq_l1_limit hfs hf hL2
  refine ⟨hEnergyL1, tendsto_integral_of_L1' (Energy F)
    (Eventually.of_forall fun n => norm_sq_integrable (hfs n)) hEnergyL1, ?_⟩
  intro hAs ha
  have hScale :
      Tendsto (fun n => ‖scale⁻¹‖ₑ *
        eLpNorm (fun q => Energy (Fs n) q - Energy F q) 1 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hEnergyL1
      (Or.inr (by simp))
  have hKappaL1 :
      Tendsto (fun n => eLpNorm (fun q => Kappa (Fs n) q - Kappa F q) 1 μ) atTop (𝓝 0) := by
    refine hScale.congr (fun n => ?_)
    rw [← eLpNorm_const_smul]
    apply eLpNorm_congr_ae
    filter_upwards [hAe (Fs n) (hAs n), hAe F ha] with q hq hq'
    change scale⁻¹ * (Energy (Fs n) q - Energy F q) = _
    rw [hq, hq', mul_sub]
  exact ⟨hKappaL1, tendsto_integral_of_L1' (Kappa F)
    (Eventually.of_forall fun n => (hInt (Fs n) (hfs n) (hAs n)).1) hKappaL1⟩

set_option linter.style.haveILetI false in
private theorem weak_curvature_finite_energy :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let TForm := ASDClosedGraph.TwoForm E;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap);
  let Energy := fun (F : TForm) (q : P) => ‖read F q‖ ^ 2;
  let Kappa := ASDClosedGraph.curvatureKappaDensity E g;
  let ASD := fun (F : TForm) => ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0;
  let Finite := fun (F : TForm) => MemLp (read F) 2 μ;
  let Repr := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order;
  let Relation := ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order;
  (∀ (F : TForm), Finite F → ASD F →
    Integrable (Kappa F) μ ∧
      (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2) ∧
      0 ≤ ∫ q, Kappa F q ∂μ) →
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let m := S.order;
    let A := X 1 (m-1);
    let Y := X 2 (m-2);
    let incRead : Y → P → VRead :=
      fun c => c.val ⟨0, Nat.succ_pos (m-2)⟩;
    ∀ (Fref : TForm), ASDClosedGraph.CurvatureRepresents E Aref Fref → Finite Fref →
      ∃ inc : A → Y, Continuous inc ∧
        (∀ x : A, ∃ F : TForm,
          Repr (enc 1 (m-1) x) F ∧ Finite F ∧
          (read F =ᵐ[μ] fun q => @Add.add VRead _ (read Fref q) (incRead (inc x) q))) ∧
        (ASDClosedGraph.OriginalPDEAgreementGoal E J S.atlas g μ S.reference Dref m (fun _ => 1) →
          (∀ x : A, ASDClosedGraph.IsSolution E J S.atlas g μ S.reference Dref m
            (fun _ => 1) (enc 1 (m-1) x) →
            ∃ F : TForm, Repr (enc 1 (m-1) x) F ∧ ASD F ∧ Finite F ∧
              (read F =ᵐ[μ] fun q => @Add.add VRead _ (read Fref q) (incRead (inc x) q)) ∧
              Integrable (Kappa F) μ ∧
              Relation (enc 1 (m-1) x) (∫ q, Kappa F q ∂μ) ∧
              (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2)) ∧
          ASDClosedGraph.OriginalASDKappaExistenceGoal E J S.atlas g μ S.reference Dref m) := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hν hGeom TForm Tensor VRead read Energy Kappa ASD Finite Repr Relation
    hInt Jet Native X hX enc m A Y incRead Fref hRef hFin
  let coeff := ASDDomains.coefficientBasis
  let reader (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) ad g q coeff
  have hRead (F : TForm) (q : P) : read F q = reader q (F q).toContinuousMultilinearMap :=
    unweighted_tensor_readout coeff g (fun q => (F q).toContinuousMultilinearMap) q
  let parent :=
    OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures.the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment
      S hGeom X hX
  let D := Classical.choose parent
  let hD := Classical.choose_spec parent
  let Alt := Classical.choose hD
  let hAlt := Classical.choose_spec hD
  let B := Classical.choose hAlt
  let hB := Classical.choose_spec hAlt
  let rows := Classical.choose_spec hB
  let inc : A → Y := fun x => Alt (D x) + B x x
  have hCont : Continuous inc := rows.2.2.2.2.1
  have hWeakRows := rows.2.2.2.2.2.2.2.2
  have hValues (x : A) : ∃ F : TForm, Repr (enc 1 (m-1) x) F ∧ Finite F ∧
      (read F =ᵐ[μ] fun q => read Fref q + incRead (inc x) q) := by
    obtain ⟨a, da, c, ha, _, hWeak, hc, hDiag, hInc⟩ := hWeakRows x
    let Q : TForm := fun q => alternatingPair (c q) (hDiag q)
    let F : TForm := fun q => Fref q + Q q
    have hId : ASDClosedGraph.WeakCurvatureIdentity E μ a da Fref F := by
      change ∀ᵐ q ∂μ, ∀ (v w : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (F q ![v,w]) s =
          ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (da q ![v,w] - da q ![w,v]) s +
          ASDAdjoint.AdjointFiber.toEnd _ (a q ![v])
            (ASDAdjoint.AdjointFiber.toEnd _ (a q ![w]) s) -
          ASDAdjoint.AdjointFiber.toEnd _ (a q ![w])
            (ASDAdjoint.AdjointFiber.toEnd _ (a q ![v]) s)
      filter_upwards [hInc] with q hq
      intro v w s
      have hEndAdd (x y : ASDAdjoint.Fiber E q) :
          ASDAdjoint.AdjointFiber.toEnd _ (x + y) s =
            ASDAdjoint.AdjointFiber.toEnd _ x s + ASDAdjoint.AdjointFiber.toEnd _ y s := rfl
      change ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v,w] + c q ![v,w]) s = _
      rw [hq v w, hEndAdd, hEndAdd]
      rw [original_adjoint_commutator_toEnd_apply]
      abel
    have hReadQ : read Q =ᵐ[μ] incRead (inc x) := by
      change read Q =ᵐ[μ] (fun q => (1 : ℝ) • incRead (inc x) q) at hc
      simpa only [one_smul] using hc
    have hReadF : read F =ᵐ[μ] fun q => read Fref q + incRead (inc x) q := by
      filter_upwards [hReadQ] with q hq
      calc
        read F q = reader q ((Fref q).toContinuousMultilinearMap
            + (Q q).toContinuousMultilinearMap) := hRead F q
        _ = _ := by rw [map_add, ← hRead Fref q, ← hRead Q q, hq]
    have hLp : MemLp (incRead (inc x)) 2 μ :=
      Lp.memLp ((inc x).val ⟨0, Nat.succ_pos (m-2)⟩)
    have hSum : MemLp (fun q => read Fref q + incRead (inc x) q) 2 μ :=
      MemLp.add hFin hLp
    exact ⟨F, ⟨a, da, Fref, ha, hWeak, hRef, hId⟩, MemLp.ae_eq hReadF.symm hSum, hReadF⟩
  refine ⟨inc, hCont, hValues, ?_⟩
  intro hPDE
  have hSolutions (x : A)
      (hx : ASDClosedGraph.IsSolution E J S.atlas g μ S.reference Dref m
        (fun _ => 1) (enc 1 (m-1) x)) :
      ∃ F : TForm, Repr (enc 1 (m-1) x) F ∧ ASD F ∧ Finite F ∧
        (read F =ᵐ[μ] fun q => read Fref q + incRead (inc x) q) ∧
        Integrable (Kappa F) μ ∧ Relation (enc 1 (m-1) x) (∫ q, Kappa F q ∂μ) ∧
        (∫ q, Kappa F q ∂μ) = (∫ q, Energy F q ∂μ) / (8 * Real.pi ^ 2) := by
    obtain ⟨F, hRep, hF, hReadF⟩ := hValues x
    obtain ⟨a, da, R, ha, hda, hR, hFid⟩ := hRep
    obtain ⟨a', da', R', F', ha', hda', hR', hFid', hASD'⟩ :=
      (hPDE (enc 1 (m-1) x)).mp hx
    have hEq :=
      OriginalASDWeakCurvatureIsDeterminedByTheSameConfiguration.the_same_original_weak_curvature_is_determined_by_the_completed_configuration
        S hGeom (enc 1 (m-1) x) a a' da da' F F' R R' ha ha' hda hda' hR hR' hFid hFid'
    have hASD : ASD F := by
      filter_upwards [hEq, hASD'] with q hq hq'
      change (1/2 : ℝ) • (F q + ASDGeometry.hodgeAt G g q (F q)) = 0
      rw [hq.2.2]
      exact hq'
    have hi := hInt F hF hASD
    exact ⟨F, ⟨a, da, R, ha, hda, hR, hFid⟩, hASD, hF, hReadF, hi.1,
      ⟨F, ⟨a, da, R, ha, hda, hR, hFid⟩, hi.1, rfl⟩, hi.2.1⟩
  refine ⟨hSolutions, ?_⟩
  intro u
  let x : A := ⟨u.val.val, by
    change u.val.val ∈ (X 1 (m-1) : Set (Jet 1 (m-1)))
    rw [hX]
    exact u.val.property⟩
  have hx : enc 1 (m-1) x = u.val := Subtype.ext rfl
  have hSol : ASDClosedGraph.IsSolution E J S.atlas g μ S.reference Dref m
      (fun _ => 1) (enc 1 (m-1) x) := by
    rw [hx]
    exact u.property
  obtain ⟨F, _, _, _, _, _, hRel, _⟩ := hSolutions x hSol
  rw [hx] at hRel
  exact ⟨∫ q, Kappa F q ∂μ, hRel⟩

set_option linter.style.haveILetI false in
theorem the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa : expectedType.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hν hGeom TForm Tensor VRead read Energy Kappa ASD Finite Repr Relation
  have hp : ∀ (F : TForm) (q : P), ASDClosedGraph.selfDualPart E g F q = 0 →
      Kappa F q = Energy F q / (8 * Real.pi ^ 2) :=
    curvature_kappa_pointwise S hν hGeom
  have rows := finite_energy_rows (μ := μ) read Kappa
    (fun F q => ASDClosedGraph.selfDualPart E g F q = 0) hp
  refine ⟨hp, rows.1, rows.2, ?_⟩
  exact weak_curvature_finite_energy S hν hGeom (fun F hF => (rows.1 F hF).2)

end KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
