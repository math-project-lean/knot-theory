import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarHessianDifferenceIsTheExactFourBracketTensors
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceHasItsActualLocalStripEnergy

universe u

private theorem l2_norm_squared {P F : Type*} [MeasurableSpace P] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {μ : Measure P} (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ q : P, ‖f q‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Restriction of the same actual vector of L² slots decreases its squared energy. -/
private theorem restricted_jet_energy_le {P I : Type*} [MeasurableSpace P] [Fintype I]
    {F : I → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    {μ : Measure P} (z : PiLp 2 (fun i => Lp (F i) 2 μ)) (U : Set P) :
    (∑ i : I, ∫ q in U, ‖z.ofLp i q‖ ^ 2 ∂μ) ≤ ‖z‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [l2_norm_squared]
  exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (z.ofLp i))).mp
    (Lp.memLp (z.ofLp i))) (Eventually.of_forall fun q => sq_nonneg ‖z.ofLp i q‖)

private theorem scalar_slot_agreement {P V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure P} {U : Set P}
    {f g : Lp V 2 μ} (h : (fun q : P => f q) =ᵐ[μ.restrict U] fun q => g q) (c : ℝ) :
    (fun q : P => (c • f) q) =ᵐ[μ.restrict U] fun q => (c • g) q := by
  filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_smul c f),
    ae_mono Measure.restrict_le_self (Lp.coeFn_smul c g), h] with q hf hg hq
  exact hf.trans ((congrArg (fun a : V => c • a) hq).trans hg.symm)

/-- One local squared bound, together with the whole-space bound, controls both Cartan terms. -/
private theorem quadratic_column_energy {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) (Q : X →L[ℝ] X →L[ℝ] Y) (x : X) {C M bound energy : ℝ}
    (hC : 0 < C) (hM : 0 < M) (hbound : 0 ≤ bound)
    (hL : ‖L x‖ ≤ C * ‖x‖) (hQ : ‖Q x x‖ ≤ C * ‖x‖ * ‖x‖)
    (hLocal : ‖x‖ ^ 2 ≤ M ^ 2 * energy) (hWhole : energy ≤ bound ^ 2) (c : ℝ) :
    ‖c • (L x + Q x x)‖ ^ 2 ≤ (C ^ 2 * M ^ 2 * (1 + M * bound) ^ 2) * c ^ 2 * energy := by
  have hNorm : ‖x‖ ≤ M * bound := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le hbound)).mp
    rw [mul_pow]
    exact hLocal.trans (mul_le_mul_of_nonneg_left hWhole (sq_nonneg _))
  have hColumn : ‖L x + Q x x‖ ≤ (C * (1 + M * bound)) * ‖x‖ := by
    calc
      _ ≤ ‖L x‖ + ‖Q x x‖ := norm_add_le _ _
      _ ≤ C * ‖x‖ + C * ‖x‖ * ‖x‖ := add_le_add hL hQ
      _ = (C * ‖x‖) * (1 + ‖x‖) := by ring
      _ ≤ (C * ‖x‖) * (1 + M * bound) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hNorm) (mul_nonneg hC.le (norm_nonneg _))
      _ = _ := by ring
  have hSquare : ‖L x + Q x x‖ ^ 2 ≤ (C ^ 2 * M ^ 2 * (1 + M * bound) ^ 2) * energy := by
    calc
      _ ≤ ((C * (1 + M * bound)) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hColumn 2
      _ = (C * (1 + M * bound)) ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
      _ ≤ (C * (1 + M * bound)) ^ 2 * (M ^ 2 * energy) :=
        mul_le_mul_of_nonneg_left hLocal (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = c ^ 2 * ‖L x + Q x x‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    _ ≤ c ^ 2 * ((C ^ 2 * M ^ 2 * (1 + M * bound) ^ 2) * energy) :=
      mul_le_mul_of_nonneg_left hSquare (sq_nonneg _)
    _ = _ := by ring

set_option linter.style.haveILetI false in
/-- The same perturbing connection germ gives the same scalar native Hessian at each plateau point. -/
private theorem scalar_native_delta_eqOn :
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
  let ad := ASDAdjoint.AdjointModel;
  let Tensor := ASDAdjoint.CovariantTensor E;
  ∀ (a a' : Tensor 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a))
    (DA' : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref a'))
    (T : Tensor 0), CovariantSobolev.SmoothTensor ad T →
    ∀ U : Set P, IsOpen U → (∀ q ∈ U, a q = a' q) →
      ∀ q ∈ U,
        scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref a) DA T q =
        scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref a') DA' T q := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad Tensor a a' DA DA' T hT U hU hSame q hq
  have hHessian (x y : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g DA.val T 2 q ![x,y] =
      CovariantSobolev.jetAt ad g DA'.val T 2 q ![x,y] := by
    obtain ⟨V, hV, hv⟩ := original_global_smooth_vector_field_with_value q x
    obtain ⟨W, hW, hw⟩ := original_global_smooth_vector_field_with_value q y
    let bracketSection (a : Tensor 1) : ASDAdjoint.Section E := fun z =>
      originalAdjointCommutator (E.Fiber z) (a z (fun _ => W z)) (T z 0)
    have hSec : ASDAdjoint.SmoothSection E J (bracketSection a) :=
      original_actual_perturbation_commutator_section_smooth_from_same_connections
        E J g Aref Dref a DA T hT W hW
    have hSec' : ASDAdjoint.SmoothSection E J (bracketSection a') :=
      original_actual_perturbation_commutator_section_smooth_from_same_connections
        E J g Aref Dref a' DA' T hT W hW
    have hGerm : ∀ᶠ z in 𝓝 q, bracketSection a z = bracketSection a' z := by
      filter_upwards [hU.mem_nhds hq] with z hz
      change originalAdjointCommutator (E.Fiber z) (a z (fun _ => W z)) (T z 0) =
        originalAdjointCommutator (E.Fiber z) (a' z (fun _ => W z)) (T z 0)
      rw [hSame z hz]
    have hDer := Dref.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hSec.contMDiffAt.mdifferentiableAt (by simp)) (hSec'.contMDiffAt.mdifferentiableAt (by simp))
      (Filter.univ_mem : Set.univ ∈ 𝓝 q) hGerm
    have hA := original_actual_scalar_second_native_jet_connection_difference_value
      E J g Aref Dref a DA T hT V W hV hW q
    have hA' := original_actual_scalar_second_native_jet_connection_difference_value
      E J g Aref Dref a' DA' T hT V W hV hW q
    have hRight :
        CovariantSobolev.jetAt ad g DA.val T 2 q ![V q,W q] -
          CovariantSobolev.jetAt ad g Dref.val T 2 q ![V q,W q] =
        CovariantSobolev.jetAt ad g DA'.val T 2 q ![V q,W q] -
          CovariantSobolev.jetAt ad g Dref.val T 2 q ![V q,W q] := by
      rw [hA, hA']
      change Dref.val (bracketSection a) q (V q) + _ + _ - _ =
        Dref.val (bracketSection a') q (V q) + _ + _ - _
      rw [hDer, hSame q hq]
    let ref := CovariantSobolev.jetAt ad g Dref.val T 2 q ![V q,W q]
    have h := congrArg (fun t : ASDAdjoint.Fiber E q => t + ref) hRight
    change (CovariantSobolev.jetAt ad g DA.val T 2 q ![V q,W q] - ref) + ref =
      (CovariantSobolev.jetAt ad g DA'.val T 2 q ![V q,W q] - ref) + ref at h
    simpa only [sub_add_cancel, hv, hw] using h
  apply ContinuousMultilinearMap.ext
  intro d
  let t (i : Fin 4) : TangentSpace (𝓡 4) q := CovariantSobolev.tangentFrame (n := 4) q i
  change (-(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
    CovariantSobolev.jetAt ad g DA.val T 2 q ![t i,t j])) =
    -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g q)⁻¹ i j •
      CovariantSobolev.jetAt ad g DA'.val T 2 q ![t i,t j])
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg ((CovariantSobolev.metricGram g q)⁻¹ i j • ·) (hHessian (t i) (t j)))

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
  let Tan := TangentSpace (𝓡 4) (M := P);
  let TanMap := Model 4 →L[ℝ] Model 4;
  S.GeometryConditions →
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  ∀ reducible : Bool → Prop,
    KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible →
    ∀ region : Bool → Set P,
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    let E := S.bundle;
    let J := S.adjoint;
    let g := S.metricData.metric;
    let Aref := S.reference.val.val;
    let Dref := S.nativeAdjoint;
    let μ := S.measure;
    let Tensor := ASDAdjoint.CovariantTensor E;
    let Jets := fun p k : ℕ => ASDDomains.JetSpace μ p k;
    let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
    let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
    let jet := fun (p k : ℕ) (a : Core p k) =>
      ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
    let ad := ASDAdjoint.AdjointModel;
    let b := ASDDomains.coefficientBasis;
    let coeff := fun (p : ℕ) (a : Tensor p) (j : ℕ) =>
      CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) a j;
    let s := S.order;
    ∀ (hs : 4 ≤ s),
    let h := s-1;
    let weighted := fun (a : Tensor 1) (q : P) => S.weight q • a q;
    let deltaCartan := fun (cR : Tensor 0) (a : Tensor 1)
        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref (weighted a))) (q : P) =>
      (S.weight q)⁻¹ •
        (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref (weighted a)) DA cR q -
          scalarNativeDeltaCore E J g Aref Dref cR q);
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
    ∀ (cR : Tensor 0), CovariantSobolev.SmoothTensor ad cR →
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 cR →
      (∀ j : ℕ, MemLp (coeff 0 cR j) ∞ μ) →
      ∀ (q₀ : P) (XA : Submodule ℝ (Jets 1 s)) (Y : Submodule ℝ (Jets 0 h)),
        ∀ (hXA : (XA : Set (Jets 1 s)) = Native 1 s)
          (hY : (Y : Set (Jets 0 h)) = Native 0 h),
        let SobA := ASDDomains.Sobolev E J S.atlas g μ Aref Dref 1 s;
        let asSob := fun (a : XA) => (⟨a.val, by
          change a.val ∈ Native 1 s
          rw [← hXA]
          exact a.property⟩ : SobA);
        ∀ (aH : XA) (aNorm : Tensor 1),
          CovariantSobolev.SmoothTensor ad aNorm →
          ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s (fun _ => 1) (asSob aH) aNorm →
          ∀ (eModel : ASDAdjoint.ModelIdentification)
            (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref (weighted aNorm))),
          ∀ (X : Submodule ℝ (Jets 0 (s+1))) (Ghigh : WithLp 2 (X × ℝ) →L[ℝ] Y)
            (Gref : ℝ →L[ℝ] Y),
          (X : Set (Jets 0 (s+1))) = Native 0 (s+1) →
          let highDiff := ContinuousLinearMap.toSpanSingleton ℝ (Ghigh (WithLp.toLp 2 ((0 : X),1))) - Gref;
          ((fun q : P => (highDiff 1).val.ofLp 0 q) =ᵐ[μ]
            fun q => coeff 0 (deltaCartan cR aNorm DA) 0 q) →
          ∀ (small big : Bool → ℕ → Set P) (η : Bool → ℕ → P → ℝ)
            (Cut : Bool → ℕ → XA →L[ℝ] XA) (M : ℝ),
            0 < M →
            (∀ e m, IsOpen (small e m) ∧ MeasurableSet (big e m) ∧ small e m ⊆ big e m) →
            (∀ e m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (η e m) ∧ ∀ q ∈ small e m, η e m q = 1) →
            (∀ e m, (fun q : P => (Cut e m aH).val.ofLp 0 q) =ᵐ[μ]
              fun q => η e m q • aH.val.ofLp 0 q) →
            (∀ e m, ‖Cut e m aH‖ ^ 2 ≤ M ^ 2 *
              (∑ j : Fin (s+1), ∫ q in big e m, ‖aH.val.ofLp j q‖ ^ 2 ∂μ)) →
            ∃ (P₁ : XA →L[ℝ] Y) (P₂ : XA →L[ℝ] XA →L[ℝ] Y) (D : ℝ),
              0 < D ∧
              ∀ (c : ℝ) (e : Bool) (m : ℕ),
                let localA := Cut e m aH;
                let localDiff := c • (P₁ localA + P₂ localA localA);
                (∀ j : Fin (h+1),
                  (fun q : P => (highDiff c).val.ofLp j q) =ᵐ[μ.restrict (small e m)]
                    fun q => localDiff.val.ofLp j q) ∧
                (∑ j : Fin (h+1), ∫ q in small e m, ‖(highDiff c).val.ofLp j q‖ ^ 2 ∂μ) ≤
                  D * c ^ 2 * (∑ j : Fin (s+1), ∫ q in big e m, ‖aH.val.ofLp j q‖ ^ 2 ∂μ)

set_option linter.style.haveILetI false in
theorem the_same_actual_cartan_difference_has_its_local_native_slot_energy :
    expectedType.{u} := by
  classical
  intro K disk ν omega S G P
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
  intro Tan TanMap hGeom hFrame reducible hWeight region hRegionOpen hRegion
    E J g Aref Dref μ Tensor Jets Native Core jet ad b coeff s hs h weighted deltaCartan
    hw hwPos cR hcR hcROrb hcInf q₀ XA Y hXA hY SobA asSob
    aH aNorm haNorm hAReal eModel DA X Ghigh Gref _hX highDiff hHighZero
    small big η Cut M hM hSets hCutSmooth hCutZero hCutEnergy
  obtain ⟨C, P₁, P₂, hC, hBound, _, hColumn⟩ :=
    OriginalASDBoundedCartanArgumentHasItsActualHigherConnectionColumn.the_literal_bounded_cartan_argument_gives_the_higher_native_connection_difference_column
      S hGeom hFrame reducible hWeight region hRegionOpen hRegion hs cR hcR hcROrb hcInf q₀ XA Y hXA hY
  obtain ⟨hAllSlots, _⟩ :=
    OriginalASDNativeCovariantJetSupportIsDeterminedByItsZeroRead.native_covariant_jets_agree_on_each_open_set_where_their_actual_zero_reads_agree
      S hGeom h Y hY
  let D : ℝ := C ^ 2 * M ^ 2 * (1 + M * ‖aH‖) ^ 2
  have hD : 0 < D := by
    dsimp only [D]
    positivity
  refine ⟨P₁, P₂, D, hD, ?_⟩
  intro c e m localA localDiff
  obtain ⟨hSmall, _hBigMeas, _hSubset⟩ := hSets e m
  obtain ⟨hEta, hEtaEq⟩ := hCutSmooth e m
  let localNorm : Tensor 1 := fun q => η e m q • aNorm q
  have hLocalSmooth : CovariantSobolev.SmoothTensor ad localNorm :=
    original_smooth_scalar_mul_tensor E J (η e m) hEta 1 aNorm haNorm
  let readAt (q : P) :=
    CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 1) ad g q b
  have hPhysicalCoeff (T : Tensor 1) (q : P) :
      CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T q = readAt q (T q) := by
    apply PiLp.ext
    intro i
    simp only [CovariantWeakSobolev.weightedTensor, WithLp.ofLp_toLp, one_mul,
      readAt, CFCMetricReadout.originalTensorReadout_full_value]
  have hBaseZero : (fun q : P => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aNorm q) =ᵐ[μ]
      fun q => aH.val.ofLp 0 q := by
    change (fun q : P => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aNorm q) =ᵐ[μ]
      (fun q => (1 : ℝ) • aH.val.ofLp 0 q) at hAReal
    simpa only [one_smul] using hAReal
  have hLocalReal : ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 1 s (fun _ => 1)
      (asSob localA) localNorm := by
    change (fun q : P => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) localNorm q) =ᵐ[μ]
      (fun q => (1 : ℝ) • localA.val.ofLp 0 q)
    filter_upwards [hBaseZero, hCutZero e m] with q hBase hCut
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) aNorm q = aH.val.ofLp 0 q at hBase
    change localA.val.ofLp 0 q = η e m q • aH.val.ofLp 0 q at hCut
    change CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) localNorm q = (1 : ℝ) • localA.val.ofLp 0 q
    rw [one_smul]
    have hBaseRead : readAt q (aNorm q) = aH.val.ofLp 0 q := Eq.trans (hPhysicalCoeff aNorm q).symm hBase
    let Coord := EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension)
    have hLinear : readAt q (localNorm q) = η e m q • readAt q (aNorm q) :=
      (readAt q).map_smul (η e m q) (aNorm q)
    have hScaled : η e m q • readAt q (aNorm q) = η e m q • aH.val.ofLp 0 q :=
      congrArg (fun v : Coord => η e m q • v) hBaseRead
    exact (hPhysicalCoeff localNorm q).trans (hLinear.trans (hScaled.trans hCut.symm))
  have hLocalRead : ∀ i : Fin 2, let slot : Fin (s+1) := ⟨i.val, by omega⟩;
      (fun q : P => localA.val.ofLp slot q) =ᵐ[μ] coeff 1 localNorm i.val := by
    intro i slot
    have hz := (OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets.same_smooth_normalized_physical_value_has_all_its_actual_closure_jets
      S hGeom 1 s (fun _ => (1 : ℝ)) contMDiff_const (fun _ => zero_lt_one)
      (asSob localA) localNorm hLocalSmooth hLocalReal slot).1
    change (fun q : P => localA.val.ofLp slot q) =ᵐ[μ] coeff 1 (fun q : P => (1 : ℝ)⁻¹ • localNorm q) i.val at hz
    simpa only [inv_one, one_smul] using hz
  have hWeightedSmooth : CovariantSobolev.SmoothTensor ad (weighted localNorm) :=
    original_smooth_scalar_mul_tensor E J S.weight hw 1 localNorm hLocalSmooth
  obtain ⟨_, _, ⟨Dloc⟩⟩ :=
    OriginalASDSmoothAdjointAdditionHasTheActualInducedConnection.the_actual_smooth_adjoint_one_form_gives_the_original_su2_and_native_adjoint_connections
      S (weighted localNorm) hWeightedSmooth
  let F : Y := P₁ localA + P₂ localA localA
  have hFZero : (fun q : P => F.val.ofLp 0 q) =ᵐ[μ] coeff 0 (deltaCartan cR localNorm Dloc) 0 :=
    hColumn eModel localA localNorm hLocalSmooth hLocalRead Dloc
  have hSamePerturbation : ∀ q ∈ small e m, weighted aNorm q = weighted localNorm q := by
    intro q hq
    change S.weight q • aNorm q = S.weight q • (η e m q • aNorm q)
    rw [hEtaEq q hq, one_smul]
  have hSameDelta := scalar_native_delta_eqOn S (weighted aNorm) (weighted localNorm)
    DA Dloc cR hcR (small e m) hSmall hSamePerturbation
  have hSameDifference : ∀ q ∈ small e m, deltaCartan cR aNorm DA q = deltaCartan cR localNorm Dloc q := by
    intro q hq
    exact congrArg (fun t : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Tan q) (ASDAdjoint.Fiber E q) =>
      (S.weight q)⁻¹ • (t - scalarNativeDeltaCore E J g Aref Dref cR q)) (hSameDelta q hq)
  have hSameCoeff (q : P) (hq : q ∈ small e m) :
      coeff 0 (deltaCartan cR aNorm DA) 0 q = coeff 0 (deltaCartan cR localNorm Dloc) 0 q := by
    apply PiLp.ext
    intro i
    simp only [coeff, CovariantSobolev.weightedJet, WithLp.ofLp_toLp,
      CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet, one_mul]
    rw [hSameDifference q hq]
  have hSameZero : (fun q : P => (highDiff 1).val.ofLp 0 q) =ᵐ[μ.restrict (small e m)]
      (fun q => F.val.ofLp 0 q) := by
    filter_upwards [ae_mono Measure.restrict_le_self hHighZero,
      ae_mono Measure.restrict_le_self hFZero, ae_restrict_mem hSmall.measurableSet] with q h1 h2 hq
    exact h1.trans ((hSameCoeff q hq).trans h2.symm)
  have hUnitSlots := hAllSlots (small e m) hSmall (highDiff 1) F hSameZero
  have hScale : highDiff c = c • highDiff 1 := by
    simpa only [smul_eq_mul, mul_one] using highDiff.map_smul c (1 : ℝ)
  have hSlots (i : Fin (h+1)) :
      (fun q : P => (highDiff c).val.ofLp i q) =ᵐ[μ.restrict (small e m)] fun q => localDiff.val.ofLp i q := by
    rw [hScale]
    exact scalar_slot_agreement (hUnitSlots i) c
  refine ⟨hSlots, ?_⟩
  let energy : ℝ := ∑ i : Fin (s+1), ∫ q in big e m, ‖aH.val.ofLp i q‖ ^ 2 ∂μ
  have hWhole : energy ≤ ‖aH‖ ^ 2 := restricted_jet_energy_le aH.val (big e m)
  have hLocalBound : ‖localDiff‖ ^ 2 ≤ D * c ^ 2 * energy :=
    quadratic_column_energy P₁ P₂ localA hC hM (norm_nonneg aH) (hBound localA localA).1
      (hBound localA localA).2 (hCutEnergy e m) hWhole c
  calc
    _ = ∑ i : Fin (h+1), ∫ q in small e m, ‖localDiff.val.ofLp i q‖ ^ 2 ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_congr_ae ((hSlots i).mono fun q hq => congrArg (fun a => ‖a‖ ^ 2) hq)
    _ ≤ ‖localDiff‖ ^ 2 := restricted_jet_energy_le localDiff.val (small e m)
    _ ≤ _ := hLocalBound


end KnotHolonomy.ProofExecution20261113.OriginalASDSameHigherCartanDifferenceHasItsActualLocalStripEnergy
