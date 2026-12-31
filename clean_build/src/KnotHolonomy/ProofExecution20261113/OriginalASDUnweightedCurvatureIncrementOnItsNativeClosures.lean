import KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option maxHeartbeats 22000000
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures

universe u


open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
  KnotHolonomy.ProofExecution20261113 Module

open private slotsMap slotsMap_norm from
  KnotHolonomy.ProofExecution20261113.OriginalASDScalarHigherTraceActsOnTheActualJetSlots
open private maps_core_closure from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualNativeReferenceGradientAndCodifferential

private def fixLeading {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv n).trans ((Equiv.optionCongr σ).trans (finSuccEquiv n).symm)

private def curvatureSwap : ∀ j : ℕ, Equiv.Perm (Fin (CovariantSobolev.tensorRank 2 j))
  | 0 => (Equiv.swap (0 : Fin 2) (1 : Fin 2))
  | j+1 => fixLeading (curvatureSwap j)

private theorem curvatureSwap_pair {E : Type*} (v w : E) :
    (![v,w] : Fin 2 → E) ∘ curvatureSwap 0 = ![w,v] := by
  have h0 : curvatureSwap 0 (0 : Fin 2) = (1 : Fin 2) := by decide
  have h1 : curvatureSwap 0 (1 : Fin 2) = (0 : Fin 2) := by decide
  funext i
  fin_cases i
  · simp [Function.comp_apply,h0]
  · simp [Function.comp_apply,h1]

private def permutationOfCoefficients (r j : ℕ) :
    Equiv.Perm (CovariantSobolev.JetIndex (n := 4) (r := r) 2 j) :=
  Equiv.prodCongr
    ((curvatureSwap j).symm.arrowCongr (Equiv.refl (Fin 4)))
    (Equiv.refl (Fin r))

private def curvatureCoeffSwap (r j : ℕ) :
    CovariantSobolev.JetValue (n := 4) (r := r) 2 j ≃ₗᵢ[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 2 j :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (permutationOfCoefficients r j).symm

private theorem curvatureCoeffSwap_apply (r j : ℕ)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 2 j)
    (idx : CovariantSobolev.JetIndex (n := 4) (r := r) 2 j) :
    curvatureCoeffSwap r j v idx = v (idx.1 ∘ curvatureSwap j,idx.2) := by
  rcases idx with ⟨i,l⟩
  rfl

private def curvatureMeasuredSwap {M : Type*} [MeasurableSpace M] (μ : Measure M) (r k : ℕ) :
    CovariantSobolev.JetL2 (n := 4) (r := r) μ 2 k →L[ℝ]
      CovariantSobolev.JetL2 (n := 4) (r := r) μ 2 k :=
  slotsMap (B := fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4) (r := r) 2 j.val) 2 μ)
    (D := fun j : Fin (k+1) => Lp (CovariantSobolev.JetValue (n := 4) (r := r) 2 j.val) 2 μ)
    (Function.Embedding.refl _) (fun j => (curvatureCoeffSwap r j.val).toLinearIsometry.toContinuousLinearMap.compLpL 2 μ)
    1 zero_le_one (fun j => ((curvatureCoeffSwap r j.val).toLinearIsometry.toContinuousLinearMap.norm_compLpL_le
      (p := 2) (μ := μ)).trans (by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro x
        change ‖curvatureCoeffSwap r j.val x‖ ≤ 1 * ‖x‖
        rw [LinearIsometryEquiv.norm_map, one_mul]))

private theorem curvatureMeasuredSwap_norm {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (r k : ℕ) : ‖curvatureMeasuredSwap μ r k‖ ≤ 1 := by
  unfold curvatureMeasuredSwap
  exact slotsMap_norm _ _ _ _ _

private theorem curvatureMeasuredSwap_read {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (r k : ℕ) (x : CovariantSobolev.JetL2 (n := 4) (r := r) μ 2 k) (j : Fin (k+1)) :
    (fun q => (curvatureMeasuredSwap μ r k x).ofLp j q) =ᵐ[μ]
      fun q => curvatureCoeffSwap r j.val (x.ofLp j q) :=
  (curvatureCoeffSwap r j.val).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL (x.ofLp j)

private theorem native_curvature_swap_on_closure :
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
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;

    let swapTensor (a : Tensor 2) : Tensor 2 :=
      fun q => (a q).domDomCongr (curvatureSwap 0);
    ∀ k : ℕ, ∃ swap : X 2 k →L[ℝ] X 2 k,
      ‖swap‖ ≤ 1 ∧
      (∀ (a : Core 2 k) (x : X 2 k), x.val = coreJet 2 k a →
        ∃ c : Core 2 k, (swap x).val = coreJet 2 k c ∧ c.val.val = swapTensor a.val.val) ∧
      ∀ (x : X 2 k) (a : Tensor 2), Phys 2 k x a → Phys 2 k (swap x) (swapTensor a) := by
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

  intro E J g Aref Dref μ ad Tan _hGeom Tensor Jet Native Core coreJet X hX enc Phys swapTensor k
  let b := ASDDomains.coefficientBasis
  let r := ASDDomains.coefficientDimension
  let Field := CovariantSobolev.VectorField (n := 4) (M := P)
  let W (T : Tensor 2) (j : ℕ) := CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) T j
  let F (T : Tensor 2) := CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) T
  have hIter (T : Tensor 2) :
      ∀ (j : ℕ) (U : Fin (CovariantSobolev.tensorRank 2 j) → Field),
        CovariantSobolev.iteratedCovariantJet ad g Dref.val (swapTensor T) j U =
          CovariantSobolev.iteratedCovariantJet ad g Dref.val T j (U ∘ curvatureSwap j) := by
    intro j
    induction j with
    | zero =>
        intro U
        rfl
    | succ j ih =>
        intro U
        funext q
        let n := CovariantSobolev.tensorRank 2 j
        let tail : Fin n → Field := fun i => U i.succ
        let e := curvatureSwap j
        let H := CovariantSobolev.iteratedCovariantJet ad g Dref.val T j
        let z : Fin (n+1) := 0
        simp only [CovariantSobolev.iteratedCovariantJet, CovariantSobolev.covariantStep, ih]
        apply congrArg (fun c : ASDAdjoint.Fiber E q => Dref.val (H (tail ∘ e)) q (U z q) - c)
        refine Fintype.sum_equiv e.symm _ _ (fun i => ?_)
        change H (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (U z)) ∘ e) q =
          H (Function.update (tail ∘ e) (e.symm i)
            (CovariantSobolev.leviCivitaFormula g ((tail ∘ e) (e.symm i)) (U z))) q
        rw [Function.update_comp_equiv]
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        rfl
  have hJetAt (T : Tensor 2) (j : ℕ) (q : P)
      (v : Fin (CovariantSobolev.tensorRank 2 j) → Tan q) :
      CovariantSobolev.jetAt ad g Dref.val (swapTensor T) j q v =
        CovariantSobolev.jetAt ad g Dref.val T j q (v ∘ curvatureSwap j) :=
    congrFun (hIter T j (fun i => FiberBundle.extend (Model 4) (v i))) q
  have hW (T : Tensor 2) (j : ℕ) (q : P) :
      W (swapTensor T) j q = curvatureCoeffSwap r j (W T j q) := by
    apply PiLp.ext
    intro i
    rw [curvatureCoeffSwap_apply]
    simp only [W,CovariantSobolev.weightedJet,one_mul]
    rw [hJetAt]
    rfl
  have hF (T : Tensor 2) (q : P) :
      F (swapTensor T) q = curvatureCoeffSwap r 0 (F T q) := by
    apply PiLp.ext
    intro i
    rw [curvatureCoeffSwap_apply]
    rfl
  have hSmooth (T : Tensor 2) (hT : CovariantSobolev.SmoothTensor ad T) :
      CovariantSobolev.SmoothTensor ad (swapTensor T) := by
    intro q i
    exact hT q (i ∘ curvatureSwap 0)
  have hOrb (T : Tensor 2) (hT : ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 T) :
      ASDAdjoint.OrbifoldSmoothTensor E S.atlas 2 (swapTensor T) := by
    intro s
    obtain ⟨f,hf,hOff,hDeck⟩ := hT s
    let L := ContinuousMultilinearMap.domDomCongrₗᵢ ℝ (Model 4) ad (curvatureSwap 0)
    refine ⟨fun z => L (f z), L.toLinearIsometry.toContinuousLinearMap.contDiff.comp_contDiffOn hf, ?_, ?_⟩
    · intro z v
      exact hOff z (v ∘ curvatureSwap 0)
    · intro j z hz v
      exact hDeck j z hz (v ∘ curvatureSwap 0)
  let M := curvatureMeasuredSwap μ r k
  have hCore (a : Core 2 k) :
      ∃ c : Core 2 k, M (coreJet 2 k a) = coreJet 2 k c ∧ c.val.val = swapTensor a.val.val := by
    have hr (j : Fin (k+1)) : (fun q => (M (coreJet 2 k a)).ofLp j q) =ᵐ[μ]
        W (swapTensor a.val.val) j.val := by
      filter_upwards [curvatureMeasuredSwap_read μ r k (coreJet 2 k a) j,
        (a.val.property.2 j).coeFn_toLp] with q hM ha
      change (coreJet 2 k a).ofLp j q = W a.val.val j.val q at ha
      rw [hM,ha,hW]
    have hMem (j : Fin (k+1)) : MemLp (W (swapTensor a.val.val) j.val) 2 μ :=
      (memLp_congr_ae (hr j)).mp (Lp.memLp _)
    let c : Core 2 k :=
      ⟨⟨swapTensor a.val.val,hSmooth _ a.val.property.1,hMem⟩,hOrb _ a.property⟩
    refine ⟨c, ?_, rfl⟩
    apply PiLp.ext
    intro j
    exact Lp.ext ((hr j).trans (c.val.property.2 j).coeFn_toLp.symm)
  have hRange (x : X 2 k) : M x.val ∈ X 2 k :=
    maps_core_closure M (coreJet 2 k) (coreJet 2 k) (hX 2 k) (hX 2 k)
      (fun a => let ⟨c,hc,_⟩ := hCore a; ⟨c,hc⟩) x
  let swap : X 2 k →L[ℝ] X 2 k := (M.domRestrict (X 2 k)).codRestrict (X 2 k) hRange
  have hBound : ‖swap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖M x.val‖ ≤ 1 * ‖x.val‖
    exact (M.le_opNorm x.val).trans (mul_le_mul_of_nonneg_right
      (curvatureMeasuredSwap_norm μ r k) (norm_nonneg _))
  refine ⟨swap,hBound,?_,?_⟩
  · intro a x hx
    obtain ⟨c,hc,hVal⟩ := hCore a
    refine ⟨c, ?_, hVal⟩
    change M x.val = coreJet 2 k c
    rw [hx,hc]
  · intro x a ha
    change (fun q => F a q) =ᵐ[μ] fun q => (1 : ℝ) • x.val.ofLp 0 q at ha
    change (fun q => F (swapTensor a) q) =ᵐ[μ] fun q => (1 : ℝ) • (M x.val).ofLp 0 q
    filter_upwards [ha,curvatureMeasuredSwap_read μ r k x.val 0] with q hA hM
    simp only [one_smul] at hA ⊢
    rw [hF,hA,hM]
    rfl

open private core_add core_smul jetMap_add jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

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
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let Jet := fun p k : ℕ => ASDDomains.JetSpace μ p k;
  let Native := fun p k : ℕ => ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref p k;
  let Core := fun p k : ℕ => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let coreJet := fun (p k : ℕ) (a : Core p k) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k a;
  ∀ (X : (p k : ℕ) → Submodule ℝ (Jet p k))
    (hX : ∀ p k, (X p k : Set (Jet p k)) = Native p k),
    let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
      ⟨x.val, by
        change x.val ∈ Native p k
        rw [← hX p k]
        exact x.property⟩;
    let Phys := fun (p k : ℕ) (x : X p k) (a : Tensor p) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) a;
    let m := S.order;
    let A := X 1 (m-1);
    let Y := X 2 (m-2);
    let qForm (a : Tensor 1) (da : (q : P) → (Fin 2 → Tan q) → ASDAdjoint.Fiber E q)
        (q : P) (v w : Tan q) :=
      da q ![v,w] - da q ![w,v] +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w]);
    ∃ (D : A →L[ℝ] Y) (Alt : Y →L[ℝ] Y) (B : A →L[ℝ] A →L[ℝ] Y) (CB : ℝ),
      let inc : A → Y := fun x => Alt (D x) + B x x;
      ‖D‖ ≤ 1 ∧ ‖Alt‖ ≤ 2 ∧ 0 ≤ CB ∧
      (∀ x y : A, ‖B x y‖ ≤ CB * ‖x‖ * ‖y‖) ∧ Continuous inc ∧
      (∀ x y : A, ‖inc x - inc y‖ ≤
        (2 + CB * (‖x‖ + ‖y‖)) * ‖x - y‖) ∧
      (∀ (x y : A) (a b : Tensor 1), Phys 1 (m-1) x a → Phys 1 (m-1) y b →
        ∃ c : Tensor 2, Phys 2 (m-2) (B x y) c ∧
          ∀ᵐ q ∂μ, ∀ v w : Tan q,
            c q ![v,w] = originalAdjointCommutator (E.Fiber q) (a q ![v]) (b q ![w])) ∧
      (∀ (a : Core 1 (m-1)) (x : A), x.val = coreJet 1 (m-1) a →
        ∃ c : Core 2 (m-2), (inc x).val = coreJet 2 (m-2) c ∧
          ∀ (q : P) (v w : Tan q),
            c.val.val q ![v,w] = qForm a.val.val
              (CovariantSobolev.jetAt ad g Dref.val a.val.val 1) q v w) ∧
      ∀ x : A, ∃ (a : Tensor 1) (da c : Tensor 2),
        Phys 1 (m-1) x a ∧ Phys 2 (m-2) (D x) da ∧
        CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis a da ∧
        Phys 2 (m-2) (inc x) c ∧
        (∀ (q : P) (v : Tan q), c q ![v,v] = 0) ∧
        ∀ᵐ q ∂μ, ∀ v w : Tan q, c q ![v,w] = qForm a (fun z directions => da z directions) q v w

theorem the_same_original_unweighted_connection_has_its_bounded_weak_curvature_increment : expectedType.{u} := by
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

  intro E J g Aref Dref μ ad Tan hGeom Tensor Jet Native Core coreJet X hX enc Phys m
  let k := m-2
  have hOrder : m-1 = k+1 := by
    have h := hGeom.order_admissible
    change 4 ≤ m at h
    dsimp only [k]
    omega
  let goalAt (inputOrder : ℕ) : Prop :=
    let A := X 1 inputOrder;
    let Y := X 2 k;
    let qForm (a : Tensor 1) (da : (q : P) → (Fin 2 → Tan q) → ASDAdjoint.Fiber E q)
        (q : P) (v w : Tan q) :=
      da q ![v,w] - da q ![w,v] +
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w]);
    ∃ (D : A →L[ℝ] Y) (Alt : Y →L[ℝ] Y) (B : A →L[ℝ] A →L[ℝ] Y) (CB : ℝ),
      let inc : A → Y := fun x => Alt (D x) + B x x;
      ‖D‖ ≤ 1 ∧ ‖Alt‖ ≤ 2 ∧ 0 ≤ CB ∧
      (∀ x y : A, ‖B x y‖ ≤ CB * ‖x‖ * ‖y‖) ∧ Continuous inc ∧
      (∀ x y : A, ‖inc x - inc y‖ ≤
        (2 + CB * (‖x‖ + ‖y‖)) * ‖x - y‖) ∧
      (∀ (x y : A) (a b : Tensor 1), Phys 1 inputOrder x a → Phys 1 inputOrder y b →
        ∃ c : Tensor 2, Phys 2 k (B x y) c ∧
          ∀ᵐ q ∂μ, ∀ v w : Tan q,
            c q ![v,w] = originalAdjointCommutator (E.Fiber q) (a q ![v]) (b q ![w])) ∧
      (∀ (a : Core 1 inputOrder) (x : A), x.val = coreJet 1 inputOrder a →
        ∃ c : Core 2 k, (inc x).val = coreJet 2 k c ∧
          ∀ (q : P) (v w : Tan q),
            c.val.val q ![v,w] = qForm a.val.val
              (CovariantSobolev.jetAt ad g Dref.val a.val.val 1) q v w) ∧
      ∀ x : A, ∃ (a : Tensor 1) (da c : Tensor 2),
        Phys 1 inputOrder x a ∧ Phys 2 k (D x) da ∧
        CovariantWeakSobolev.WeakCovariantDerivative ad g Dref.val ASDDomains.coefficientBasis a da ∧
        Phys 2 k (inc x) c ∧
        (∀ (q : P) (v : Tan q), c q ![v,v] = 0) ∧
        ∀ᵐ q ∂μ, ∀ v w : Tan q, c q ![v,w] = qForm a (fun z directions => da z directions) q v w
  change goalAt (m-1)
  rw [hOrder]
  dsimp only [goalAt]
  let A := X 1 (k+1)
  let Y := X 2 k
  obtain ⟨DG, _, hDG, _, hDGCore, _, hDGRead, _, _⟩ :=
    OriginalASDActualNativeReferenceGradientAndCodifferential.the_same_original_reference_first_derivatives_extend_and_compose_on_the_high_native_domain
      S hGeom X hX
  let D : A →L[ℝ] Y := DG 1 k
  obtain ⟨swap, hSwap, hSwapCore, hSwapPhys⟩ := native_curvature_swap_on_closure S hGeom X hX k
  obtain ⟨B₀, block, blockAppend, hBCore, hBPhys⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedBracketClosesOnItsActualNativeJetSpaces.the_same_original_unweighted_bracket_has_its_core_and_physical_values
      S hGeom X hX 1 1 (k+1) (k+1) k (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  let B : A →L[ℝ] A →L[ℝ] Y := B₀
  let Alt : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - swap
  let CB : ℝ := sInf { C : ℝ | 0 ≤ C ∧ ∀ x : A, ‖B x‖ ≤ C * ‖x‖ }
  let inc : A → Y := fun x => Alt (D x) + B x x
  let swapTensor (a : Tensor 2) : Tensor 2 :=
    fun q => (a q).domDomCongr (curvatureSwap 0)
  have blockRead (a b : Tensor 1) (q : P) (v w : Tan q) :
      block a b q ![v,w] =
        originalAdjointCommutator (E.Fiber q) (a q ![v]) (b q ![w]) := by
    have hAppend : Fin.append (![v] : Fin 1 → Tan q) (![w] : Fin 1 → Tan q) = ![v,w] := by
      funext i
      fin_cases i <;> rfl
    rw [← hAppend]
    exact blockAppend a b q ![v] ![w]
  have swappedRead (da : Tensor 2) (q : P) (v w : Tan q) :
      swapTensor da q ![v,w] = da q ![w,v] := by
    change da q (![v,w] ∘ curvatureSwap 0) = _
    rw [curvatureSwap_pair]
  have hD : ‖D‖ ≤ 1 := hDG 1 k
  have hAlt : ‖Alt‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    change ‖z - swap z‖ ≤ 2 * ‖z‖
    have hz : ‖swap z‖ ≤ ‖z‖ := calc
      _ ≤ ‖swap‖ * ‖z‖ := swap.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hSwap (norm_nonneg z)
      _ = _ := one_mul _
    calc
      _ ≤ ‖z‖ + ‖swap z‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + ‖z‖ := add_le_add le_rfl hz
      _ = _ := (two_mul _).symm
  have hB (x y : A) : ‖B x y‖ ≤ CB * ‖x‖ * ‖y‖ := B.le_opNorm₂ x y
  have hLinear (z : A) : ‖Alt (D z)‖ ≤ 2 * ‖z‖ := calc
    _ ≤ ‖Alt‖ * ‖D z‖ := Alt.le_opNorm _
    _ ≤ 2 * (‖D‖ * ‖z‖) :=
      mul_le_mul hAlt (D.le_opNorm _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (1 * ‖z‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) (by norm_num)
    _ = _ := by rw [one_mul]
  have hCont : Continuous inc :=
    (Alt.continuous.comp D.continuous).add (B.continuous.clm_apply continuous_id)
  have hLipschitz (x y : A) : ‖inc x - inc y‖ ≤
      (2 + CB * (‖x‖ + ‖y‖)) * ‖x - y‖ := by
    have hdiff : inc x - inc y = (Alt (D (x-y)) + B x (x-y)) + B (x-y) y := by
      change (Alt (D x) + B x x) - (Alt (D y) + B y y) = _
      simp only [map_sub, sub_apply]
      abel
    rw [hdiff]
    calc
      _ ≤ ‖Alt (D (x-y)) + B x (x-y)‖ + ‖B (x-y) y‖ := norm_add_le _ _
      _ ≤ (‖Alt (D (x-y))‖ + ‖B x (x-y)‖) + ‖B (x-y) y‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (2 * ‖x-y‖ + CB * ‖x‖ * ‖x-y‖) + CB * ‖x-y‖ * ‖y‖ :=
        add_le_add (add_le_add (hLinear _) (hB _ _)) (hB _ _)
      _ = _ := by ring
  have hPhysLinear (x y : Y) (a b : Tensor 2) (s : ℝ) :
      Phys 2 k x a → Phys 2 k y b → Phys 2 k (x+s•y) (a+s•b) := by
    let F (q : P) := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
      ad g q ASDDomains.coefficientBasis (p := 2)
    have hW (a' : Tensor 2) (q : P) :
        CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis (fun _ => 1) a' q =
          F q (a' q) := by
      apply PiLp.ext
      intro i
      simp [F, CovariantWeakSobolev.weightedTensor, CFCMetricReadout.originalTensorReadout_full_value]
    have hPhys (z : Y) (d : Tensor 2) :
        Phys 2 k z d ↔ (fun q => F q (d q)) =ᵐ[μ] (fun q => z.val.ofLp 0 q) := by
      change (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) d q) =ᵐ[μ] (fun q => (1 : ℝ) • z.val.ofLp 0 q) ↔ _
      simp only [hW, one_smul]
      rfl
    intro ha hb
    rw [hPhys] at ha hb ⊢
    filter_upwards [ha, hb, Lp.coeFn_add (x.val.ofLp 0) (s • y.val.ofLp 0),
      Lp.coeFn_smul s (y.val.ofLp 0)] with q hqa hqb hsum hsmul
    change F q (a q + s • b q) = ((x.val.ofLp 0) + s • y.val.ofLp 0) q
    rw [hsum, Pi.add_apply, hsmul, Pi.smul_apply, map_add, map_smul, hqa, hqb]
  have hCB : 0 ≤ CB := by
    dsimp only [CB]
    exact Real.sInf_nonneg fun _ ↦ And.left
  refine ⟨D, Alt, B, CB, hD, hAlt, hCB, hB, hCont, hLipschitz, ?_, ?_, ?_⟩
  · intro x y a b ha hb
    refine ⟨block a b, hBPhys x y a b ha hb, Filter.Eventually.of_forall ?_⟩
    exact blockRead a b
  · intro a x hx
    obtain ⟨dc, hDCval, hDCJet⟩ := hDGCore 1 k a x hx
    obtain ⟨sc, hSCJet, hSCval⟩ := hSwapCore dc (D x) hDCJet
    obtain ⟨bc, hBCJet, hBCval⟩ := hBCore a a x x hx hx
    let addCore := core_add E J S.atlas g μ Aref Dref 2 k
    let negCore := core_smul E J S.atlas g μ Aref Dref 2 k (-1)
    let c := addCore (addCore dc (negCore sc)) bc
    refine ⟨c, ?_, ?_⟩
    · change (D x).val - (swap (D x)).val + (B x x).val =
        coreJet 2 k (core_add E J S.atlas g μ Aref Dref 2 k
          (core_add E J S.atlas g μ Aref Dref 2 k dc
            (core_smul E J S.atlas g μ Aref Dref 2 k (-1) sc)) bc)
      change _ = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 k _
      rw [jetMap_add, jetMap_add, jetMap_smul]
      change (D x).val - (swap (D x)).val + (B x x).val =
        coreJet 2 k dc + (-1 : ℝ) • coreJet 2 k sc + coreJet 2 k bc
      have hDJet : (D x).val = coreJet 2 k dc := hDCJet
      have hSJet : (swap (D x)).val = coreJet 2 k sc := hSCJet
      have hBJet : (B x x).val = coreJet 2 k bc := hBCJet
      rw [← hDJet, ← hSJet, ← hBJet, neg_one_smul, sub_eq_add_neg]
    · intro q v w
      change dc.val.val q ![v,w] + (-1 : ℝ) • sc.val.val q ![v,w] + bc.val.val q ![v,w] = _
      rw [neg_one_smul, ← sub_eq_add_neg]
      change sc.val.val = swapTensor dc.val.val at hSCval
      change bc.val.val = block a.val.val a.val.val at hBCval
      rw [hSCval, hBCval, swappedRead, blockRead, hDCval]
      have hRead := AdjointFirstCovariantTensor.firstTensor_full_value E J g Dref.val
        a.val.val a.val.property.1 q
      exact congrArg (fun (f : (Fin 2 → Tan q) → ASDAdjoint.Fiber E q) =>
        f ![v,w] - f ![w,v] + originalAdjointCommutator (E.Fiber q)
          (a.val.val q ![v]) (a.val.val q ![w])) hRead
  · intro x
    obtain ⟨T, hSlots, _, hAll⟩ :=
      OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness.the_same_original_closed_adjoint_jets_are_actual_weak_jets
        S hGeom 1 (k+1) (enc 1 (k+1) x)
    let a : Tensor 1 := T.val 0
    let da : Tensor 2 := T.val ((0 : Fin (k+1)).succ)
    have ha : Phys 1 (k+1) x a := by
      simpa only [one_smul] using hAll (fun _ => 1)
    have hda : Phys 2 k (D x) da := by
      change (fun q => CovariantWeakSobolev.weightedTensor ad g ASDDomains.coefficientBasis
        (fun _ => 1) da q) =ᵐ[μ] (fun q => (1 : ℝ) • (D x).val.ofLp 0 q)
      simp only [one_smul]
      filter_upwards [hDGRead 1 k x (0 : Fin (k+1))] with q hq
      apply PiLp.ext
      intro i
      have hi := hq i
      change (D x).val.ofLp 0 q i = x.val.ofLp ((0 : Fin (k+1)).succ) q i at hi
      exact (congrArg (fun z => z i) (hSlots ((0 : Fin (k+1)).succ) q)).trans hi.symm
    have hWeak : CovariantWeakSobolev.WeakCovariantDerivative
        ad g Dref.val ASDDomains.coefficientBasis a da :=
      T.property.2.1 (0 : Fin (k+1))
    have hAltPhys : Phys 2 k (Alt (D x)) (da - swapTensor da) := by
      have h := hPhysLinear (D x) (swap (D x)) da (swapTensor da) (-1) hda
        (hSwapPhys (D x) da hda)
      have hTensor : da + (-1 : ℝ) • swapTensor da = da - swapTensor da := by
        funext q
        apply ContinuousMultilinearMap.ext
        intro v
        change da q v + (-1 : ℝ) • swapTensor da q v = da q v - swapTensor da q v
        rw [neg_one_smul, sub_eq_add_neg]
      rw [hTensor] at h
      simpa only [neg_one_smul, ← sub_eq_add_neg, Alt, sub_apply,
        ContinuousLinearMap.id_apply] using h
    let c : Tensor 2 := da - swapTensor da + block a a
    have hc : Phys 2 k (inc x) c := by
      simpa only [one_smul, inc, c] using hPhysLinear (Alt (D x)) (B x x)
        (da - swapTensor da) (block a a) 1 hAltPhys (hBPhys x x a a ha ha)
    have hcRead (q : P) (v w : Tan q) : c q ![v,w] =
        da q ![v,w] - da q ![w,v] +
          originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![w]) := by
      change da q ![v,w] - swapTensor da q ![v,w] + block a a q ![v,w] = _
      rw [swappedRead, blockRead]
    refine ⟨a, da, c, ha, hda, hWeak, hc, ?_, Filter.Eventually.of_forall hcRead⟩
    intro q v
    rw [hcRead, sub_self, zero_add]
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    change ASDAdjoint.AdjointFiber.toEnd _
      (originalAdjointCommutator (E.Fiber q) (a q ![v]) (a q ![v])) z = 0
    rw [original_adjoint_commutator_toEnd_apply, sub_self]

end KnotHolonomy.ProofExecution20261113.OriginalASDUnweightedCurvatureIncrementOnItsNativeClosures
