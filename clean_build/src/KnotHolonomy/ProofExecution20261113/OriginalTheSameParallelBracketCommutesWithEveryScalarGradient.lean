import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
import KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
import KnotHolonomy.ProofExecution20261113.OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002HigherNativeHodgeCompletion
open private Z V bracketSlot bracketSlot_apply from
  KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracket
open scoped _root_.Topology ContDiff Manifold BigOperators InnerProductSpace ENNReal NNReal Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open OriginalFirstNativeSplitAndProductSupplyTheFourBracketSteps
open KnotHolonomy.ProofExecution20261113.OriginalEveryNativeOrderCarriesTheSameParallelBracketIndependent
open private first_connection smooth_smul_fun from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighGaugePhysicalDiagonalTrace
open private smooth_add smooth_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradient

universe u

private theorem axis_first_zero :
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
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  S.GeometryConditions →
  let Tensor := ASDAdjoint.CovariantTensor E;
  let First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j) (β : Tensor 1),
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun y => j y 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
    (∀ (q : P) (v : Fin 1 → Tan q), First 0 j hj q v = 0) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Dref ad Tan _hGeom Tensor First
    j hj β hβ hAct
  have hzero (q : P) (v : Tan q) : Dref.val (fun y => j y 0) q v = 0 := by
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
    let L := originalAdjointCommutatorLinear (E.Fiber q) (j q 0)
    have he : Dref.val (fun y => j y 0) q v = L (β q ![v]) := by
      apply Subtype.ext
      change op (Dref.val (fun y => j y 0) q v) = op (L (β q ![v]))
      apply ContinuousLinearMap.ext
      intro s
      exact hAct q v s
    obtain ⟨r,hr⟩ := hβ q ![v]
    have hh : L (j q 0) = 0 := by
      apply Subtype.ext
      change (op (j q 0)).comp (op (j q 0)) - (op (j q 0)).comp (op (j q 0)) = 0
      exact sub_self _
    rw [he,hr,map_smul,hh,smul_zero]
  intro q v
  let Y : Fin 1 → CovariantSobolev.VectorField (n := 4) (M := P) :=
    fun i => FiberBundle.extend (Model 4) (v i)
  have hY (i : Fin 1) :
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun y => (⟨y,Y i y⟩ : TangentBundle (𝓡 4) P)) q :=
    FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) (v i)
  have hStep := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g
    Dref.val j hj q Y hY
  have hYv : (fun i => Y i q) = v := funext fun i => FiberBundle.extend_apply_self (Model 4) (v i)
  rw [hYv] at hStep
  change AdjointFirstCovariantTensor.firstTensor E J g Dref.val j hj q v = 0
  rw [← hStep]
  simp only [CovariantSobolev.covariantStep,Finset.univ_eq_empty,Finset.sum_empty,sub_zero]
  have he : (fun y => j y (fun i : Fin 0 => Y i.succ y)) = (fun y => j y 0) :=
    funext fun y => congrArg (j y) (Subsingleton.elim _ _)
  rw [he]
  exact hzero q _

theorem parallel_d :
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let _First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j) (β : Tensor 1),
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun y => j y 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β))
    (χ : P → ℝ),
  let cR : Tensor 0 := fun q => χ q • j q;
  let firstA := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ContMDiff (𝓡 4) 𝓘(ℝ) ∞ S.weight → (∀ q : P, S.weight q ≠ 0) →
  CovariantSobolev.SmoothTensor ad cR →
  ∀ (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    (∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ z : Core p k, (A p k x).val = jet p k z ∧
          ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0)) →
    ∀ (m : ℕ) (dA : (X 0 (m+1) × ℝ) →L[ℝ] X 1 m),
      (∀ (u : Core 0 (m+1)) (x : X 0 (m+1)), x.val = jet 0 (m+1) u →
        ∀ c : ℝ, let v := (fun q => S.weight q • u.val.val q) + c • cR;
        ∀ hv : CovariantSobolev.SmoothTensor ad v, WPhys 1 m (dA (x,c)) (firstA 0 v hv)) →
      ∀ (x : X 0 (m+1)) (c : ℝ), A 1 m (dA (x,c)) = dA (A 0 (m+1) x,0) := by
  classical
  intro K disk ν omega S G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.ambientT2
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys First
    Br CF j hj β hβ hAct DA χ cR firstA hφ hφ₀ hcR A hA hcore m dA hdA
  have hD := axis_first_zero S hGeom j hj β hβ hAct
  obtain ⟨a,ha,_,hPhys,hInj,_⟩ := physical_slot S hGeom j A hA
  let R (q : P) := originalAdjointCommutatorLinear (E.Fiber q) (j q 0)
  have hswap (q : P) (x y : ASDAdjoint.Fiber E q) : Br q x y = -Br q y x := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ x).comp (ASDAdjoint.AdjointFiber.toEnd _ y) -
      (ASDAdjoint.AdjointFiber.toEnd _ y).comp (ASDAdjoint.AdjointFiber.toEnd _ x) = -(_ - _)
    rw [neg_sub]
  have hR (q : P) (z : ASDAdjoint.Fiber E q) : Br q z (j q 0) = -R q z :=
    hswap q _ _
  have hRj (q : P) : R q (j q 0) = 0 := by
    apply Subtype.ext
    change (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)).comp
        (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)) -
      (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)).comp (ASDAdjoint.AdjointFiber.toEnd _ (j q 0)) = 0
    exact sub_self _
  have hconn (x : Tensor 0) (hx : CovariantSobolev.SmoothTensor ad x)
      (q : P) (w : Fin 1 → Tan q) (r : ℝ)
      (hr : β q (fun _ => w 0) = r • j q 0) :
      firstA 0 x hx q w = First 0 x hx q w + r • R q (x q 0) := by
    have h := first_connection S β DA x hx q w
    change firstA 0 x hx q w = First 0 x hx q w +
      Br q (β q (fun _ => w 0)) (x q (fun i => w i.succ)) at h
    rw [show (fun i : Fin 0 => w i.succ) = 0 from Subsingleton.elim _ _,hr,hswap] at h
    let L := originalAdjointCommutatorLinear (E.Fiber q) (x q 0)
    have hl : Br q (x q 0) (r • j q 0) = r • Br q (x q 0) (j q 0) := map_smul L _ _
    rw [h,hl,hR,smul_neg,neg_neg]
  have hfirst (x z : Tensor 0)
      (hx : CovariantSobolev.SmoothTensor ad x) (hz : CovariantSobolev.SmoothTensor ad z)
      (he : ∀ q, z q 0 = Br q (x q 0) (j q 0)) :
      a 1 (firstA 0 x hx) = firstA 0 z hz := by
    obtain ⟨y,hy,_,hby,hdy⟩ := first_right_product S hGeom 0 x j hx hj
    have ey : y = z := by
      funext q
      apply ContinuousMultilinearMap.ext
      intro v
      rw [show v = 0 from Subsingleton.elim _ _,hby,he]
    subst y
    funext q
    apply ContinuousMultilinearMap.ext
    intro w
    obtain ⟨r,hr⟩ := hβ q (fun _ => w 0)
    have hd : First 0 z hz q w = Br q (First 0 x hx q w) (j q 0) := by
      have h := hdy q (w 0) (Fin.tail w)
      change First 0 z hz q (Fin.cons (w 0) (Fin.tail w)) =
        Br q (First 0 x hx q (Fin.cons (w 0) (Fin.tail w))) (j q 0) -
        Br q (First 0 j hj q (Fin.cons (w 0) (0 : Fin 0 → Tan q))) _ at h
      have hzero (v : ASDAdjoint.Fiber E q) : Br q 0 v = 0 := by
        have hh : Br q v 0 = 0 := map_zero (originalAdjointCommutatorLinear (E.Fiber q) v)
        rw [hswap,hh,neg_zero]
      rw [Fin.cons_self_tail,hD,hzero,sub_zero] at h
      exact h
    rw [ha,hconn _ _ _ w r hr,hconn _ _ _ w r hr,hd,he]
    change Br q (First 0 x hx q w + r • R q (x q 0)) (j q 0) =
      Br q (First 0 x hx q w) (j q 0) + r • R q (Br q (x q 0) (j q 0))
    rw [hR,hR,hR,map_add,map_smul,map_neg,smul_neg,neg_add]
  intro x c
  let U := X 0 (m+1)
  let C : Set U := {y | A 1 m (dA (y,c)) = dA (A 0 (m+1) y,0)}
  have hC : IsClosed C := isClosed_eq
    ((A 1 m).continuous.comp (dA.continuous.comp (continuous_id.prodMk continuous_const)))
    (dA.continuous.comp ((A 0 (m+1)).continuous.prodMk continuous_const))
  have hX : (U : Set (ASDDomains.JetSpace μ 0 (m+1))) = closure (range (jet 0 (m+1))) :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 0 (m+1)
  change x ∈ C
  apply (show closure C ⊆ C by rw [hC.closure_eq])
  apply closure_subtype.mpr
  have hx : x.val ∈ closure (range (jet 0 (m+1))) := by
    rw [← hX]
    exact x.property
  refine closure_mono ?_ hx
  rintro _ ⟨b,rfl⟩
  let y : U := ⟨jet 0 (m+1) b,by
    change jet 0 (m+1) b ∈ (U : Set _)
    rw [hX]
    exact subset_closure (mem_range_self b)⟩
  refine ⟨y,?_,rfl⟩
  obtain ⟨z,hz,hbz⟩ := hcore 0 (m+1) b y rfl
  let v : Tensor 0 := (fun q => S.weight q • b.val.val q) + c • cR
  let t : Tensor 0 := (fun q => S.weight q • z.val.val q) + (0 : ℝ) • cR
  have hv : CovariantSobolev.SmoothTensor ad v :=
    smooth_add E J _ _ (smooth_smul_fun E J _ hφ _ b.val.property.1)
      (smooth_smul E J cR hcR c)
  have ht : CovariantSobolev.SmoothTensor ad t :=
    smooth_add E J _ _ (smooth_smul_fun E J _ hφ _ z.val.property.1)
      (smooth_smul E J cR hcR 0)
  have he (q : P) : t q 0 = Br q (v q 0) (j q 0) := by
    change S.weight q • z.val.val q 0 + (0 : ℝ) • χ q • j q 0 =
      Br q (S.weight q • b.val.val q 0 + c • χ q • j q 0) (j q 0)
    rw [hbz,zero_smul,add_zero,hR,hR,map_add,map_smul,map_smul,map_smul,
      hRj,smul_zero,smul_zero,add_zero,smul_neg]
  have hy := hPhys S.weight 1 m _ _ (hdA b y rfl c hv)
  have ht' := hdA z _ hz 0 ht
  exact (hInj S.weight hφ₀ 1 m _ _ _ _ hy ht').mp
    (ae_of_all μ fun q => congrFun (hfirst v t hv ht he) q)

private theorem checkedExpected :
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
  let X := originalNativeSobolevSubmodule S;
  let Core := fun (p k : ℕ) => ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref p k;
  let jet := fun (p k : ℕ) => ASDDomains.jetMap E J S.atlas g μ Aref Dref p k;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let enc (p k : ℕ) (x : X p k) : ASDDomains.Sobolev E J S.atlas g μ Aref Dref p k :=
    ⟨x.val,x.property⟩;
  let WPhys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k S.weight (enc p k x) t;
  let _First := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g Dref.val t h q;
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j) (β : Tensor 1),
    (∀ (q : P) (v : Fin 1 → Tan q), ∃ r : ℝ, β q v = r • j q 0) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun y => j y 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref β))
    (χ : P → ℝ),
  let cR : Tensor 0 := fun q => χ q • j q;
  let firstA := fun (p : ℕ) (t : Tensor p) (h : CovariantSobolev.SmoothTensor ad t) =>
    fun q : P => AdjointFirstCovariantTensor.firstTensor E J g DA.val t h q;
  ContMDiff (𝓡 4) 𝓘(ℝ) ∞ S.weight → (∀ q : P, S.weight q ≠ 0) →
  CovariantSobolev.SmoothTensor ad cR →
  ∀ (A : ∀ (p k : ℕ), X p k →L[ℝ] X p k),
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) →
    (∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ z : Core p k, (A p k x).val = jet p k z ∧
          ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0)) →
    ∀ (m : ℕ) (dA : (X 0 (m+1) × ℝ) →L[ℝ] X 1 m),
      (∀ (u : Core 0 (m+1)) (x : X 0 (m+1)), x.val = jet 0 (m+1) u →
        ∀ c : ℝ, let v := (fun q => S.weight q • u.val.val q) + c • cR;
        ∀ hv : CovariantSobolev.SmoothTensor ad v, WPhys 1 m (dA (x,c)) (firstA 0 v hv)) →
      ∀ (x : X 0 (m+1)) (c : ℝ), A 1 m (dA (x,c)) = dA (A 0 (m+1) x,0) := parallel_d.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradient
