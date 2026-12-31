import KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradientIndependent
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuarterTurnRecoversTheAxisBracketAndPreservesTheObservedKernel
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.Module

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
open private bracketSlot from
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
open KnotHolonomy.ProofExecution20261113.OriginalTheSameParallelBracketCommutesWithEveryScalarGradientIndependent
open KnotHolonomy.ProofExecution20261113.OriginalThePhysicalQuarterTurnRecoversTheAxisBracketAndPreservesTheObservedKernel

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualObservedInverseSplitsTheScalarAndParallelComponents

universe u

section

universe v₁ v₂ v₃ v₄

variable {U : Type v₁} {E : Type v₂} {V : Type v₃} {F : Type v₄}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def squareProjection (A : E →L[ℝ] E) : E →L[ℝ] E := (-1/4:ℝ) • (A.comp A)

private theorem restrict_projection (A : E →L[ℝ] E) (B : F →L[ℝ] F) (ι : E →L[ℝ] F)
    (h : ∀ x, ι (A x) = B (ι x)) :
    ∀ x, ι (squareProjection A x) = squareProjection B (ι x) := by
  intro x
  change ι ((-1/4:ℝ) • A (A x)) = (-1/4:ℝ) • B (B (ι x))
  rw [map_smul,h,h]

private theorem recover_turns (R A : E →L[ℝ] E) (hR : ∀ x, R (R (R (R x))) = x)
    (hA : ∀ x, A x = R (R (R x)) - R x) :
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - R.comp R)
    let J := R.comp P
    P = squareProjection A ∧ (∀ x, A x = (-2:ℝ) • J x) ∧
      (∀ x, P x = 0 → A x = 0) ∧ (∀ x, P (P x) = P x) := by
  intro P J
  have hp (x : E) : P x = (1/2:ℝ) • (x - R (R x)) := rfl
  have hj (x : E) : A x = (-2:ℝ) • J x := by
    change A x = (-2:ℝ) • R (P x)
    rw [hA,hp,map_smul,map_sub]
    (module)
  refine ⟨?_,hj,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    change P x = (-1/4:ℝ) • A (A x)
    rw [hp,hA (A x),hA x]
    simp only [map_sub,hR]
    (module)
  · intro x hx
    rw [hj]
    change (-2:ℝ) • R (P x) = 0
    rw [hx,map_zero,smul_zero]
  · intro x
    rw [hp (P x),hp x]
    simp only [map_smul,map_sub,hR]
    (module)

private def fullInverse (Λ : V →L[ℝ] ℝ) (N : E →L[ℝ] V)
    (hΛ : ∀ x, Λ (N x) = 0) (e : (U × ℝ) ≃L[ℝ] ↥Λ.ker) :
    E →L[ℝ] U × ℝ :=
  e.symm.toContinuousLinearMap.comp
    ((-N).codRestrict Λ.ker (fun x => by
      change Λ (-N x) = 0
      rw [map_neg,hΛ,neg_zero]))

private theorem observed_inverse (Λ : V →L[ℝ] ℝ) (N : E →L[ℝ] V)
    (hΛ : ∀ x, Λ (N x) = 0) (e : (U × ℝ) ≃L[ℝ] ↥Λ.ker)
    (dA : (U × ℝ) →L[ℝ] E) (hE : ∀ z, N (dA z) = -(e z).val)
    (R A : E →L[ℝ] E) (AU : U →L[ℝ] U)
    (hR : ∀ x, R (R (R (R x))) = x)
    (hA : ∀ x, A x = R (R (R x)) - R x)
    (hN : ∀ x, N x = 0 → N (R x) = 0)
    (hdA : ∀ u c, A (dA (u,c)) = dA (AU u,0)) :
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ E - R.comp R)
    let PU := squareProjection AU
    let Γ := -N
    let g := fullInverse Λ N hΛ e
    let d := dA.comp (ContinuousLinearMap.inl ℝ U ℝ)
    let G := (ContinuousLinearMap.fst ℝ U ℝ).comp (g.comp P)
    (∀ x, Γ (dA (g x)) = Γ x) ∧
    (∀ x, g (P x) = (PU (g x).1,0)) ∧
    (∀ x, g (P x) = (G x,0)) ∧
    (∀ x, PU (G x) = G x) ∧
    (∀ x, Γ (d (G x)) = Γ (P x)) ∧
    (∀ x, P (d (G x)) = d (G x)) ∧
    (∀ x, Γ (P (d (G x))) = Γ (P x)) ∧
    (∀ x, P x = 0 → AU (g x).1 = 0 ∧ P (dA (g x)) = 0) ∧
    (∀ z : U × ℝ, P (dA z) = dA (PU z.1,0)) ∧
    (∀ u, PU (PU u) = PU u) := by
  intro P PU Γ g d G
  obtain ⟨hProj,_,hzero,hIdem⟩ := recover_turns R A hR hA
  have hP : P = squareProjection A := hProj
  have hPP : ∀ x, P (P x) = P x := hIdem
  have he (x : E) : (e (g x)).val = -N x := by
    let y : ↥Λ.ker := ⟨-N x,by
      change Λ (-N x) = 0
      rw [map_neg,hΛ,neg_zero]⟩
    exact congrArg Subtype.val (e.apply_symm_apply y)
  have hgd (z : U × ℝ) : g (dA z) = z := by
    apply e.injective
    apply Subtype.ext
    rw [he,hE,neg_neg]
  have hfull (x : E) : N (dA (g x)) = N x := by rw [hE,he,neg_neg]
  have hker (x : E) (hx : N x = 0) : g x = 0 := by
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    simpa only [he,hx,neg_zero] using (show (0 : V) = (0 : ↥Λ.ker).val from rfl)
  have hAker (x : E) (hx : N x = 0) : N (A x) = 0 := by
    rw [hA,map_sub,hN _ (hN _ (hN _ hx)),hN _ hx,sub_zero]
  have hga (x : E) : g (A x) = (AU (g x).1,0) := by
    have hx : N (x - dA (g x)) = 0 := by rw [map_sub,hfull,sub_self]
    have h := hker _ (hAker _ hx)
    have hh : A (dA (g x)) = dA (AU (g x).1,0) := hdA _ _
    rw [map_sub,map_sub,hh,hgd] at h
    exact sub_eq_zero.mp h
  have hgp (x : E) : g (P x) = (PU (g x).1,0) := by
    rw [hP]
    change g ((-1/4:ℝ) • A (A x)) = ((-1/4:ℝ) • AU (AU (g x).1),0)
    rw [map_smul,hga,hga]
    exact Prod.ext rfl (show (-1/4 : ℝ) • (0 : ℝ) = 0 from smul_zero (-1/4 : ℝ))
  have hp (z : U × ℝ) : P (dA z) = dA (PU z.1,0) := by
    rw [hP]
    change (-1/4:ℝ) • A (A (dA (z.1,z.2))) = _
    rw [hdA,hdA,← map_smul dA]
    exact congrArg dA (Prod.ext rfl (show (-1/4 : ℝ) • (0 : ℝ) = 0 from smul_zero (-1/4 : ℝ)))
  have hpair (x : E) : g (P x) = (G x,0) := by
    change g (P x) = ((g (P x)).1,0)
    rw [hgp]
  have hpu (x : E) : PU (G x) = G x := by
    have h := hgp (P x)
    rw [hPP,hpair] at h
    exact (congrArg Prod.fst h).symm
  have hd (x : E) : d (G x) = dA (g (P x)) := by exact congrArg dA (hpair x).symm
  have hg (x : E) : Γ (d (G x)) = Γ (P x) := by
    rw [hd]
    exact congrArg Neg.neg (hfull (P x))
  have hw (x : E) : P (d (G x)) = d (G x) := by
    change P (dA (G x,0)) = dA (G x,0)
    rw [hp]
    change dA (PU (G x),0) = _
    rw [hpu]
  refine ⟨fun x => congrArg Neg.neg (hfull x),hgp,hpair,hpu,hg,hw,
    fun x => by rw [hw,hg],?_,hp,?_⟩
  · intro x hx
    have hh := hga x
    rw [hzero x hx,map_zero] at hh
    refine ⟨(congrArg Prod.fst hh).symm,?_⟩
    rw [hp,← hgp,hx,map_zero,map_zero]
  · intro u
    have h := congrArg g (hPP (dA (u,0)))
    rw [hp,hp,hgd,hgd] at h
    exact congrArg Prod.fst h

end

theorem observed_parallel_inverse :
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
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let rot := fun (j : Tensor 0) (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
      (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j),
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
  ∀ (β : Tensor 1),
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
  ∃ A : ∀ (p k : ℕ), X p k →L[ℝ] X p k,
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) ∧
    (∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ z : Core p k, (A p k x).val = jet p k z ∧
          ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0)) ∧
    ∀ (m h : ℕ) (dA : (X 0 (m+1) × ℝ) →L[ℝ] X 1 m),
      (∀ (u : Core 0 (m+1)) (x : X 0 (m+1)), x.val = jet 0 (m+1) u →
        ∀ c : ℝ, let v := (fun q => S.weight q • u.val.val q) + c • cR;
        ∀ hv : CovariantSobolev.SmoothTensor ad v, WPhys 1 m (dA (x,c)) (firstA 0 v hv)) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    ∀ (R : X 1 m →L[ℝ] X 1 m),
      (∀ x, R (R (R (R x))) = x) →
      (∀ (x : X 1 m) (D D' : Tensor 1), Phys 1 m x D → Phys 1 m (R x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q, rot j q (D q ![v]) (D' q ![v])) →
    ∀ N : X 1 m →L[ℝ] X 0 h,
    (∀ x, ∀ᵐ q ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (y q) = (N x).val 0 q ∧
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (z q) = (N (R x)).val 0 q ∧
      rot j q (y q 0) (z q 0)) →
    let U := X 0 (m+1);
    ∀ (Λ : X 0 h →L[ℝ] ℝ) (hΛ : ∀ x, Λ (N x) = 0) (e : (U × ℝ) ≃L[ℝ] ↥Λ.ker),
    (∀ z, N (dA z) = -(e z).val) →
    let projOne := (1/2:ℝ) • (ContinuousLinearMap.id ℝ (X 1 m) - R.comp R);
    let PU := (-1/4:ℝ) • ((A 0 (m+1)).comp (A 0 (m+1)));
    let Γ := -N;
    let gInv := e.symm.toContinuousLinearMap.comp
      ((-N).codRestrict Λ.ker (fun x => by
        change Λ (-N x) = 0
        rw [map_neg,hΛ,neg_zero]));
    let d := dA.comp (ContinuousLinearMap.inl ℝ U ℝ);
    let Ginv := (ContinuousLinearMap.fst ℝ U ℝ).comp (gInv.comp projOne);
    (∀ x, Γ (dA (gInv x)) = Γ x) ∧
    (∀ x, gInv (projOne x) = (PU (gInv x).1,0)) ∧
    (∀ x, gInv (projOne x) = (Ginv x,0)) ∧
    (∀ x, PU (Ginv x) = Ginv x) ∧
    (∀ x, Γ (d (Ginv x)) = Γ (projOne x)) ∧
    (∀ x, projOne (d (Ginv x)) = d (Ginv x)) ∧
    (∀ x, Γ (projOne (d (Ginv x))) = Γ (projOne x)) ∧
    (∀ x, projOne x = 0 → A 0 (m+1) (gInv x).1 = 0 ∧ projOne (dA (gInv x)) = 0) ∧
    (∀ z : U × ℝ, projOne (dA z) = dA (PU z.1,0)) ∧
    (∀ u, PU (PU u) = PU u) := by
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
  intro E J g Aref Dref μ ad Tan hGeom X Core jet Tensor enc WPhys Phys rot Br CF TanMap AdjMap
    hTan hAdj j hj ho hu β hβ hAct DA χ cR firstA hφ hφ₀ hcR
  obtain ⟨A,hSlots,hCore,hGrad⟩ :=
    all_parallel_gradients S hGeom hTan hAdj j hj ho hu β hβ hAct DA χ hφ hφ₀ hcR
  refine ⟨A,hSlots,hCore,?_⟩
  intro m h dA hdA hjsq R hR hrot N hN U Λ hΛ e hE
  have hTurn := quarter_turn_and_row S hGeom
  exact observed_inverse Λ N hΛ e dA hE R (A 1 m) (A 0 (m+1)) hR
    (hTurn.1 j A hSlots hjsq m R hR hrot)
    (hTurn.2 j m h R N hN) (hGrad m dA hdA).1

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
  let Phys := fun (p k : ℕ) (x : X p k) (t : Tensor p) =>
    ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref p k (fun _ => 1) (enc p k x) t;
  let rot := fun (j : Tensor 0) (q : P) (x z : ASDAdjoint.Fiber E q) =>
    let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q);
    ∀ t : E.Fiber q, (2 : ℂ) • op z t =
      (op x t - op x (op (j q 0) t)) +
      (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)));
  let Br := fun q => originalAdjointCommutator (E.Fiber q);
  let CF := fun q : P =>
    CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E) ad q ASDDomains.coefficientBasis;
  let TanMap := Model 4 →L[ℝ] Model 4;
  let AdjMap := ad →L[ℝ] ad;
  (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
    (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
      ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
  (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
    (fun q => ((trivializationAt ad (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
      ((trivializationAt ad (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
  ∀ (j : Tensor 0) (hj : CovariantSobolev.SmoothTensor ad j),
    ASDAdjoint.OrbifoldSmoothTensor E S.atlas 0 j →
    (∀ q : P, ‖j q 0‖ = 1) →
  ∀ (β : Tensor 1),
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
  ∃ A : ∀ (p k : ℕ), X p k →L[ℝ] X p k,
    (∀ (p k : ℕ) (x : X p k) (i : Fin (k+1)), ∀ᵐ q ∂μ,
      (A p k x).val i q = bracketSlot p i.val (CF q (j q 0)) (x.val i q)) ∧
    (∀ (p k : ℕ) (b : Core p k) (x : X p k), x.val = jet p k b →
        ∃ z : Core p k, (A p k x).val = jet p k z ∧
          ∀ (q : P) (v : Fin p → Tan q), z.val.val q v = Br q (b.val.val q v) (j q 0)) ∧
    ∀ (m h : ℕ) (dA : (X 0 (m+1) × ℝ) →L[ℝ] X 1 m),
      (∀ (u : Core 0 (m+1)) (x : X 0 (m+1)), x.val = jet 0 (m+1) u →
        ∀ c : ℝ, let v := (fun q => S.weight q • u.val.val q) + c • cR;
        ∀ hv : CovariantSobolev.SmoothTensor ad v, WPhys 1 m (dA (x,c)) (firstA 0 v hv)) →
    (∀ (q : P) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s) = -s) →
    ∀ (R : X 1 m →L[ℝ] X 1 m),
      (∀ x, R (R (R (R x))) = x) →
      (∀ (x : X 1 m) (D D' : Tensor 1), Phys 1 m x D → Phys 1 m (R x) D' →
        ∀ᵐ q ∂μ, ∀ v : Tan q, rot j q (D q ![v]) (D' q ![v])) →
    ∀ N : X 1 m →L[ℝ] X 0 h,
    (∀ x, ∀ᵐ q ∂μ, ∃ y z : Tensor 0,
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (y q) = (N x).val 0 q ∧
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ad g q
        ASDDomains.coefficientBasis (z q) = (N (R x)).val 0 q ∧
      rot j q (y q 0) (z q 0)) →
    let U := X 0 (m+1);
    ∀ (Λ : X 0 h →L[ℝ] ℝ) (hΛ : ∀ x, Λ (N x) = 0) (e : (U × ℝ) ≃L[ℝ] ↥Λ.ker),
    (∀ z, N (dA z) = -(e z).val) →
    let projOne := (1/2:ℝ) • (ContinuousLinearMap.id ℝ (X 1 m) - R.comp R);
    let PU := (-1/4:ℝ) • ((A 0 (m+1)).comp (A 0 (m+1)));
    let Γ := -N;
    let gInv := e.symm.toContinuousLinearMap.comp
      ((-N).codRestrict Λ.ker (fun x => by
        change Λ (-N x) = 0
        rw [map_neg,hΛ,neg_zero]));
    let d := dA.comp (ContinuousLinearMap.inl ℝ U ℝ);
    let Ginv := (ContinuousLinearMap.fst ℝ U ℝ).comp (gInv.comp projOne);
    (∀ x, Γ (dA (gInv x)) = Γ x) ∧
    (∀ x, gInv (projOne x) = (PU (gInv x).1,0)) ∧
    (∀ x, gInv (projOne x) = (Ginv x,0)) ∧
    (∀ x, PU (Ginv x) = Ginv x) ∧
    (∀ x, Γ (d (Ginv x)) = Γ (projOne x)) ∧
    (∀ x, projOne (d (Ginv x)) = d (Ginv x)) ∧
    (∀ x, Γ (projOne (d (Ginv x))) = Γ (projOne x)) ∧
    (∀ x, projOne x = 0 → A 0 (m+1) (gInv x).1 = 0 ∧ projOne (dA (gInv x)) = 0) ∧
    (∀ z : U × ℝ, projOne (dA z) = dA (PU z.1,0)) ∧
    (∀ u, PU (PU u) = PU u) := observed_parallel_inverse.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualObservedInverseSplitsTheScalarAndParallelComponents
