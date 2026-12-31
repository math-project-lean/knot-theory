import KnotHolonomy.ProofExecution20261113.OriginalCorrectedReferencePreservesItsSameCartanGenerator

noncomputable section
open Set Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open scoped _root_.Topology Manifold InnerProductSpace ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalCartanCurvatureHasItsActualScalarTrace

universe u

def ExpectedScalarTraceOnActualRankTwoFiber : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [CompleteSpace V] (P F : V →L[ℂ] V),
    P.adjoint = P → P.comp P = P →
    Module.finrank ℂ V = 2 → LinearMap.trace ℂ V P.toLinearMap = 1 →
    F.adjoint = -F → LinearMap.trace ℂ V F.toLinearMap = 0 → F.comp P = P.comp F →
    let J := Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ V)
    let c := -(LinearMap.trace ℂ V (J.comp F).toLinearMap).re / 2
    F = (c : ℂ) • J ∧
      LinearMap.trace ℂ V (J.comp F).toLinearMap = (-2 : ℂ) * (c : ℂ) ∧
      ∀ r : ℝ, F = (r : ℂ) • J → r = c

def ExpectedActualAdjointTwoFormHasItsScalarTrace : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (P : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
      (B : ∀ q : ASDGeometry.Complement G,
        TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ASDAdjoint.Fiber E q),
      (∀ q, (P q).adjoint = P q ∧ (P q).comp (P q) = P q) →
      (∀ q, Module.finrank ℂ (E.Fiber q) = 2 ∧
        LinearMap.trace ℂ (E.Fiber q) (P q).toLinearMap = 1) →
      (∀ q v,
        let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
        F.comp (P q) = (P q).comp F) →
      let J := fun q : ASDGeometry.Complement G =>
        Complex.I • ((2 : ℂ) • P q - ContinuousLinearMap.id ℂ (E.Fiber q))
      ∃ b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ q v,
          let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
          b q v = -(LinearMap.trace ℂ (E.Fiber q) ((J q).comp F).toLinearMap).re / 2 ∧
          F = (b q v : ℂ) • J q) ∧
        ∀ b' : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          (∀ q v, ASDAdjoint.AdjointFiber.toEnd _ (B q v) = (b' q v : ℂ) • J q) →
          b' = b


private theorem scalarOnPreservedLine {V : Type u} [AddCommGroup V] [Module ℂ V]
    {L : Submodule ℂ V} (hRank : Module.finrank ℂ L = 1) (F : V →ₗ[ℂ] V)
    (hPreserves : ∀ x ∈ L, F x ∈ L) :
    ∃ c : ℂ, ∀ x ∈ L, F x = c • x := by
  obtain ⟨e, _, hSpan⟩ := finrank_eq_one_iff'.mp hRank
  obtain ⟨c, hc⟩ := hSpan (⟨F e, hPreserves e e.property⟩ : L)
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨d, hd⟩ := hSpan (⟨x, hx⟩ : L)
  have he : c • (e : V) = F e := congrArg (fun v : L => (v : V)) hc
  have hv : d • (e : V) = x := congrArg (fun v : L => (v : V)) hd
  rw [← hv, map_smul, ← he]
  simp only [smul_smul, mul_comm d c]

set_option maxHeartbeats 1500000 in
private theorem assembleScalarTraceOnRankTwoFiber
    (generator :
      OriginalCorrectedReferencePreservesItsSameCartanGenerator.ExpectedActualCartanGeneratorOfProjection.{u}) :
    ExpectedScalarTraceOnActualRankTwoFiber.{u} := by
  classical
  intro V normed inner finite complete P F hSelf hProj hDim hPTrace hSkew hFTrace hComm J c
  obtain ⟨hJAdj, hJTrace, hJSq, hJNonzero⟩ := generator V P hSelf hProj hDim hPTrace
  change J.adjoint = -J at hJAdj
  have hPAt (x : V) : P (P x) = P x := DFunLike.congr_fun hProj x
  have hCommAt (x : V) : F (P x) = P (F x) := DFunLike.congr_fun hComm x
  have hPNonzero : P ≠ 0 := by
    intro heq
    simp [heq] at hPTrace
  have hPNotId : P ≠ ContinuousLinearMap.id ℂ V := by
    intro heq
    rw [heq] at hPTrace
    change LinearMap.trace ℂ V LinearMap.id = 1 at hPTrace
    rw [LinearMap.trace_id, hDim] at hPTrace
    norm_num at hPTrace
  let U := LinearMap.range P.toLinearMap
  let W := LinearMap.ker P.toLinearMap
  have hOffImage (x : V) : x - P x ∈ W := by
    change P (x - P x) = 0
    rw [map_sub, hPAt, sub_self]
  have hRankUPos : 0 < Module.finrank ℂ U := by
    have hExists : ∃ x : V, P x ≠ 0 := by
      by_contra! he
      apply hPNonzero
      ext x
      exact he x
    obtain ⟨x, hx⟩ := hExists
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨P x, ⟨x, rfl⟩⟩, ?_⟩
    intro he
    exact hx (congrArg (fun y : U => (y : V)) he)
  have hRankWPos : 0 < Module.finrank ℂ W := by
    have hExists : ∃ x : V, x - P x ≠ 0 := by
      by_contra! he
      apply hPNotId
      ext x
      exact (sub_eq_zero.mp (he x)).symm
    obtain ⟨x, hx⟩ := hExists
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x - P x, hOffImage x⟩, ?_⟩
    intro he
    exact hx (congrArg (fun y : W => (y : V)) he)
  have hSum : Module.finrank ℂ U + Module.finrank ℂ W = 2 :=
    P.toLinearMap.finrank_range_add_finrank_ker.trans hDim
  have hRankU : Module.finrank ℂ U = 1 := by omega
  have hRankW : Module.finrank ℂ W = 1 := by omega
  have hFImage : ∀ x ∈ U, F.toLinearMap x ∈ U := by
    intro x hx
    change ∃ y : V, P y = x at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨F y, (hCommAt y).symm⟩
  have hFKernel : ∀ x ∈ W, F.toLinearMap x ∈ W := by
    intro x hx
    change P x = 0 at hx
    change P (F x) = 0
    rw [← hCommAt, hx, map_zero]
  obtain ⟨l, hl⟩ := scalarOnPreservedLine hRankU F.toLinearMap hFImage
  obtain ⟨r, hr⟩ := scalarOnPreservedLine hRankW F.toLinearMap hFKernel
  have hDecompose : F = l • P + r • (ContinuousLinearMap.id ℂ V - P) := by
    ext x
    change F x = l • P x + r • (x - P x)
    have hSplit : P x + (x - P x) = x := by abel
    have hL : F (P x) = l • P x := hl (P x) ⟨x, rfl⟩
    have hR : F (x - P x) = r • (x - P x) := hr _ (hOffImage x)
    calc
      F x = F (P x + (x - P x)) := congrArg F hSplit.symm
      _ = _ := by rw [map_add, hL, hR]
  let k := -Complex.I * ((l - r) / 2)
  let m := (l + r) / 2
  have hKI : k * Complex.I = (l - r) / 2 := by
    calc
      _ = -(Complex.I * Complex.I) * ((l - r) / 2) := by dsimp only [k]; ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  have hInCartan : F = k • J + m • ContinuousLinearMap.id ℂ V := by
    rw [hDecompose]
    dsimp only [J]
    rw [smul_smul, hKI]
    dsimp only [m]
    all_goals module
  have hTraceCenter : m * (2 : ℂ) = 0 := by
    calc
      _ = LinearMap.trace ℂ V F.toLinearMap := by
        rw [hInCartan]
        change _ = LinearMap.trace ℂ V (k • J.toLinearMap + m • LinearMap.id)
        rw [map_add, map_smul, map_smul, hJTrace, LinearMap.trace_id, hDim]
        simp [smul_eq_mul]
      _ = 0 := hFTrace
  have hm : m = 0 := (mul_eq_zero.mp hTraceCenter).resolve_right (by norm_num)
  have hFJ : F = k • J := by simpa only [hm, zero_smul, add_zero] using hInCartan
  have hAdjScaling : (starRingEnd ℂ k) • J = k • J := by
    simpa only [hFJ, map_smulₛₗ, hJAdj, smul_neg, neg_inj] using hSkew
  have hConj : starRingEnd ℂ k = k := smul_left_injective ℂ hJNonzero hAdjScaling
  have hImag : -k.im = k.im := by
    simpa only [Complex.conj_im] using congrArg Complex.im hConj
  have hkIm : k.im = 0 := by linarith
  have hkReal : (k.re : ℂ) = k := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hkIm.symm
  have hJF : J.comp F = k • (J.comp J) := by
    rw [hFJ]
    ext x
    change J (k • J x) = k • J (J x)
    exact map_smul J k (J x)
  have hTraceJF : LinearMap.trace ℂ V (J.comp F).toLinearMap = (-2 : ℂ) * k := by
    rw [hJF, hJSq]
    change LinearMap.trace ℂ V (k • -LinearMap.id) = _
    rw [map_smul, map_neg, LinearMap.trace_id, hDim]
    simp only [smul_eq_mul]
    ring
  have hc : c = k.re := by
    dsimp only [c]
    rw [hTraceJF]
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.neg_im, Complex.im_ofNat]
    ring
  have hFReal : F = (c : ℂ) • J := by rw [hc, hkReal, ← hFJ]
  refine ⟨hFReal, ?_, ?_⟩
  · rw [hTraceJF, hc, hkReal]
  · intro a ha
    exact Complex.ofReal_injective (smul_left_injective ℂ hJNonzero (ha.symm.trans hFReal))

/-- The real coefficient is the intrinsic trace of the same commuting endomorphism and the same J. -/
theorem the_actual_rank_two_cartan_fiber_has_its_unique_scalar_trace :
    ExpectedScalarTraceOnActualRankTwoFiber.{u} :=
  assembleScalarTraceOnRankTwoFiber
    OriginalCorrectedReferencePreservesItsSameCartanGenerator.the_actual_cartan_generator_of_projection

private def cartanTraceRead {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] (J : V →L[ℂ] V) :
    ASDAdjoint.AdjointFiber V →L[ℝ] ℝ :=
  let trace : (V →L[ℂ] V) →L[ℂ] ℂ :=
    ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap
  let leftComp := ContinuousLinearMap.compL ℂ V V V J
  let read : (V →L[ℂ] V) →L[ℝ] ℝ :=
    (-(1 / 2 : ℝ)) • (Complex.reCLM.comp ((trace.comp leftComp).restrictScalars ℝ))
  read.comp (ASDAdjoint.AdjointFiber.endInclusion V)

private theorem cartanTraceRead_apply {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V] (J : V →L[ℂ] V) (A : ASDAdjoint.AdjointFiber V) :
    cartanTraceRead J A =
      -(LinearMap.trace ℂ V (J.comp (ASDAdjoint.AdjointFiber.toEnd V A)).toLinearMap).re / 2 := by
  change (-(1 / 2 : ℝ)) *
    (LinearMap.trace ℂ V (J.comp (ASDAdjoint.AdjointFiber.toEnd V A)).toLinearMap).re = _
  ring

set_option maxHeartbeats 1000000 in
private theorem assembleActualAdjointTwoFormScalarTrace
    (pointwise : ExpectedScalarTraceOnActualRankTwoFiber.{u}) :
    ExpectedActualAdjointTwoFormHasItsScalarTrace.{u} := by
  intro K disk nu omega S G E
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P B hProj hRank hComm J
  let b (q : ASDGeometry.Complement G) : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ :=
    (cartanTraceRead (J q)).compContinuousAlternatingMap (B q)
  have hRead (q : ASDGeometry.Complement G) (v : Fin 2 → TangentSpace (𝓡 4) q) :
      b q v = -(LinearMap.trace ℂ (E.Fiber q)
        ((J q).comp (ASDAdjoint.AdjointFiber.toEnd _ (B q v))).toLinearMap).re / 2 := by
    change cartanTraceRead (J q) (B q v) = _
    exact cartanTraceRead_apply (J q) _
  have hPointwise (q : ASDGeometry.Complement G) (v : Fin 2 → TangentSpace (𝓡 4) q) := by
    let F := ASDAdjoint.AdjointFiber.toEnd _ (B q v)
    have hMembership : F.adjoint = -F ∧ LinearMap.trace ℂ (E.Fiber q) F.toLinearMap = 0 :=
      (B q v).property
    exact pointwise (E.Fiber q) (P q) F (hProj q).1 (hProj q).2 (hRank q).1 (hRank q).2
      hMembership.1 hMembership.2 (hComm q v)
  refine ⟨b, ?_, ?_⟩
  · intro q v
    refine ⟨hRead q v, ?_⟩
    rw [hRead q v]
    exact (hPointwise q v).1
  · intro b' hb'
    funext q
    apply ContinuousAlternatingMap.ext
    intro v
    exact ((hPointwise q v).2.2 (b' q v) (hb' q v)).trans (hRead q v).symm

/-- The trace applies to the same actual adjoint-valued two-form and its original arguments. -/
theorem the_actual_cartan_adjoint_two_form_has_its_unique_scalar_trace :
    ExpectedActualAdjointTwoFormHasItsScalarTrace.{u} :=
  assembleActualAdjointTwoFormScalarTrace the_actual_rank_two_cartan_fiber_has_its_unique_scalar_trace

end KnotHolonomy.ProofExecution20261113.OriginalCartanCurvatureHasItsActualScalarTrace

