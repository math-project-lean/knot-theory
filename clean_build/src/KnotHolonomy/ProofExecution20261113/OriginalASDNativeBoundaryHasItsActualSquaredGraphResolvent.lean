import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalBoundaryModelsSupplyTheirActualSelfAdjointHessians

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeBoundaryHasItsActualSquaredGraphResolvent

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1115:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_5338c24db3c5_B1115_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"



theorem the_actual_native_boundary_hessian_has_its_compact_squared_graph_resolvent :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let A := S.boundary e;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let H := minimalHessian Kb hν z₀ A.val A.property.1 A.property.2;
    H.adjoint = H →
    IsCompactOperator (nativeGraphValue Kb hν z₀ A.val A.property.1 A.property.2) →
    ∃ (R D : EndH →L[ℝ] EndH),
      ‖R‖ ≤ 1 ∧ IsCompactOperator R ∧
      (∀ f : EndH, (R f,D f) ∈ H.graph ∧ (D f,f-R f) ∈ H.graph) ∧
      (∀ f x y : EndH, (x,y) ∈ H.graph →
        inner ℝ (R f) x + inner ℝ (D f) y = inner ℝ f x) ∧
      (∀ x y z : EndH, (x,y) ∈ H.graph → (y,z) ∈ H.graph →
        R (x+z) = x ∧ D (x+z) = y) ∧
      (∀ f g : EndH, inner ℝ (R f) g = inner ℝ f (R g)) ∧
      (∀ f : EndH, inner ℝ (R f) f = ‖R f‖^2 + ‖D f‖^2) ∧
      Function.Injective R

    := by
  intro K disk ν omega S e hν z₀ Kb A EndH H hSelf hCompact
  let toPair := WithLp.prodContinuousLinearEquiv 2 ℝ EndH EndH
  let Q : Submodule ℝ (WithLp 2 (EndH × EndH)) := H.graph.comap toPair.toLinearMap
  have hGraphClosed : IsClosed (H.graph : Set (EndH × EndH)) :=
    (nativeClosedGraph Kb hν z₀ A.val A.property.1 A.property.2).isClosed
  have hQClosed : IsClosed (Q : Set (WithLp 2 (EndH × EndH))) :=
    hGraphClosed.preimage toPair.continuous
  let _ : CompleteSpace Q := hQClosed.isComplete.completeSpace_coe
  let insert : EndH →L[ℝ] WithLp 2 (EndH × EndH) :=
    toPair.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ EndH EndH)
  let projected : EndH →L[ℝ] Q := Q.orthogonalProjectionOnto.comp insert
  let pairMap : EndH →L[ℝ] EndH × EndH :=
    toPair.toContinuousLinearMap.comp (Q.subtypeL.comp projected)
  have hPairGraph (f : EndH) : pairMap f ∈ H.graph := (projected f).property
  let intoGraph : EndH →L[ℝ] NativeGraphDomain Kb hν z₀ A.val A.property.1 A.property.2 :=
    pairMap.codRestrict (nativeClosedGraph Kb hν z₀ A.val A.property.1 A.property.2).toSubmodule
      hPairGraph
  let R : EndH →L[ℝ] EndH := (ContinuousLinearMap.fst ℝ EndH EndH).comp pairMap
  let D : EndH →L[ℝ] EndH := (ContinuousLinearMap.snd ℝ EndH EndH).comp pairMap
  have hRBound : ‖R‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    rw [one_mul]
    calc
      ‖R f‖ ≤ ‖((projected f : Q) : WithLp 2 (EndH × EndH))‖ :=
        WithLp.norm_fst_le EndH ((projected f : Q) : WithLp 2 (EndH × EndH))
      _ ≤ ‖insert f‖ := Q.norm_orthogonalProjectionOnto_apply_le (insert f)
      _ = ‖f‖ := WithLp.norm_toLp_fst 2 EndH EndH f
  have hRCompact : IsCompactOperator R := hCompact.comp_clm intoGraph
  have hFirst (f : EndH) : (R f, D f) ∈ H.graph := hPairGraph f
  have hForm (f x y : EndH) (hxy : (x,y) ∈ H.graph) :
      inner ℝ (R f) x + inner ℝ (D f) y = inner ℝ f x := by
    have hInQ : toPair.symm (x,y) ∈ Q := by
      change toPair (toPair.symm (x,y)) ∈ H.graph
      rw [toPair.apply_symm_apply]
      exact hxy
    have hOrth := Q.inner_orthogonalProjectionOnto_eq_of_mem_right
      ⟨toPair.symm (x,y), hInQ⟩ (insert f)
    change inner ℝ (↑(projected f) : WithLp 2 (EndH × EndH)) (toPair.symm (x,y)) =
      inner ℝ (insert f) (toPair.symm (x,y)) at hOrth
    have hProjected : WithLp.ofLp (↑(projected f) : WithLp 2 (EndH × EndH)) = (R f,D f) := rfl
    have hGraphPair : WithLp.ofLp (toPair.symm (x,y)) = (x,y) := rfl
    have hInsert : WithLp.ofLp (insert f) = (f,0) := rfl
    simpa only [WithLp.prod_inner_apply, hProjected, hGraphPair, hInsert, inner_zero_left,
      add_zero] using hOrth
  have hDense : Dense (H.domain : Set EndH) :=
    minimalHessian_dense_domain Kb hν z₀ A.val A.property.1 A.property.2
  have hSecond (f : EndH) : (D f, f-R f) ∈ H.graph := by
    have hAdjointForm (t : H.domain) :
        inner ℝ (f-R f) (t : EndH) = inner ℝ (D f) (H t) := by
      rw [inner_sub_left]
      exact sub_eq_iff_eq_add.mpr ((hForm f (t : EndH) (H t) (H.mem_graph t)).symm.trans
        (add_comm _ _))
    have hDomain : D f ∈ H.adjoint.domain :=
      LinearPMap.mem_adjoint_domain_of_exists (D f) ⟨f-R f,hAdjointForm⟩
    let d : H.adjoint.domain := ⟨D f,hDomain⟩
    have hValue : H.adjoint d = f-R f := LinearPMap.adjoint_apply_eq hDense d hAdjointForm
    have hAdjointGraph : (D f, f-R f) ∈ H.adjoint.graph :=
      H.adjoint.mem_graph_iff.mpr ⟨d,rfl,hValue⟩
    simpa only [hSelf] using hAdjointGraph
  have hFormal : H.IsFormalAdjoint H := by
    simpa only [hSelf] using LinearPMap.adjoint_isFormalAdjoint hDense
  have hGraphSymm (x y t u : EndH) (hxy : (x,y) ∈ H.graph) (htu : (t,u) ∈ H.graph) :
      inner ℝ y t = inner ℝ x u := by
    obtain ⟨p,hp,hpy⟩ := H.mem_graph_iff.mp hxy
    obtain ⟨q,hq,hqu⟩ := H.mem_graph_iff.mp htu
    change (p : EndH) = x at hp
    change (q : EndH) = t at hq
    have h := hFormal p q
    rw [hpy,hq,hp,hqu] at h
    exact h
  have hInverse (x y z : EndH) (hxy : (x,y) ∈ H.graph) (hyz : (y,z) ∈ H.graph) :
      R (x+z) = x ∧ D (x+z) = y := by
    let f := x+z
    let dx := R f-x
    let dy := D f-y
    have hDiff : (dx,dy) ∈ H.graph := H.graph.sub_mem (hFirst f) hxy
    have hOld : inner ℝ x dx + inner ℝ y dy = inner ℝ f dx := by
      change _ = inner ℝ (x+z) dx
      rw [inner_add_left, hGraphSymm y z dx dy hyz hDiff]
    have hxInner : inner ℝ dx dx = inner ℝ (R f) dx - inner ℝ x dx :=
      inner_sub_left _ _ _
    have hyInner : inner ℝ dy dy = inner ℝ (D f) dy - inner ℝ y dy :=
      inner_sub_left _ _ _
    have hNorm : ‖dx‖^2 + ‖dy‖^2 = 0 := calc
      ‖dx‖^2 + ‖dy‖^2 = inner ℝ dx dx + inner ℝ dy dy :=
        congrArg₂ (· + ·) (real_inner_self_eq_norm_sq dx).symm (real_inner_self_eq_norm_sq dy).symm
      _ = (inner ℝ (R f) dx - inner ℝ x dx) + (inner ℝ (D f) dy - inner ℝ y dy) :=
        congrArg₂ (· + ·) hxInner hyInner
      _ = 0 := by linarith only [hForm f dx dy hDiff,hOld]
    have hx : ‖dx‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith only [hNorm,sq_nonneg ‖dy‖]) (sq_nonneg _))
    have hy : ‖dy‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith only [hNorm,sq_nonneg ‖dx‖]) (sq_nonneg _))
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hx),sub_eq_zero.mp (norm_eq_zero.mp hy)⟩
  have hSymm (f g : EndH) : inner ℝ (R f) g = inner ℝ f (R g) := calc
    inner ℝ (R f) g = inner ℝ g (R f) := real_inner_comm _ _
    _ = inner ℝ (R g) (R f) + inner ℝ (D g) (D f) :=
      (hForm g (R f) (D f) (hFirst f)).symm
    _ = inner ℝ (R f) (R g) + inner ℝ (D f) (D g) := by
      rw [real_inner_comm (R f) (R g),real_inner_comm (D f) (D g)]
    _ = inner ℝ f (R g) := hForm f (R g) (D g) (hFirst g)
  have hEnergy (f : EndH) : inner ℝ (R f) f = ‖R f‖^2 + ‖D f‖^2 := calc
    inner ℝ (R f) f = inner ℝ f (R f) := real_inner_comm _ _
    _ = inner ℝ (R f) (R f) + inner ℝ (D f) (D f) := (hForm f (R f) (D f) (hFirst f)).symm
    _ = _ := congrArg₂ (· + ·) (real_inner_self_eq_norm_sq (R f)) (real_inner_self_eq_norm_sq (D f))
  have hZero (f : EndH) (hf : R f = 0) : f = 0 := by
    have hd : D f = 0 := H.graph_fst_eq_zero_snd (hFirst f) hf
    simpa only [hf,sub_zero] using H.graph_fst_eq_zero_snd (hSecond f) hd
  have hInjective : Function.Injective R := by
    intro f g hfg
    exact sub_eq_zero.mp (hZero (f-g) (by rw [map_sub,hfg,sub_self]))
  exact ⟨R,D,hRBound,hRCompact,fun f => ⟨hFirst f,hSecond f⟩,
    hForm,hInverse,hSymm,hEnergy,hInjective⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeBoundaryHasItsActualSquaredGraphResolvent
