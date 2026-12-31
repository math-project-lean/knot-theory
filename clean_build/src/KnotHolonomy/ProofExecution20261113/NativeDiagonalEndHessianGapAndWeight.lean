import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeSelfAdjoint
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeReferenceCompactness
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeBoundedRealization
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeReferenceGraph
import KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer
import KnotHolonomy.Handoff20261011.ClosedGraphCompactRange

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.NativeDiagonalEndHessianGapAndWeight

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B694:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a7a73993d371_B694_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B694" then
    IO.FS.withFile "B694_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

private theorem orthogonal_gap_from_closed_graph_bound
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (T : L →ₗ.[ℝ] L) (G : ClosedSubmodule ℝ (L × L))
    (hGraph : G.toSubmodule = T.graph)
    (C : ℝ) (hC : 0 < C)
    (hEstimate : ∀ g : G,
      g.val.1 ∈ (G.comap (ContinuousLinearMap.inl ℝ L L)).toSubmoduleᗮ →
      ‖g.val.1‖ ≤ C * ‖g.val.2‖) :
    ∀ u : T.domain,
      (∀ z : T.domain, T z = 0 → inner ℝ (u : L) (z : L) = 0) →
      C⁻¹ * ‖(u : L)‖ ≤ ‖T u‖ := by
  intro u hOrth
  let g : G := ⟨((u : L), T u), by
    change ((u : L), T u) ∈ G.toSubmodule
    rw [hGraph]
    exact T.mem_graph u⟩
  have hg : g.val.1 ∈ (G.comap (ContinuousLinearMap.inl ℝ L L)).toSubmoduleᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro z hz
    change (z, (0 : L)) ∈ G.toSubmodule at hz
    rw [hGraph] at hz
    obtain ⟨w, hw, hw0⟩ := T.mem_graph_iff.mp hz
    change (w : L) = z at hw
    change inner ℝ (u : L) z = 0
    rw [← hw]
    exact hOrth w hw0
  have h := hEstimate g hg
  change ‖(u : L)‖ ≤ C * ‖T u‖ at h
  calc
    _ ≤ C⁻¹ * (C * ‖T u‖) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]

private theorem admissible_fraction_of_gap (η : ℝ) (hη : 0 < η) :
    ∀ cap : ℝ, 0 < cap →
      let δ := min (η / 4) (cap / 2);
      0 < δ ∧ δ < η / 2 ∧ δ < cap := by
  intro cap hcap
  dsimp only
  exact ⟨lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith),
    (min_le_right _ _).trans_lt (by linarith)⟩

run_cmd recordBoundary "CLOSED_GRAPH_ORTHOGONAL_GAP_CONVERSION"

open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

section
attribute [local instance] nativeSU2Module

set_option backward.isDefEq.respectTransparency false in
private theorem original_constant_cartan_is_native_parallel
    (K : Representative) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (α : (p : Complement K) → TangentSpace (𝓡 3) p → ℝ)
    (hDiag : ∀ p v, A p v = α p v • KnotHolonomy.Analysis.SU2AngularConnection.H)
    (p : Complement K) :
    hilbertNativeAdjointConnection (𝓡 3) A hA (referenceSmoothSection K) p = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  let hColor : su2 :=
    ⟨KnotHolonomy.Analysis.SU2AngularConnection.H, H_mem_su2⟩
  change hilbertNativeAdjointConnection (𝓡 3) A hA
    (fun _ : Complement K => toActual.symm hColor) p v = 0
  have hZero : nativeAdjointConnection (𝓡 3) A hA (fun _ : Complement K => hColor) p v = 0 := by
    apply Subtype.ext
    rw [nativeAdjointConnection_matrix_apply (𝓡 3) A hA
      (fun _ : Complement K => hColor) p v mdifferentiableAt_const]
    simp only [mvfderiv_const, zero_apply, zero_add]
    change A p v * KnotHolonomy.Analysis.SU2AngularConnection.H -
      KnotHolonomy.Analysis.SU2AngularConnection.H * A p v = (0 : Matrix2)
    rw [hDiag p v]
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_self]
  rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) A hA
    (fun _ : Complement K => hColor) p v mdifferentiableAt_const, hZero, map_zero]
end

run_cmd recordBoundary "ACTUAL_CONSTANT_CARTAN_PARALLEL"

set_option backward.isDefEq.respectTransparency false in
theorem the_actual_diagonal_collar_hessian_has_its_native_cartan_mode_and_an_admissible_gap :
  ∀ (K : Representative) {n : ℕ} (hν : 0 < (n : ℝ)) (z₀ : Circle)
    (a b omega : ℝ),
    0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
    max (1 / (b-a)) (1 / boundaryGap a b) < (n : ℝ) →
  ∀ (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (α : (p : Complement K) → TangentSpace (𝓡 3) p → ℝ),
    (∀ p v, A p v = α p v • KnotHolonomy.Analysis.SU2AngularConnection.H) →
  ∀ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ),
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) →
  ∀ (R : ℝ), 0 < R → NativeCollarNormalForm K A omega β R →
    let T := minimalHessian K hν z₀ A hA hreg;
    let L := KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K (n : ℝ);
    let cartan := referenceStabilizerH K hν z₀;
    T.adjoint = T ∧
    maximalHessian K hν z₀ A hA hreg = T ∧
    IsCompactOperator (nativeGraphValue K hν z₀ A hA hreg) ∧
    (∀ u v : L, (u, v) ∈ T.graph ↔ (u, v) ∈ nativeWeakHessianGraph K hν z₀ A hA hreg) ∧
    cartan ≠ 0 ∧
    (∃ h : cartan ∈ T.domain, T ⟨cartan, h⟩ = 0) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ u : T.domain,
        (∀ z : T.domain, T z = 0 → inner ℝ (u : L) (z : L) = 0) →
        η * ‖(u : L)‖ ≤ ‖T u‖) ∧
      (∀ cap : ℝ, 0 < cap →
        let δ := min (η / 4) (cap / 2);
        0 < δ ∧ δ < η / 2 ∧ δ < cap) := by
  intro K n hν z₀ a b omega ha hab hb homega hlarge A hA hreg α hDiag β hβ R hR hcollar
    T L cartan
  have hAdj : T.adjoint = T :=
    native_collared_minimal_adjoint_eq_self_of_integer_threshold K hν z₀
      ha hab hb hlarge A hA hreg homega β hβ R hR hcollar
  have hMax : maximalHessian K hν z₀ A hA hreg = T :=
    (native_minimalHessian_adjoint_eq_maximal K hν z₀ A hA hreg).symm.trans hAdj
  have hWeak (u v : L) :
      (u,v) ∈ T.graph ↔ (u,v) ∈ nativeWeakHessianGraph K hν z₀ A hA hreg := by
    rw [← hMax]
    change (u,v) ∈ ((maximalHessian K hν z₀ A hA hreg).graph : Set (L × L)) ↔ _
    rw [maximalHessian_graph K hν z₀ A hA hreg]
  run_tac do liftM (recordBoundary "ACTUAL_MINIMAL_MAXIMAL_AND_WEAK_GRAPH")
  have hn : n ≠ 0 := by exact_mod_cast hν.ne'
  have hwidth : 1 < (n : ℝ) * (b-a) :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mp ((le_max_left _ _).trans_lt hlarge)
  have hgap : 1 < (n : ℝ) * boundaryGap a b :=
    (div_lt_iff₀ (boundaryGap_pos ha hb)).mp ((le_max_right _ _).trans_lt hlarge)
  obtain ⟨q,ell,hq,hcompat⟩ := integer_interval_compatible_point hν ha hwidth
  let b₀ : Complement K := Classical.choice (complement_nonempty K)
  have hCompactQ : IsCompactOperator (nativeGraphValue K hν z₀ (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ))) :=
    nativeReferenceRationalGraphValue_isCompact K hn ell z₀ b₀ q hcompat
  have hDomReference := native_reference_minimal_domain_eq K hν z₀ ha hb
    homega (show (q : ℝ) ∈ Icc a b from ⟨hq.1.le,hq.2.le⟩) hgap
  have hDomCollar := native_collared_minimal_domain_eq_reference K hν z₀
    A hA hreg omega β hβ R hR hcollar
  have hCompact : IsCompactOperator (nativeGraphValue K hν z₀ A hA hreg) :=
    KnotHolonomy.Handoff20261011.NativeGraphCompactDomainTransfer.nativeGraphValue_compact_of_domain_le
      K hν z₀ A hA hreg (referenceConnection K (q : ℝ))
      (referenceConnection_mem_su2 K (q : ℝ)) (referenceConnection_contMDiff K (q : ℝ))
      (hDomReference.trans hDomCollar).symm.le hCompactQ
  run_tac do liftM (recordBoundary "ACTUAL_RATIONAL_REFERENCE_TRANSFER")
  have hCartanNonzero : cartan ≠ 0 := referenceStabilizerH_ne_zero K hν z₀ b₀
  have hCartanClosed : (cartan, (0 : L)) ∈ closedCompactHessianGraph K hν z₀ A hA hreg :=
    smoothParallel_mem_closedCompactHessianGraph K hν z₀ A hA hreg
      (referenceSmoothSection K) (original_constant_cartan_is_native_parallel K A hA α hDiag)
      1 (fun _ => referenceColor_norm)
  have hCartanGraph : (cartan, (0 : L)) ∈ T.graph := by
    change (cartan, (0 : L)) ∈ ((minimalHessian K hν z₀ A hA hreg).graph : Set (L × L))
    rw [minimalHessian_graph K hν z₀ A hA hreg]
    exact hCartanClosed
  have hCartanKernel : ∃ h : cartan ∈ T.domain, T ⟨cartan,h⟩ = 0 := by
    obtain ⟨u,hu,hTu⟩ := T.mem_graph_iff.mp hCartanGraph
    change (u : L) = cartan at hu
    have hd : cartan ∈ T.domain := hu ▸ u.property
    have hu' : (⟨cartan,hd⟩ : T.domain) = u := Subtype.ext hu.symm
    exact ⟨hd, (congrArg T hu').trans hTu⟩
  run_tac do liftM (recordBoundary "ORIGINAL_NONZERO_CARTAN_IN_KERNEL")
  let G := nativeClosedGraph K hν z₀ A hA hreg
  have hCompactG :
      IsCompactOperator (KnotHolonomy.Handoff20261011.ClosedGraphCompactRange.closedGraphValue G) :=
    hCompact
  obtain ⟨C,hC,hEstimate⟩ :=
    KnotHolonomy.Handoff20261011.ClosedGraphCompactRange.closedGraph_orthogonal_coercive G hCompactG
  have hη : 0 < C⁻¹ := inv_pos.mpr hC
  exact ⟨hAdj,hMax,hCompact,hWeak,hCartanNonzero,hCartanKernel,
    C⁻¹,hη,orthogonal_gap_from_closed_graph_bound T G rfl C hC hEstimate,
    admissible_fraction_of_gap C⁻¹ hη⟩

run_cmd recordBoundary "ACTUAL_HESSIAN_AND_ADMISSIBLE_CAP_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.NativeDiagonalEndHessianGapAndWeight
