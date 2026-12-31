import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261113.OriginalTheSplitDirectionAndTheScalarRowReadExactlyThisAxis

noncomputable section
open Set Function Filter Manifold MeasureTheory Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development SphereIntegration GaugeGeometry ManifoldConnections
open ReferenceConnection SingularAnalysis SingularAnalysis.FixedCone FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1510000000
set_option maxRecDepth 183000
set_option synthInstance.maxHeartbeats 6700000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalIntegerCompatibilityAlreadySuppliesBothActualEndGaps

universe u

section Details
attribute [local instance] KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

private theorem compatible_graph (K : Representative) (R : FloerPerturbations.SmoothConnection K)
    (ν : ℕ) (hν : 0 < (ν : ℝ)) (z : Circle) (q : ℚ) (ell : ℕ)
    (hcompat : (ν : ℝ) * (q : ℝ) = (ell : ℝ))
    (θ : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hθ : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 1) Circle => θ t.proj t.2))
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hcollar : NativeCollarNormalForm K R.val q θ r₀) :
    (minimalHessian K hν z R.val R.property.1 R.property.2).adjoint =
      minimalHessian K hν z R.val R.property.1 R.property.2 ∧
    IsCompactOperator (nativeGraphValue K hν z R.val R.property.1 R.property.2) := by
  classical
  have hν₀ : ν ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp hν)
  let p := Classical.choice (complement_nonempty K)
  constructor
  · have href := native_reference_rational_minimal_eq_maximal K hν₀ ell z p q hcompat
    have heq := (native_collared_minimal_eq_maximal_iff_reference K hν z R.val
      R.property.1 R.property.2 q θ hθ r₀ hr₀ hcollar).mpr href
    exact (native_minimalHessian_adjoint_eq_maximal K hν z R.val
      R.property.1 R.property.2).trans heq.symm
  have href := nativeReferenceRationalGraphValue_isCompact K hν₀ ell z p q hcompat
  have hdomain := native_collared_minimal_domain_eq_reference K hν z R.val
    R.property.1 R.property.2 q θ hθ r₀ hr₀ hcollar
  obtain ⟨C, hC, hcmp⟩ := native_collared_reference_graph_norm_equiv K hν z R.val
    R.property.1 R.property.2 q θ hθ r₀ hr₀ hcollar
  obtain ⟨S, hS, hsub⟩ := href.image_closedBall_subset_compact C
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (nativeGraphValue K hν z R.val R.property.1 R.property.2).toLinearMap zero_lt_one).mpr
  refine ⟨S, hS, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  apply hsub
  let D := minimalHessian K hν z R.val R.property.1 R.property.2
  let Dq := minimalHessian K hν z (referenceConnection K q)
    (referenceConnection_mem_su2 K q) (referenceConnection_contMDiff K q)
  have hx : g.val.1 ∈ D.domain := LinearPMap.mem_domain_of_mem_graph g.property
  have hxq : g.val.1 ∈ Dq.domain := by
    rw [hdomain]
    exact hx
  have hout : g.val.2 = D ⟨g.val.1, hx⟩ := (LinearPMap.image_iff hx).mpr g.property
  refine ⟨⟨(g.val.1, Dq ⟨g.val.1, hxq⟩), Dq.mem_graph ⟨_, hxq⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hg ⊢
  change max ‖g.val.1‖ ‖g.val.2‖ ≤ 1 at hg
  change max ‖g.val.1‖ ‖Dq ⟨g.val.1, hxq⟩‖ ≤ C
  apply (hcmp g.val.1 hx hxq).1.trans
  rw [hout] at hg
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hg (zero_le_one.trans hC)

private theorem compact_gap (K : Representative) (R : FloerPerturbations.SmoothConnection K)
    (n : ℕ) (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hcpt : IsCompactOperator (nativeGraphValue K hnu z₀ R.val R.property.1 R.property.2)) :
    let T := minimalHessian K hnu z₀ R.val R.property.1 R.property.2
    ∃ eta : ℝ, 0 < eta ∧ ∀ u : T.domain,
      (∀ v : T.domain, T v = 0 → inner ℝ (u : H K (n : ℝ)) (v : H K (n : ℝ)) = 0) →
      eta * ‖(u : H K (n : ℝ))‖ ≤ ‖T u‖ := by
  intro T
  let G := nativeClosedGraph K hnu z₀ R.val R.property.1 R.property.2
  have hc : IsCompactOperator (GraphGap.closedGraphValue G) := hcpt
  obtain ⟨C, hC, hbound⟩ := GraphGap.closedGraph_orthogonal_coercive G hc
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
  intro u hu
  let g : G := ⟨((u : H K (n : ℝ)), T u), T.mem_graph u⟩
  have horth : g.val.1 ∈ (GraphGap.closedGraphValueKernel G).toSubmoduleᗮ := by
    intro k hk
    have hkg : (k, (0 : H K (n : ℝ))) ∈ T.graph := hk
    obtain ⟨v, hv, hTv⟩ := T.mem_graph_iff.mp hkg
    have h := hu v hTv
    exact (real_inner_comm _ _).trans (by simpa only [hv] using h)
  have h := hbound g horth
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hC.le)).trans_eq
    (by simp only [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]; rfl)


open KnotHolonomy.Analysis.SU2AngularConnection hiding H
open KnotHolonomy.Analysis.SU2BoundaryPlane
local notation "Hmat" => KnotHolonomy.Analysis.SU2AngularConnection.H
open SU2HilbertTrace
attribute [local instance] nativeSU2Module

private theorem cartan_kernel (K : Representative) (B : FloerPerturbations.SmoothConnection K)
    (n : ℕ) (hnu : 0 < (n : ℝ)) (z₀ : Circle)
    (hAb : ∀ p v, ∃ t : ℝ, B.val p v = t • BoundaryModel.generator) :
    let T := minimalHessian K hnu z₀ B.val B.property.1 B.property.2
    ∃ z : T.domain, T z = 0 ∧ (z : H K (n : ℝ)) ≠ 0 := by
  intro T
  have hpar (p : Complement K) :
      hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 (referenceSmoothSection K) p = 0 := by
    ext v
    change hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1
      (fun _ => toActual.symm (⟨Hmat, H_mem_su2⟩ : su2)) p v = 0
    rw [hilbertNativeAdjointConnection_fromActual (𝓡 3) _ _ _ p v mdifferentiableAt_const]
    have hz : nativeAdjointConnection (𝓡 3) B.val B.property.1
        (fun _ => (⟨Hmat, H_mem_su2⟩ : su2)) p v = 0 := by
      rw [nativeAdjointConnection_apply]
      simp only [mvfderiv_const, zero_apply, zero_add]
      apply Subtype.ext
      change B.val p v * Hmat - Hmat * B.val p v = 0
      obtain ⟨r, hr⟩ := hAb p v
      change B.val p v = r • Hmat at hr
      rw [hr]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_self]
    rw [hz, map_zero]
  have hg := smoothParallel_mem_closedCompactHessianGraph K hnu z₀ B.val B.property.1 B.property.2
    (referenceSmoothSection K) hpar 1 (fun _ => referenceColor_norm)
  have hgraph : (referenceStabilizerH K hnu z₀, 0) ∈ T.graph := by
    change (referenceStabilizerH K hnu z₀, 0) ∈
      ((minimalHessian K hnu z₀ B.val B.property.1 B.property.2).graph :
        Set (H K (n : ℝ) × H K (n : ℝ)))
    rw [minimalHessian_graph]
    exact hg
  obtain ⟨v, hv, hTv⟩ := T.mem_graph_iff.mp hgraph
  exact ⟨v, hTv, fun hz => referenceStabilizerH_ne_zero K hnu z₀
    (Classical.choice (complement_nonempty K)) (hv.symm.trans hz)⟩

end Details

theorem integer_compatibility_already_supplies_both_actual_end_gaps :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  ∀ hν : 0 < (ν : ℝ), (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
    (∀ side : Bool, ∀ p v, ∃ t : ℝ, (S₀.boundary side).val p v = t • BoundaryModel.generator) →
  ∀ zEnd : Bool → Circle, ∃ ηEnd : Bool → ℝ,
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S₀.boundary e).val (S₀.boundary e).property.1 (S₀.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (True ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0)) := by
  classical
  intro K disk ν omega S₀ ell _z₀ hν he _hω _hu _hflat hcollar hAb zEnd
  let q : ℚ := (ell : ℚ) / (ν : ℚ)
  have hq : (q : ℝ) = omega := by
    simp only [q, Rat.cast_div, Rat.cast_natCast]
    exact (div_eq_iff hν.ne').mpr (he.symm.trans (mul_comm _ _))
  have hcompat : (ν : ℝ) * (q : ℝ) = (ell : ℝ) := by rw [hq, he]
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e
  let EndT := fun e : Bool => minimalHessian (EndK e) hν (zEnd e)
    (S₀.boundary e).val (S₀.boundary e).property.1 (S₀.boundary e).property.2
  have hboth (e : Bool) : (EndT e).adjoint = EndT e ∧
      IsCompactOperator (nativeGraphValue (EndK e) hν (zEnd e)
        (S₀.boundary e).val (S₀.boundary e).property.1 (S₀.boundary e).property.2) := by
    obtain ⟨β, R, hβ, hR, hc⟩ := hcollar e
    apply compatible_graph (EndK e) (S₀.boundary e) ν hν (zEnd e) q ell hcompat β hβ R hR
    rw [hq]
    exact hc
  have hgap (e : Bool) := compact_gap (EndK e) (S₀.boundary e) ν hν (zEnd e) (hboth e).2
  refine ⟨fun e => Classical.choose (hgap e), fun e => ?_⟩
  obtain ⟨hη, hbound⟩ := Classical.choose_spec (hgap e)
  refine ⟨(hboth e).1, hη, hbound, ?_⟩
  exact ⟨fun _ => cartan_kernel (EndK e) (S₀.boundary e) ν hν (zEnd e) (hAb e),
    fun _ => trivial⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S₀ : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  ∀ hν : 0 < (ν : ℝ), (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S₀.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S₀.boundary e).val omega β R) →
    (∀ side : Bool, ∀ p v, ∃ t : ℝ, (S₀.boundary side).val p v = t • BoundaryModel.generator) →
  ∀ zEnd : Bool → Circle, ∃ ηEnd : Bool → ℝ,
  let EndK := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let EndH := fun e : Bool => KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H (EndK e) (ν : ℝ);
  let EndT := fun e : Bool =>
    KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian
      (EndK e) hν (zEnd e) (S₀.boundary e).val (S₀.boundary e).property.1 (S₀.boundary e).property.2;
  (∀ e : Bool,
    (EndT e).adjoint = EndT e ∧ 0 < ηEnd e ∧
    (∀ u : (EndT e).domain,
      (∀ z : (EndT e).domain, EndT e z = 0 → inner ℝ (u : EndH e) (z : EndH e) = 0) →
      ηEnd e * ‖(u : EndH e)‖ ≤ ‖EndT e u‖) ∧
    (True ↔ ∃ z : (EndT e).domain, EndT e z = 0 ∧ (z : EndH e) ≠ 0)) := integer_compatibility_already_supplies_both_actual_end_gaps.{u}

end KnotHolonomy.ProofExecution20261113.OriginalIntegerCompatibilityAlreadySuppliesBothActualEndGaps
