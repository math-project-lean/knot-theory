import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionR6
import KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementationR1
import KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianStabilizer
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention
import KnotHolonomy.Dots.Development.FlatCorrespondence.AbelianFlatRealization
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeBoundedGraphApproximation
import KnotHolonomy.Dots.Development.FixedConeFamilyBridge.NativeReferenceCompactness
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollaredCommonDomain
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarReference
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeZeroFormL2

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry ManifoldConnections ReferenceConnection KnotHolonomy.Analysis.SU2AngularConnection
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarGapPersistsAtBothActualEnds

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix.GraphGap
open KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Analysis.SU2BoundaryPlane
open FixedConeBridge FixedConeFamilyBridge BoundaryTransport FlatCorrespondence RepresentationDeformation
open KnotHolonomy.Dots.Development.SmoothTorusDescent

section Boundary
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] coreFiber_topologicalAddGroup coreFiber_continuousSMul

variable (L : Representative)
    (B : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection L)

/-- A closed restriction in the original value space: no zero-output assumption. -/
private def scalarGraph {ν : ℝ} (hν : 0 < ν) (z₀ : Circle) :
    ClosedSubmodule ℝ (FixedCone.H L ν × FixedCone.H L ν) :=
  ⟨(minimalHessian L hν z₀ B.val B.property.1 B.property.2).graph ⊓
    (LinearMap.ker ((scalarProjectionH L ν).toLinearMap - LinearMap.id)).comap
      (LinearMap.fst ℝ (FixedCone.H L ν) (FixedCone.H L ν)), by
    have hc : IsClosed {g : FixedCone.H L ν × FixedCone.H L ν |
        scalarProjectionH L ν g.1 - g.1 = 0} :=
      isClosed_eq (((scalarProjectionH L ν).continuous.comp continuous_fst).sub
        continuous_fst) continuous_const
    have hd : IsClosed (((minimalHessian L hν z₀ B.val B.property.1 B.property.2).graph) :
        Set (FixedCone.H L ν × FixedCone.H L ν)) :=
      minimalHessian_isClosed L hν z₀ B.val B.property.1 B.property.2
    exact hd.inter hc⟩

/-- Only the original common-domain and reference compactness theorems are needed. -/
private theorem scalarCompact {ν : ℕ} (hν : 0 < (ν : ℝ)) (z₀ : Circle)
    (ell : ℕ) (omega : ℝ) (he : (ν : ℝ) * omega = (ell : ℝ))
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hs : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2))
    (R : ℝ) (hR : 0 < R) (hn : NativeCollarNormalForm L B.val omega β R) :
    IsCompactOperator (closedGraphValue (scalarGraph L B hν z₀)) := by
  let q : ℚ := (ell : ℚ) / ν
  have hq : (q : ℝ) = omega := by
    dsimp [q]
    push_cast
    apply (div_eq_iff hν.ne').mpr
    rw [mul_comm, he]
  have hc := nativeReferenceRationalGraphValue_isCompact L
    (Nat.ne_of_gt (Nat.cast_pos.mp hν)) ell z₀
    (Classical.choice (complement_nonempty L)) q (by rw [hq, he])
  rw [hq] at hc
  have hD := native_collared_minimal_domain_eq_reference L hν z₀
    B.val B.property.1 B.property.2 omega β hs R hR hn
  obtain ⟨C,hC₁,hC⟩ := native_collared_reference_graph_norm_equiv L hν z₀
    B.val B.property.1 B.property.2 omega β hs R hR hn
  obtain ⟨S, hS, hsub⟩ := hc.image_closedBall_subset_compact C
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (closedGraphValue (scalarGraph L B hν z₀)).toLinearMap (show (0:ℝ) < 1 by norm_num)).mpr
  refine ⟨S, hS, ?_⟩
  rintro _ ⟨g,hg,rfl⟩
  apply hsub
  let d := minimalHessian L hν z₀ B.val B.property.1 B.property.2
  let d₀ := minimalHessian L hν z₀ (referenceConnection L omega)
    (referenceConnection_mem_su2 L omega) (referenceConnection_contMDiff L omega)
  have hgr : (g.val.1, g.val.2) ∈ d.graph := g.property.1
  have hx : g.val.1 ∈ d.domain := LinearPMap.mem_domain_of_mem_graph hgr
  have hx₀ : g.val.1 ∈ d₀.domain := by
    change _ ∈ (minimalHessian L hν z₀ (referenceConnection L omega)
      (referenceConnection_mem_su2 L omega) (referenceConnection_contMDiff L omega)).domain
    rw [hD]
    exact hx
  have hsnd : g.val.2 = d ⟨g.val.1,hx⟩ := (LinearPMap.image_iff hx).mpr hgr
  refine ⟨⟨(g.val.1, d₀ ⟨g.val.1,hx₀⟩), d₀.mem_graph ⟨_,hx₀⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hg ⊢
  change max ‖g.val.1‖ ‖g.val.2‖ ≤ 1 at hg
  change max ‖g.val.1‖ ‖d₀ ⟨g.val.1,hx₀⟩‖ ≤ C
  apply (hC g.val.1 hx hx₀).1.trans
  rw [hsnd] at hg
  exact (mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ C)).trans (by simp)

/-- The longitudinal term vanishes on the actual meridian because its first coordinate
is constant. We have not assumed the meridional holonomy or commutation. -/
private theorem meridianAgreement (omega : ℝ)
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ) (hc : NativeCollarNormalForm L B.val omega β R)
    (r : ℝ) (hr : 0 < r) (hrT : r < tubeRadius L) (hrR : r < R)
    (hri : r < innerRadius L) (s : Circle) (t : ℝ) :
    B.val (meridianCurve L r hr hrT s t)
      (realCurveTangent (𝓡 3) (meridianCurve L r hr hrT s) t) =
      referenceConnection L omega (meridianCurve L r hr hrT s t)
        (realCurveTangent (𝓡 3) (meridianCurve L r hr hrT s) t) := by
  let f := radialSource r ∘ (planeToTorus ∘ meridianPlaneLift s)
  have hfr : ∀ t, ‖(f t).2‖ = r := by
    intro y
    exact (radialSource_norm r _).trans (abs_of_pos hr)
  let γ : ℝ → nativeTubeSourceOpen L :=
    fun y => ⟨f y, by
      constructor
      · change ‖(f y).2‖ < tubeRadius L
        rwa [hfr]
      · exact norm_pos_iff.mp (by rw [hfr]; exact hr)⟩
  let inc : nativeTubeSourceOpen L → Source := fun y => y.val
  have hd : ContMDiff 𝓘(ℝ,ℝ) sourceModel ∞ (inc ∘ γ) :=
    (radialSource_contMDiff r).comp
      (planeToTorus_contMDiff.comp (meridianPlaneLift_contDiff s).contMDiff)
  have hg : ContMDiff 𝓘(ℝ,ℝ) sourceModel ∞ γ :=
    (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen L) _).mp hd
  have hgd := (hg t).mdifferentiableAt (by simp)
  let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  let u := mfderiv 𝓘(ℝ, ℝ) sourceModel γ t v
  have hlong : (Prod.fst ∘ (inc ∘ γ)) = (fun _ : ℝ => s) := by
    funext y
    change (planeToTorus (meridianPlaneLift s y)).1 = s
    rw [planeToTorus_meridianPlaneLift]
  have hz : mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (Prod.fst ∘ (inc ∘ γ)) t = 0 := by
    rw [hlong, mfderiv_const]
  have hinc : ContMDiff sourceModel sourceModel ∞ inc := contMDiff_subtype_val
  rw [mfderiv_comp t mdifferentiableAt_fst ((hd t).mdifferentiableAt (by simp)),
    mfderiv_fst, mfderiv_comp t ((hinc (γ t)).mdifferentiableAt (by simp)) hgd] at hz
  have hu : (nativeTubeSourceDerivativeEquiv L (γ t) u).1 = 0 :=
    congrArg (fun T => T v) hz
  have ht : realCurveTangent (𝓡 3) (meridianCurve L r hr hrT s) t =
      mfderiv sourceModel (𝓡 3) (nativeTubeParam L) (γ t) u := by
    change mfderiv 𝓘(ℝ,ℝ) (𝓡 3) (nativeTubeParam L ∘ γ) t v = _
    rw [mfderiv_comp t ((nativeTubeParam_contMDiff L (γ t)).mdifferentiableAt (by simp)) hgd]
    rfl
  rw [ht]
  change nativeTubeMatrixPullback L B.val (γ t) u =
    nativeTubeMatrixPullback L (referenceConnection L omega) (γ t) u
  rw [hc (γ t) ((hfr t).trans_lt hrR) u,
    native_reference_normalForm L omega (γ t) ((hfr t).trans_lt hri) u, hu]
  simp

private theorem scalarLine {ν : ℝ} (hν : 0 < ν) (z₀ : Circle)
    (omega : ℝ) (ho : 0 < omega) (hu : omega < 1 / 2)
    (hflat : ∀ p, complementCurvature L B.val p = 0)
    (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (R : ℝ) (hR : 0 < R) (hc : NativeCollarNormalForm L B.val omega β R)
    (x y : FixedCone.H L ν)
    (hx : x ∈ closedGraphValueKernel (scalarGraph L B hν z₀))
    (hy : y ∈ closedGraphValueKernel (scalarGraph L B hν z₀))
    (hne : x ≠ 0) : ∃ a : ℝ, y = a • x := by
  classical
  let r := min R (innerRadius L) / 2
  have hr : 0 < r := half_pos (lt_min hR (innerRadius_pos L))
  have hlt : r < min R (innerRadius L) := half_lt_self (lt_min hR (innerRadius_pos L))
  have hrR : r < R := hlt.trans_le (min_le_left _ _)
  have hri : r < innerRadius L := hlt.trans_le (min_le_right _ _)
  have hrT : r < tubeRadius L := by
    unfold innerRadius at hri
    linarith
  let b := meridianCurve L r hr hrT z₀ 0
  let ρ := complementFlatHolonomy L B.val B.property.1 B.property.2 hflat b
  let μ := FundamentalGroup.fromPath ⟦positiveNormalMeridianLoop L r hr hrT z₀⟧
  have hμ : ρ μ = KnotHolonomy.Family.SU2Characters.meridian (2 * Real.pi * omega) :=
    (complementFlatHolonomy_positiveMeridian L B.val B.property.1 B.property.2
      hflat omega r hr hrT hri.le z₀
      (meridianAgreement L B omega β R hc r hr hrT hrR hri z₀)).trans
      (meridian_positiveDeckHolonomy omega).symm
  have hsin : Real.sin (2 * Real.pi * omega) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos, mul_pos Real.pi_pos (sub_pos.mpr hu)])).ne'
  obtain ⟨radii,pts,D,hgeom⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.fixed_geometry_exists L z₀
  obtain ⟨equiv,_⟩ :=
    KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction.actual_scalar_H0_equivalence_basepoint
      L hν z₀ B.val B.property.1 B.property.2 hflat b radii pts D (fun _ => 1) hgeom
  let F := equiv.trans (groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv
  let T := minimalHessian L hν z₀ B.val B.property.1 B.property.2
  let Z := T.ker ⊓ LinearMap.ker ((scalarProjectionH L ν).toLinearMap - LinearMap.id)
  have hZ : ∀ v ∈ closedGraphValueKernel (scalarGraph L B hν z₀), v ∈ Z := by
    intro v hv
    have hg : (v,0) ∈ scalarGraph L B hν z₀ := hv
    refine ⟨?_, hg.2⟩
    obtain ⟨w,hw,hw0⟩ := (LinearPMap.mem_graph_iff T).mp hg.1
    exact (LinearPMap.mem_ker_iff (f := T)).mpr ⟨w, hw.symm, hw0⟩
  have hfix : ∀ v : Z, ∃ a : ℝ, (F v).val = a • diagonalLie := by
    intro v
    have he := (F v).property μ
    change adjointLinear (ρ μ) (F v).val = (F v).val at he
    rw [hμ] at he
    exact (adjoint_meridian_fixed_iff _ hsin _).mp he
  let X : Z := ⟨x,hZ x hx⟩
  let Y : Z := ⟨y,hZ y hy⟩
  obtain ⟨a,ha⟩ := hfix X
  obtain ⟨d,hd⟩ := hfix Y
  have hane : a ≠ 0 := by
    intro ha0
    have he : F X = F 0 := by
      rw [map_zero]
      apply Subtype.ext
      rw [ha,ha0,zero_smul]
      rfl
    exact hne (congrArg Subtype.val (F.injective he))
  refine ⟨d / a, ?_⟩
  have hsub : Y = (d / a) • X := by
    apply F.injective
    rw [map_smul]
    apply Subtype.ext
    change (F Y).val = (d / a) • (F X).val
    rw [hd, ha, smul_smul, div_mul_cancel₀ d hane]
  exact congrArg Subtype.val hsub

private theorem actualScalarPair {ν : ℝ} (hν : 0 < ν) (z₀ : Circle)
    (η : ConeSmoothSection L HilbertSU2)
    (hη : NativeMemL2 L ν z₀ (nativeZeroForm L η))
    (ha : NativeMemL2 L ν z₀
      (fun p => (0,-hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 η p)))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖η p‖ ≤ M) :
    (toH L ν z₀ (nativeZeroForm L η) hη, toH L ν z₀
      (fun p => (0,-hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 η p)) ha) ∈
      scalarGraph L B hν z₀ := by
  obtain ⟨M,hM,hb⟩ := hb
  let u : SmoothExtended L := (η,0)
  let T := minimalHessian L hν z₀ B.val B.property.1 B.property.2
  have hE : smoothNativeField L
      (nativeConeExtendedHessian L hν.ne' z₀ B.val B.property.1 B.property.2 u) =
      (fun p => (0,-hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 η p)) := by
    unfold u
    rw [nativeConeExtendedHessian_gauge]
    rfl
  constructor
  · have hOut : NativeMemL2 L ν z₀ (smoothNativeField L
        (nativeConeExtendedHessian L hν.ne' z₀ B.val B.property.1 B.property.2 u)) := by
      rw [hE]
      exact ha
    obtain ⟨hd,hdv⟩ := boundedInner_smooth_minimal_domain L hν z₀ B.val B.property.1
      B.property.2 u hη hOut M hM (by
        intro p hp
        change ‖fieldCoordinates L ν z₀ (nativeZeroForm L η) p‖ ≤ M
        rw [nativeZeroForm_coordinates]
        exact (zeroFormInclusion_norm _).trans_le (hb p hp))
    apply (LinearPMap.image_iff hd).mp
    refine Eq.trans ?_ hdv.symm
    apply (toH_eq_iff L hν.ne' z₀ _ _ _ _).mpr
    exact Eventually.of_forall (fun p => congrFun hE.symm p)
  · change scalarProjectionH L ν (toH L ν z₀ (nativeZeroForm L η) hη) -
      (toH L ν z₀ (nativeZeroForm L η) hη) = 0
    apply sub_eq_zero.mpr
    rw [scalarProjectionH_toH]
    apply (toH_eq_iff L hν.ne' z₀ _ _ _ _).mpr
    exact Eventually.of_forall (fun _ => rfl)

end Boundary

/-- The rank bound is used only on the original scalar graph. Orthogonality to a
perturbed direction is not assumed to be orthogonality to the limiting kernel. -/
private theorem twoDirections {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : ClosedSubmodule ℝ (V × V))
    (line : ∀ x ∈ closedGraphValueKernel G, ∀ y ∈ closedGraphValueKernel G, x ≠ 0 → ∃ c : ℝ, y = c • x)
    (C : ℝ) (hC : 0 < C)
    (gap : ∀ g : G, g.val.1 ∈ (closedGraphValueKernel G).toSubmoduleᗮ →
      ‖g.val.1‖ ≤ C * ‖g.val.2‖)
    (x y dx dy a : V) (hx : (x,dx) ∈ G) (hy : (y,dy) ∈ G)
    (hxy : ⟪x,y⟫_ℝ = 0) (hypos : 0 < ‖y‖)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : C * ε ≤ 1 / 2)
    (hdy : ‖dy‖ ≤ ε * ‖y‖)
    (hd : ∀ c : ℝ, ‖dx + c • dy - a‖ ≤ ε * ‖x + c • y‖) :
    ‖x‖ ≤ 2 * C * ‖a‖ := by
  let Z := (closedGraphValueKernel G).toSubmodule
  have hny : y ∉ Zᗮ := by
    intro h
    have h0 : ‖y‖ ≤ C * ‖dy‖ := gap ⟨(y,dy),hy⟩ h
    have h1 := h0.trans (mul_le_mul_of_nonneg_left hdy hC.le)
    rw [← mul_assoc] at h1
    exact (not_le.mpr (mul_lt_of_lt_one_left hypos
      (lt_of_le_of_lt hsmall (by norm_num)))) h1
  rw [Z.mem_orthogonal] at hny
  push_neg at hny
  obtain ⟨k,hk,hky⟩ := hny
  have hk0 : k ≠ 0 := by
    intro h0
    exact hky (by rw [h0,inner_zero_left])
  let c := -⟪k,x⟫_ℝ / ⟪k,y⟫_ℝ
  have hor : x + c • y ∈ Zᗮ := by
    apply (Z.mem_orthogonal _).mpr
    intro v hv
    obtain ⟨d,hd⟩ := line k hk v hv hk0
    rw [hd,real_inner_smul_left,inner_add_right,real_inner_smul_right,
      show c * ⟪k,y⟫_ℝ = -⟪k,x⟫_ℝ from div_mul_cancel₀ _ hky,add_neg_cancel,mul_zero]
  have hr : ‖x‖ ≤ ‖x + c • y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,real_inner_smul_right,hxy]
    nlinarith [sq_nonneg ‖c • y‖]
  have hpair : (x + c • y, dx + c • dy) ∈ G :=
    G.toSubmodule.add_mem hx (G.toSubmodule.smul_mem c hy)
  have hg : ‖x + c • y‖ ≤ C * ‖dx + c • dy‖ :=
    gap ⟨(x + c • y,dx + c • dy),hpair⟩ hor
  have hn : ‖dx + c • dy‖ ≤ ε * ‖x + c • y‖ + ‖a‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add (hd c) le_rfl)
  have hk' := hg.trans (mul_le_mul_of_nonneg_left hn hC.le)
  rw [mul_add,← mul_assoc] at hk'
  linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (x + c • y))]

theorem the_same_both_actual_end_scalar_graphs_have_their_perturbed_gap :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega β R) →
  ∃ C : ℝ, 0 < C ∧ ∀ e : Bool,
    let L := ASDGeometry.endKnot (K := K) e
    let B := S.boundary e
    ∀ (η j : ConeSmoothSection L HilbertSU2)
      (A : TangentMatrixForm (𝓡 3) (M := Complement L)) (hA : ∀ p v, A p v ∈ su2),
      let outB : ConeSmoothSection L HilbertSU2 → NativeField L :=
        fun u p => (0, -hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 u p)
      let outA : ConeSmoothSection L HilbertSU2 → NativeField L :=
        fun u p => (0, -hilbertNativeAdjointConnection (𝓡 3) A hA u p)
      ∀ (hη : NativeMemL2 L ν z₀ (nativeZeroForm L η))
        (hj : NativeMemL2 L ν z₀ (nativeZeroForm L j))
        (hBη : NativeMemL2 L ν z₀ (outB η)) (hBj : NativeMemL2 L ν z₀ (outB j))
        (hAη : NativeMemL2 L ν z₀ (outA η)) (hAj : NativeMemL2 L ν z₀ (outA j)),
        let x := toH L ν z₀ (nativeZeroForm L η) hη
        let y := toH L ν z₀ (nativeZeroForm L j) hj
        let dx := toH L ν z₀ (outB η) hBη
        let dy := toH L ν z₀ (outB j) hBj
        let a := toH L ν z₀ (outA η) hAη
        let b := toH L ν z₀ (outA j) hAj
        (∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖η p‖ ≤ M) →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖j p‖ ≤ M) →
        ⟪x,y⟫_ℝ = 0 → 0 < ‖y‖ →
        (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA j p = 0) →
        ∀ ε : ℝ, 0 ≤ ε → C * ε ≤ 1 / 2 →
        (∀ s c : ℝ, ‖(s • dx + c • dy) - (s • a + c • b)‖ ≤ ε * ‖s • x + c • y‖) →
        ‖x‖ ≤ 2 * C * ‖a‖
    := by
  classical
  intro K disk ν omega S ell z₀ hν he ho hu hflat hcollar
  let G := fun e : Bool => scalarGraph (ASDGeometry.endKnot (K := K) e) (S.boundary e) hν z₀
  have hpair : ∀ e : Bool, ∃ C : ℝ, 0 < C ∧ ∀ g : G e,
      g.val.1 ∈ (closedGraphValueKernel (G e)).toSubmoduleᗮ →
        ‖g.val.1‖ ≤ C * ‖g.val.2‖ := by
    intro e
    obtain ⟨β,R,hs,hR,hc⟩ := hcollar e
    exact closedGraph_orthogonal_coercive (G e)
      (scalarCompact _ (S.boundary e) hν z₀ ell omega he β hs R hR hc)
  choose C hC hgap using hpair
  let M := max (C false) (C true)
  have hM : 0 < M := lt_of_lt_of_le (hC false) (le_max_left _ _)
  refine ⟨M,hM,?_⟩
  intro e L B η j A hA outB outA hη hj hBη hBj hAη hAj x y dx dy a b hx hy hxy hypos hj0 ε hε hsmall hd
  have hle : C e ≤ M := by
    cases e
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hb : b = 0 := by
    apply Lp.ext
    filter_upwards [toH_ae L ν z₀ (outA j) hAj, Lp.coeFn_zero SU2OneForm.RealForm 2 (patchedConeMeasure L ν)] with p hp h0
    refine hp.trans (Eq.trans ?_ h0.symm)
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [outA,fieldCoordinates,fiberCoordinates,hj0]
  have hf : ∀ p, complementCurvature L B.val p = 0 := by
    intro p
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    exact hflat e p u v
  obtain ⟨β,R,_,hR,hc⟩ := hcollar e
  refine twoDirections (G e)
    (fun r hr s hs => scalarLine L B hν z₀ omega ho hu hf β R hR hc r s hr hs) M hM
    (fun g hg => (hgap e g hg).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))
    x y dx dy a (actualScalarPair L B hν z₀ η hη hBη hx)
    (actualScalarPair L B hν z₀ j hj hBj hy) hxy hypos ε hε hsmall ?_ ?_
  · simpa only [hb,zero_smul,one_smul,zero_add,sub_zero] using hd 0 1
  · intro c
    simpa only [hb,one_smul,smul_zero,add_zero] using hd 1 c

end KnotHolonomy.ProofExecution20261113.OriginalScalarGapPersistsAtBothActualEnds
