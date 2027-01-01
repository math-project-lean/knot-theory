import KnotHolonomy.ContractRevision20261030.WeakTransposeTimeEnergy
import KnotHolonomy.ContractRevision20261030.ActualBoundarySmallShiftGap

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY until the exact unchanged kernel-on receipt passes.

The existing actual boundary self-adjointness supplies maximality of
the SAME closed graph and every real scalar shift. The already verified
fixed-geometry small-shift gap then controls compact-time distributional
transpose solutions, without a separate rough graph or time derivative
assumption. Both end signs and both scalar-shift signs are retained.

This is the exact end analytic receiver. Identifying the actual original
four-dimensional adjoint-kernel target with its signed weak end tests
remains a physical caller obligation, not a final-contract input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped Topology InnerProductSpace LinearPMap ContDiff

namespace KnotHolonomy.ContractRevision20261030.ActualBoundaryTransposeTimeEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030
open ClosedGraphSmallShift ActualBoundarySmallShiftGap ActualBoundaryNativeSelfAdjoint
open WeakTransposeTimeEnergy

section Graph
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem shiftedGraph_maximal
    (G : Submodule ℝ (E × E))
    (hmax : ∀ a b : E,
      (∀ v w : E, (v,w) ∈ G → inner ℝ b v = inner ℝ a w) → (a,b) ∈ G)
    (s : ℝ) (a b : E)
    (h : ∀ v w : E, (v,w) ∈ shiftedGraph G s → inner ℝ b v = inner ℝ a w) :
    (a,b) ∈ shiftedGraph G s := by
  change (a,b+s • a) ∈ G
  apply hmax
  intro v w hvw
  have hvw' : (v,w-s • v) ∈ shiftedGraph G s := by
    change (v,(w-s • v)+s • v) ∈ G
    simpa only [sub_add_cancel] using hvw
  have he := h v (w-s • v) hvw'
  simp only [inner_sub_right,real_inner_smul_right] at he
  simp only [inner_add_left,real_inner_smul_left]
  linarith

private theorem selfAdjointGraph_maximal
    (T : E →ₗ.[ℝ] E) (hdense : Dense (T.domain : Set E)) (hself : IsSelfAdjoint T)
    (a b : E)
    (h : ∀ v w : E, (v,w) ∈ T.graph → inner ℝ b v = inner ℝ a w) :
    (a,b) ∈ T.graph := by
  have hsame : T.graph.adjoint = T.graph := by
    rw [← LinearPMap.adjoint_graph_eq_graph_adjoint hdense,
      LinearPMap.isSelfAdjoint_def.mp hself]
  rw [← hsame,Submodule.mem_adjoint_iff]
  intro v w hvw
  change inner ℝ w a - inner ℝ v b = 0
  apply sub_eq_zero.mpr
  calc
    inner ℝ w a = inner ℝ a w := real_inner_comm _ _
    _ = inner ℝ b v := (h v w hvw).symm
    _ = inner ℝ v b := real_inner_comm _ _
end Graph

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

abbrev actualBoundaryShiftedGraph (circle0 : Circle) (side : Bool) (s : ℝ) :=
  shiftedGraph
    (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
      (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
      (S.boundary side).property.1 (S.boundary side).property.2).graph s

/-- Maximality comes from the already completed original self-adjointness;
it is not an extra premise on the physical four-dimensional problem. -/
theorem actualBoundaryShiftedGraph_maximal (circle0 : Circle) (side : Bool) (s : ℝ)
    (a b : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (h : ∀ v w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
      (v,w) ∈ actualBoundaryShiftedGraph S hS circle0 side s →
        inner ℝ b v = inner ℝ a w) :
    (a,b) ∈ actualBoundaryShiftedGraph S hS circle0 side s := by
  apply shiftedGraph_maximal _ ?_ s a b h
  intro x y hxy
  exact selfAdjointGraph_maximal _ (nativeClosedConeHessian_dense_domain _ _ _ _ _ _)
    (actualNativeClosedConeHessian_selfAdjoint S hS circle0 side) x y hxy

/-- The geometry chooses epsilon before both positive rates and any later
physical weight profile. The distributional tests use the SAME shifted
graph; no rough operator-value or time-derivative witness is required. -/
theorem exists_actualBoundaryTransposeGapEnergy (circle0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (side : Bool) (s sigma : ℝ), |s| = delta side → |sigma| = 1 →
            ∀ (U F : ℝ → H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)),
              MemLp U 2 volume → MemLp F 2 volume →
              HasCompactSupport U → HasCompactSupport F →
              (∀ v w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ),
                (v,w) ∈ actualBoundaryShiftedGraph S hS circle0 side s →
                ∀ theta : ℝ → ℝ, ContDiff ℝ ∞ theta → HasCompactSupport theta →
                  -(∫ t, deriv theta t * inner ℝ (U t) v) +
                    sigma * (∫ t, theta t * inner ℝ (U t) w) =
                      ∫ t, theta t * inner ℝ (F t) v) →
              c side * (eLpNorm U 2 volume).toReal ≤ (eLpNorm F 2 volume).toReal := by
  obtain ⟨epsilon,hepsilon,hwindow⟩ := exists_actualBoundarySmallShiftGap S hS circle0
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  obtain ⟨c,hc,hgap⟩ := hwindow delta hdelta
  refine ⟨c,hc,?_⟩
  intro side s sigma hs hsigma U F hU hF hcU hcF hw
  let E := H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let T : E →ₗ.[ℝ] E := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have hclosed : IsClosed (T.graph : Set (E × E)) :=
    nativeClosedConeHessian_isClosed _ _ _ _ _ _
  have hTsym : T.IsFormalAdjoint T := nativeClosedConeHessian_symmetric _ _ _ _ _ _
  have hsym : ∀ a b v w : E, (a,b) ∈ T.graph → (v,w) ∈ T.graph →
      inner ℝ b v = inner ℝ a w := by
    intro a b v w hab hvw
    obtain ⟨x,hx,hTx⟩ := T.mem_graph_iff.mp hab
    obtain ⟨y,hy,hTy⟩ := T.mem_graph_iff.mp hvw
    simpa only [hx,hy,hTx,hTy] using hTsym x y
  have hshiftgap : ∀ a b : E, (a,b) ∈ shiftedGraph T.graph s → c side*‖a‖ ≤ ‖b‖ := by
    intro a b hab
    have hh := hgap side a (b+s • a) hab s hs
    simpa only [add_sub_cancel_right] using hh
  exact weak_transpose_gap_energy (shiftedGraph T.graph s)
    (shiftedGraph_isClosed T.graph hclosed s) (shiftedGraph_symmetric T.graph hsym s)
    (actualBoundaryShiftedGraph_maximal S hS circle0 side s)
    (c side) sigma (hc side).le hsigma hshiftgap U F hU hF hcU hcF hw

#print axioms actualBoundaryShiftedGraph_maximal
#print axioms exists_actualBoundaryTransposeGapEnergy
end KnotHolonomy.ContractRevision20261030.ActualBoundaryTransposeTimeEnergy
end
