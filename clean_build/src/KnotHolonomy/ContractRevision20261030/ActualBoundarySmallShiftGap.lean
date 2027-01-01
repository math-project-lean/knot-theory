import KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphGap
import KnotHolonomy.ContractRevision20261030.ClosedGraphSmallShift

set_option maxHeartbeats 8000000

/-! The one small-weight window needed for the two ORIGINAL boundary
Hessians. Fixed geometry selects epsilon before either end weight, any
interior weight profile, background, or solution. Both scalar-shift signs
are covered. The resulting constant may depend on the chosen deltas.

SOURCE_ONLY until a matching kernel-on native receipt exists. This is
not a global four-dimensional slab estimate, a Fredholm theorem, an index
formula, or the original large-nu uniform conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualBoundarySmallShiftGap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeFredholm
open KnotHolonomy.ContractRevision20261030.ActualBoundaryGraphGap
open KnotHolonomy.ContractRevision20261030.ClosedGraphSmallShift

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

theorem exists_actualBoundarySmallShiftGap (circle0 : Circle) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∀ delta : Bool → ℝ, (∀ side, 0 < delta side ∧ delta side < epsilon) →
        ∃ c : Bool → ℝ, (∀ side, 0 < c side) ∧
          ∀ (side : Bool)
            (a b : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)),
            (a,b) ∈ (nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
              (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
              (S.boundary side).property.1 (S.boundary side).property.2).graph →
            ∀ s : ℝ, |s| = delta side → c side * ‖a‖ ≤ ‖b - s • a‖ := by
  choose gamma hgamma hgap using (fun side : Bool =>
    actualNativeClosedConeHessian_gap S hS circle0 side)
  let epsilon : ℝ := min (gamma false) (gamma true)
  have hepsilon : 0 < epsilon := lt_min (hgamma false) (hgamma true)
  have heps (side : Bool) : epsilon ≤ gamma side := by
    cases side
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨epsilon,hepsilon,?_⟩
  intro delta hdelta
  let c : Bool → ℝ := fun side => min (delta side) (gamma side - delta side) / 2
  have hsmall (side : Bool) : delta side < gamma side :=
    (hdelta side).2.trans_le (heps side)
  refine ⟨c,(fun side => div_pos (lt_min (hdelta side).1
    (sub_pos.mpr (hsmall side))) (by norm_num)),?_⟩
  intro side a b hab s hs
  let E := H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)
  let T : E →ₗ.[ℝ] E := nativeClosedConeHessian (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_pos.mpr hS.metric.1) circle0 (S.boundary side).val
    (S.boundary side).property.1 (S.boundary side).property.2
  have hT : IsClosed (T.graph : Set (E × E)) := nativeClosedConeHessian_isClosed _ _ _ _ _ _
  have hTsym : T.IsFormalAdjoint T := nativeClosedConeHessian_symmetric _ _ _ _ _ _
  have hsym : ∀ a b c d : E, (a,b) ∈ T.graph → (c,d) ∈ T.graph →
      inner ℝ b c = inner ℝ a d := by
    intro a b c d hab hcd
    obtain ⟨x,hx,hTx⟩ := T.mem_graph_iff.mp hab
    obtain ⟨y,hy,hTy⟩ := T.mem_graph_iff.mp hcd
    simpa only [hx,hy,hTx,hTy] using hTsym x y
  have h := closedGraph_smallShift_gap T.graph hT hsym (gamma side) (hgamma side)
    (hgap side) s (by rw [hs]; exact (hdelta side).1)
    (by rw [hs]; exact hsmall side) a b hab
  simpa only [hs] using h

#print axioms exists_actualBoundarySmallShiftGap
end KnotHolonomy.ContractRevision20261030.ActualBoundarySmallShiftGap
end
