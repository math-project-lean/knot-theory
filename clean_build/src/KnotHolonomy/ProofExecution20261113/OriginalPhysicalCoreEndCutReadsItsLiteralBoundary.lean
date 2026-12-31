import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

noncomputable section

open Set Bundle Manifold Topology
open scoped ContDiff Manifold Topology
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreEndCutReadsItsLiteralBoundary

universe u

open private coreConnection_apply endUnitary endUnitary_apply from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions


private def ambientOutwardTime {K : Representative} (d : ImmersedDisk K) :
    Completion.Ambient d → ℝ :=
  Quotient.lift (Sum.elim (fun _ => 0) fun p => p.2.val) (by
    intro x y h
    change Relation.EqvGen (Completion.seam (Completion.AmbientBoundary d)) x y at h
    induction h with
    | rel x y h => obtain ⟨a, rfl, rfl⟩ := h; rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

private theorem continuous_ambientOutwardTime {K : Representative} (d : ImmersedDisk K) :
    Continuous (ambientOutwardTime d) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_sum_dom.mpr ⟨continuous_const, continuous_subtype_val.comp continuous_snd⟩

private theorem ambientOutwardTime_openEnd {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) :
    ambientOutwardTime d (ASDGeometry.openEndMap (d := d) side p) = p.2.val := by
  cases side <;> rfl

/-- This checks just the actual tangential perturbation at one cut, in the
same Raw geometry. There is no hypothesis on the time component. -/
def SpatialZeroAt {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (a : CobordismPerturbations.ConnectionCore S)
    (side : Bool) (r : Completion.PositiveTime) : Prop :=
  let G := S.completion
  letI := G.ambientCharts
  ∀ (p : UnitS3 × Completion.PositiveTime), p.2 = r →
    ∀ (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      (v : TangentSpace Completion.ambientEndModel p), v.2 = 0 →
      a.val.val (ASDGeometry.endPoint G side p hp)
        ![ASDGeometry.endVector G side p hp v] = 0

def ExpectedWholeB2735 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega), S.GeometryConditions →
    ∀ a : CobordismPerturbations.ConnectionCore S,
      ∃ R : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a),
        (∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
          R.connection side r hr = S.boundary side ↔ SpatialZeroAt S a side r) ∧
        (∀ R' : CobordismPerturbations.EndRestrictionOutput S (CobordismPerturbations.coreConnection S a),
          ∀ (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val),
            R'.connection side r hr = R.connection side r hr) ∧
        (∀ H : Set (Completion.Ambient d), IsCompact H →
          (∀ q : ASDGeometry.Complement S.completion, q.val ∉ H → a.val.val q = 0) →
          ∃ T : ℝ, 1 < T ∧ ∀ (side : Bool) (r : Completion.PositiveTime), T ≤ r.val →
            ∀ hr : 1 < r.val, R.connection side r hr = S.boundary side)

set_option maxHeartbeats 3000000 in
/-- On the very same physical body and in its actual end frames, the original
spatial slice is the literal retained boundary precisely when its tangential
core increment vanishes. In particular an eventually cut-off core uses the
same literal boundary on its whole tail, with no change of gauge or framing. -/
theorem the_same_physical_core_end_cut_reads_its_literal_boundary :
    ExpectedWholeB2735.{u} := by
  intro K d ν omega S hGeometry a
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨R, rows⟩ :=
    OriginalASDPerturbedCoreHasItsActualEndRestrictions.the_original_perturbed_core_has_its_actual_end_restrictions
      S hGeometry a
  have hCut (side : Bool) (r : Completion.PositiveTime) (hr : 1 < r.val) :
      R.connection side r hr = S.boundary side ↔ SpatialZeroAt S a side r := by
    constructor
    · intro hBoundary p ht hp v hv
      let q := ASDGeometry.endPoint G side p hp
      let w := ASDGeometry.endVector G side p hp v
      let T := a.val.val q ![w]
      change T = 0
      apply Subtype.ext
      change ASDAdjoint.AdjointFiber.toEnd _ T = 0
      apply ContinuousLinearMap.ext
      intro z
      change ASDAdjoint.AdjointFiber.toEnd _ T z = 0
      have hRow := rows side r hr p ht hp v hv z
      dsimp only at hRow
      have hRead : ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ T z) = 0 := by
        rw [← hRow, hBoundary]
        ext i
        simp
      apply (endUnitary E side p hp).injective
      rw [← endUnitary_apply E side p hp, map_zero]
      exact hRead
    · intro hSpatial
      symm
      apply R.unique side r hr
      intro s hs p ht hp v hv
      have hZero := hSpatial p ht hp v hv
      rw [coreConnection_apply, hZero]
      change ASDReference.endCoefficient E side (ASDGeometry.endPoint G side p hp)
        (S.reference.val.val s (ASDGeometry.endPoint G side p hp)
          (ASDGeometry.endVector G side p hp v) + 0) = _
      rw [add_zero]
      exact hGeometry.ends side s hs p (by rw [ht]; exact hr) hp v
  refine ⟨R, hCut, ?_, ?_⟩
  · intro R' side r hr
    exact R.unique side r hr _ (R'.equation side r hr)
  · intro H hCompact hSupport
    obtain ⟨U, hU⟩ := (hCompact.image (continuous_ambientOutwardTime d)).bddAbove
    let T : ℝ := max 2 (U + 1)
    have hT : 1 < T := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
    refine ⟨T, hT, ?_⟩
    intro side r hr hFar
    apply (hCut side r hFar).mpr
    intro p ht hp v hv
    let q := ASDGeometry.endPoint G side p hp
    have hOut : q.val ∉ H := by
      intro hq
      have hLe : ambientOutwardTime d q.val ≤ U := hU ⟨q.val, hq, rfl⟩
      rw [show q.val = ASDGeometry.openEndMap (d := d) side p from rfl,
        ambientOutwardTime_openEnd, ht] at hLe
      have hUT : U < T := (lt_add_one U).trans_le (le_max_right _ _)
      exact (not_le_of_gt (hUT.trans_le hr)) hLe
    change a.val.val q ![ASDGeometry.endVector G side p hp v] = 0
    rw [hSupport q hOut]
    rfl

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalCoreEndCutReadsItsLiteralBoundary
