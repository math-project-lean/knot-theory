import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.CompletionAttachTopology

noncomputable section

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteTruncationHasItsActualCurveSupport
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyFiniteGradientHasItsActualCompactSupport
open KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 650000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface

universe u

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open private endCoefficient_injective pair_eta from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbationHasItsActualSignedEndLift

abbrev KnotEnd (K : Representative) (side : Bool) := ASDGeometry.endKnot (K := K) side

def finiteEndSpatialCarrier {K : Representative} (P : Data K) (n : Bool → ℕ)
    (side : Bool) : Set UnitS3 :=
  (fun p : KnotHolonomy.Family.KnotComplement.Complement (KnotEnd K side) => (p : UnitS3)) ''
    finiteCurveSupport (P.family side) (n side)

def closedEndCarrier {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (C : Set UnitS3) : Set (Completion.Ambient d) :=
  Completion.ambientEnd d ''
    (((if side then Completion.outerBoundary d else Completion.innerBoundary d) '' C) ×ˢ
      {r : Completion.EndTime | (1 : ℝ) ≤ r.val})

def finiteEndAmbientCarrier {K : Representative} (d : ImmersedDisk K)
    (P : Data K) (n : Bool → ℕ) : Set (Completion.Ambient d) :=
  closedEndCarrier d false (finiteEndSpatialCarrier P n false) ∪
    closedEndCarrier d true (finiteEndSpatialCarrier P n true)

def ExpectedWholeB2540 : Prop :=
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ side, SmoothGradientOutput ν (P.family side)) (n : Bool → ℕ),
    (ν : ℝ) ≠ 0 →
    (∀ (side : Bool) (i : ℕ), n side ≤ i → P.fixed side i = 0) →
    (∀ (side : Bool) (i : ℕ), n side ≤ i → P.transition side i = 0) →
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (A : E.NativeConnection) (R : EndRestrictionOutput S A) (W : ASDClosedGraph.TwoForm E),
      LiftRepresents S P V A R W →
      let C := finiteEndSpatialCarrier P n
      let H := finiteEndAmbientCarrier d P n
      (∀ side, IsCompact (C side) ∧ IsClosed (C side) ∧ Disjoint (C side) (range (KnotEnd K side))) ∧
      (∀ (side : Bool) (r : ℝ) (B : SmoothConnection (KnotEnd K side))
          (p : KnotHolonomy.Family.KnotComplement.Complement (KnotEnd K side)),
        (p : UnitS3) ∉ C side → ∀ v : TangentSpace (𝓡 3) p,
          P.normalizedGradient ν V side r B p v = 0) ∧
      IsClosed H ∧ Disjoint H (range (Completion.surfaceMap d)) ∧
      IsOpen Hᶜ ∧ range (Completion.surfaceMap d) ⊆ Hᶜ ∧
      (∀ q : ASDGeometry.Complement G, q.val ∈ Hᶜ → W q = 0) ∧
      ∀ s : Completion.Surface d,
        let Cₛ := S.atlas.charts s
        let U := ASDGeometry.uniformizingSource G ν Cₛ.chart
        ∀ z ∈ U, ASDGeometry.normalProjection z = 0 →
          ∃ (O : Set (Model 4))
            (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
              ASDAdjoint.AdjointModel),
            (IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ ContDiffOn ℝ ∞ f O ∧
              ∀ (y : ASDAdjoint.OffAxisSource ν Cₛ.chart), y.val ∈ O →
                ∀ v : Fin 2 → Model 4,
                  f y.val v = Cₛ.fiberIsometry y
                    (W (ASDAdjoint.coverPoint ν Cₛ.chart y)
                      (fun i => ASDAdjoint.coverTangent ν Cₛ.chart y (v i)))) ∧
            ∀ x ∈ O, f x = 0

private theorem normalizedGradient_zero_outside_finiteEndSpatialCarrier {K : Representative}
    {ν : ℕ} (P : Data K) (V : ∀ side, SmoothGradientOutput ν (P.family side)) (n : Bool → ℕ)
    (hν : (ν : ℝ) ≠ 0)
    (hFix : ∀ (side : Bool) (i : ℕ), n side ≤ i → P.fixed side i = 0)
    (hTrans : ∀ (side : Bool) (i : ℕ), n side ≤ i → P.transition side i = 0)
    (side : Bool) (r : ℝ) (B : SmoothConnection (KnotEnd K side))
    (p : KnotHolonomy.Family.KnotComplement.Complement (KnotEnd K side))
    (hp : (p : UnitS3) ∉ finiteEndSpatialCarrier P n side) (v : TangentSpace (𝓡 3) p) :
    P.normalizedGradient ν V side r B p v = 0 := by
  have hOut : p ∉ finiteCurveSupport (P.family side) (n side) :=
    fun h => hp ⟨p, h, rfl⟩
  have hF := (actualFiniteGradientHasItsCompactSupport
    (P.family side) (n side) (P.fixed side) (hFix side) hν (V side) B).1 p hOut v
  have hT := (actualFiniteGradientHasItsCompactSupport
    (P.family side) (n side) (P.transition side) (hTrans side) hν (V side) B).1 p hOut v
  simp only [Data.normalizedGradient, hF, hT, smul_zero, add_zero]

local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private theorem closedEndCarrier_isClosed {K : Representative} (d : ImmersedDisk K)
    (side : Bool) {C : Set UnitS3} (hC : IsCompact C) :
    IsClosed (closedEndCarrier d side C) := by
  let b : UnitS3 → Completion.AmbientBoundary d :=
    if side then Completion.outerBoundary d else Completion.innerBoundary d
  have hb : Continuous b := by
    cases side
    · change Continuous (Completion.innerBoundary d)
      exact ((globalInnerCollar_isOpenEmbedding d).continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
    · change Continuous (Completion.outerBoundary d)
      exact ((globalOuterCollar_isOpenEmbedding d).continuous.comp
        (continuous_id.prodMk continuous_const)).subtype_mk _
  have ht : IsClosed {r : Completion.EndTime | (1 : ℝ) ≤ r.val} :=
    isClosed_le continuous_const continuous_subtype_val
  have hBoundary : IsClosed (Completion.AmbientBoundary d) :=
    (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  have hProd : IsClosed ((b '' C) ×ˢ {r : Completion.EndTime | (1 : ℝ) ≤ r.val}) :=
    (hC.image hb).isClosed.prod ht
  have hClosed : IsClosed
      (Sum.inr '' ((b '' C) ×ˢ {r : Completion.EndTime | (1 : ℝ) ≤ r.val}) :
        Set (Completion.Pieces (GlobalBlowup d) (Completion.AmbientBoundary d))) :=
    isClosedMap_inr _ hProd
  change IsClosed (Completion.ambientEnd d ''
    ((b '' C) ×ˢ {r : Completion.EndTime | (1 : ℝ) ≤ r.val}))
  rw [show Completion.ambientEnd d =
    (Quotient.mk (Completion.seamSetoid (Completion.AmbientBoundary d))) ∘ Sum.inr from rfl,
    Set.image_comp]
  exact attach_quotient_closed (GlobalBlowup d) (Completion.AmbientBoundary d) hBoundary _ hClosed

private theorem openEndMap_mem_closedEndCarrier {K : Representative} {d : ImmersedDisk K}
    (side : Bool) {C : Set UnitS3} (p : UnitS3 × Completion.PositiveTime)
    (hC : p.1 ∈ C) (ht : 1 ≤ p.2.val) :
    ASDGeometry.openEndMap (d := d) side p ∈ closedEndCarrier d side C := by
  let b := if side then Completion.outerBoundary d else Completion.innerBoundary d
  exact ⟨(b p.1, Completion.positiveTimeToEndTime p.2), ⟨⟨p.1, hC, rfl⟩, ht⟩,
    by cases side <;> rfl⟩

private theorem closedEndCarrier_disjoint_surface {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (side : Bool) {C : Set UnitS3}
    (hC : Disjoint C (range (KnotEnd K side))) :
    Disjoint (closedEndCarrier d side C) (range (Completion.surfaceMap d)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨⟨b,t⟩, ⟨⟨x,hx,hxb⟩, ht⟩, rfl⟩ hSurf
  let s : Completion.PositiveTime := ⟨t.val, by
    change (0 : ℝ) < t.val
    exact zero_lt_one.trans_le ht⟩
  have hTime : Completion.positiveTimeToEndTime s = t := Subtype.ext rfl
  apply Set.disjoint_left.mp hC hx
  cases side
  · change ((x, s) : UnitS3 × Completion.PositiveTime) ∈ {p | p.1 ∈ range unknotRepresentative}
    rw [← G.innerOpenEnd_surface_preimage]
    change Completion.ambientEnd d (Completion.innerBoundary d x, Completion.positiveTimeToEndTime s) ∈
      range (Completion.surfaceMap d)
    rw [hTime, show Completion.innerBoundary d x = b from hxb]
    exact hSurf
  · change ((x, s) : UnitS3 × Completion.PositiveTime) ∈ {p | p.1 ∈ range K}
    rw [← G.outerOpenEnd_surface_preimage]
    change Completion.ambientEnd d (Completion.outerBoundary d x, Completion.positiveTimeToEndTime s) ∈
      range (Completion.surfaceMap d)
    rw [hTime, show Completion.outerBoundary d x = b from hxb]
    exact hSurf

private theorem lift_zero_at_end_of_normalizedGradient_zero
    {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega) (P : Data K)
    (V : ∀ side, SmoothGradientOutput ν (P.family side))
    (A : S.bundle.NativeConnection) (R : EndRestrictionOutput S A) (W : ASDClosedGraph.TwoForm S.bundle)
    (hW : LiftRepresents S P V A R W) (side : Bool) (p : UnitS3 × Completion.PositiveTime)
    (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (hNorm : ∀ v, P.normalizedGradient ν V side p.2.val (R.connection side p.2 ht)
      (ASDGeometry.endBoundaryPoint S.completion side p hp) v = 0) :
    W (ASDGeometry.endPoint S.completion side p hp) = 0 := by
  let G := S.completion
  let E := S.bundle
  let q := ASDGeometry.endPoint G side p hp
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨⟨D, hD⟩, _⟩ := the_original_perturbed_open_ends_have_their_actual_inverse_tangents S
  apply ContinuousAlternatingMap.ext
  intro x
  let v := (D side p hp).symm (x 0)
  let w := (D side p hp).symm (x 1)
  have hPair : ![ASDGeometry.endVector G side p hp v, ASDGeometry.endVector G side p hp w] = x := by
    rw [← hD side p hp v, ← hD side p hp w,
      show D side p hp v = x 0 from (D side p hp).apply_symm_apply (x 0),
      show D side p hp w = x 1 from (D side p hp).apply_symm_apply (x 1)]
    exact pair_eta x
  rw [← hPair]
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (W q _) = 0
  apply ContinuousLinearMap.ext
  intro z
  apply endCoefficient_injective E side p hp
  change ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ (W q _) z) =
    ASDReference.endCoefficient E side q 0
  have hRead := hW.2 side p ht hp v w z
  have hZero : ASDReference.endCoefficient E side q 0 = 0 := by
    let e := if side then E.outer else E.inner
    letI : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
    let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    have hBase : q.val ∈ e.baseSet := by
      cases side
      · exact E.inner_end ⟨pe, rfl⟩
      · exact E.outer_end ⟨pe, rfl⟩
    have hReadZero : ASDReference.endCoefficient E side q 0 =
        e.continuousLinearMapAt ℂ q.val 0 := by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hBase]
      cases side <;> rfl
    exact hReadZero.trans (map_zero _)
  rw [hZero, hRead]
  apply WithLp.ofLp_injective 2
  funext i
  simp only [WithLp.ofLp_zero, Pi.zero_apply, hNorm, smul_zero, sub_zero,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

private theorem uniformizingMap_mem_surface_of_normal_zero
    {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource G ν C) (hNorm : ASDGeometry.normalProjection z = 0) :
    ASDGeometry.uniformizingMap G ν C z ∈ range (Completion.surfaceMap d) := by
  apply (C.surface_iff (ASDGeometry.normalUniformizingCoordinates ν z) hz).mpr
  have hCover : NormalCone.coverMap ν (ASDGeometry.normalProjection z) = 0 := by
    simp [hNorm, NormalCone.coverMap]
  simp [ASDGeometry.normalUniformizingCoordinates, hCover, ASDGeometry.tangentialProjection,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem actualFiniteEndLiftVanishesNearItsSurface : ExpectedWholeB2540.{u} := by
  intro K d ν omega S P V n hν hFix hTrans G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro A R W hW C H
  have hSpatial (side : Bool) :
      IsCompact (C side) ∧ IsClosed (C side) ∧ Disjoint (C side) (range (KnotEnd K side)) := by
    have h := finiteCurveSupportAndHolonomy (P.family side) (n side)
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hNorm := normalizedGradient_zero_outside_finiteEndSpatialCarrier P V n hν hFix hTrans
  have hClosed : IsClosed H := (closedEndCarrier_isClosed d false (hSpatial false).1).union
    (closedEndCarrier_isClosed d true (hSpatial true).1)
  have hDis : Disjoint H (range (Completion.surfaceMap d)) :=
    Set.disjoint_union_left.mpr ⟨closedEndCarrier_disjoint_surface G false (hSpatial false).2.2,
      closedEndCarrier_disjoint_surface G true (hSpatial true).2.2⟩
  have hSurface : range (Completion.surfaceMap d) ⊆ Hᶜ :=
    fun _ hs hH => Set.disjoint_left.mp hDis hH hs
  have hVanishing (q : ASDGeometry.Complement G) (hq : q.val ∈ Hᶜ) : W q = 0 := by
    by_cases hActive : ActiveEnd S q
    · obtain ⟨side,p,ht,hp,rfl⟩ := hActive
      have hOut : p.1 ∉ C side := by
        intro hIn
        have hEnd := openEndMap_mem_closedEndCarrier (d := d) side p hIn ht.le
        apply hq
        cases side
        · exact Or.inl hEnd
        · exact Or.inr hEnd
      exact lift_zero_at_end_of_normalizedGradient_zero S P V A R W hW side p ht hp
        (hNorm side p.2.val (R.connection side p.2 ht) (ASDGeometry.endBoundaryPoint G side p hp) hOut)
    · exact hW.1 q hActive
  refine ⟨hSpatial, hNorm, hClosed, hDis, hClosed.isOpen_compl, hSurface, hVanishing, ?_⟩
  intro s Cₛ U z hz hAxis
  let F := ASDGeometry.uniformizingMap G ν Cₛ.chart
  let O := U ∩ F ⁻¹' Hᶜ
  have hF : ContinuousOn F U :=
    Cₛ.chart.chart.continuousOn.comp
      (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn (fun _ hx => hx)
  have hOpen : IsOpen O := hF.isOpen_inter_preimage (ASDGeometry.uniformizingSource_isOpen G ν Cₛ.chart)
    hClosed.isOpen_compl
  have hzO : z ∈ O := ⟨hz, hSurface (uniformizingMap_mem_surface_of_normal_zero G ν Cₛ.chart z hz hAxis)⟩
  refine ⟨O, fun _ => 0, ⟨hOpen, hzO, inter_subset_left, contDiffOn_const, ?_⟩, fun _ _ => rfl⟩
  intro y hy v
  have hyW := hVanishing (ASDAdjoint.coverPoint ν Cₛ.chart y) hy.2
  rw [hyW]
  simp

end KnotHolonomy.ProofExecution20261113.OriginalASDFiniteEndLiftVanishesNearItsActualSurface
