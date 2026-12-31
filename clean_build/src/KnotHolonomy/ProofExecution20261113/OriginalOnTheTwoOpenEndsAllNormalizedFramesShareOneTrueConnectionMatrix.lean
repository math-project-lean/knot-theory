import KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)
open private endUnitary endUnitary_apply endSlice end_slice_smooth end_slice_derivative sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private boundary_inclusion_derivative_is_invertible from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
open private endPointExt endPointExt_eq endOffAxis_open endPointExt_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private originalFiberSmooth from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
set_option synthInstance.maxHeartbeats 1900000
set_option maxRecDepth 58000
set_option maxHeartbeats 97000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false
open OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns
open private basis_entry matrix_unitary from KnotHolonomy.ProofExecution20261113.OriginalTheSpatialConnectionInTheEndFrameIsTheExactDerivativeChangeOfTheNormalizedColumns
open private restrictedFrame_inverse_smoothAt restrictedFrame_determinant modelDet
  complementFrameDomain_cover from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private actualNormTransition_pointwise_smooth normalizedTransition_mulVec_value
  from KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
set_option maxHeartbeats 430000000
set_option maxRecDepth 98000
set_option synthInstance.maxHeartbeats 3800000
set_option synthInstance.maxSize 6200

namespace KnotHolonomy.ProofExecution20261113.OriginalOnTheTwoOpenEndsAllNormalizedFramesShareOneTrueConnectionMatrix

universe u

section

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (side : Bool)

local notation "X" => ASDGeometry.Complement G
private abbrev frameOp : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℂ

private def cols (a q : X) : Matrix2 :=
  fun i j => ASDReference.endCoefficient E side q ((restrictedFrame E a q).symm (B j)) i

private theorem cols_op (a q : X) (T : SU2Model →L[ℂ] SU2Model)
    (h : ∀ x, T x = ASDReference.endCoefficient E side q ((restrictedFrame E a q).symm x)) :
    cols E side a q = frameOp.symm T := by
  ext i j
  have hentry : (frameOp (frameOp.symm T) (B j)) i = frameOp.symm T i j := basis_entry _ i j
  rw [← hentry]
  change _ = (frameOp (frameOp.symm T) (B j)) i
  rw [frameOp.apply_symm_apply, h]
  rfl

private theorem end_cols (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    ∀ a : X, cols E side a q ∈ SU2 ∧
      (∀ w, frameOp (cols E side a q) (restrictedFrame E a q w) = ASDReference.endCoefficient E side q w) ∧
      (q ∈ complementFrameDomain E a → ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (cols E side a) q) ∧
      ∀ b : X, cols E side a =ᶠ[𝓝 q] (fun y => cols E side b y * actualNormTransition E a b y) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro q a
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.complexVectorBundle
  let := E.bundle.smoothVectorBundle
  let := E.fiberBundle
  let := E.realVectorBundle
  let := E.complexVectorBundle
  let := originalFiberSmooth E
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  let : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  let : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
  have hBase : q.val ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨pe,rfl⟩
    · exact E.outer_end ⟨pe,rfl⟩
  have hb : q ∈ ep.baseSet := hBase
  have hread (y : X) (w : E.Fiber y) :
      ASDReference.endCoefficient E side y w = (e ⟨y.val,w⟩).2 := by cases side <;> rfl
  let U := (restrictedFrame E a q).symm.trans (endUnitary E side p hp)
  have hU (x : SU2Model) :
      U x = ASDReference.endCoefficient E side q ((restrictedFrame E a q).symm x) :=
    (endUnitary_apply E side p hp _).symm
  have he := cols_op E side a q (U : SU2Model →L[ℂ] SU2Model) hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · rw [he]
      exact Matrix.mem_unitaryGroup_iff'.mpr (matrix_unitary U).2
    · have hdet (v w : SU2Model) :
          E.Determinant q (e.symmL ℂ q.val v) (e.symmL ℂ q.val w) = modelDet v w := by
        cases side
        · exact E.inner_determinant pe v w
        · exact E.outer_determinant pe v w
      have hinv (x : SU2Model) :
          e.symmL ℂ q.val (U x) = (restrictedFrame E a q).symm x := by
        rw [hU, hread, e.symmL_apply hBase, e.symm_apply_apply_mk hBase]
      have hd := hdet (U (B 0)) (U (B 1))
      rw [hinv, hinv, restrictedFrame_determinant E a q,
        LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] at hd
      have h1 : modelDet (B 0) (B 1) = 1 := by
        simp [modelDet, EuclideanSpace.basisFun_apply]
      rw [h1, hU, hU] at hd
      rw [Matrix.det_fin_two, mul_comm (cols E side a q 0 1) (cols E side a q 1 0)]
      exact hd.symm
  · intro w
    rw [he, frameOp.apply_symm_apply]
    change U (restrictedFrame E a q w) = _
    rw [hU, LinearIsometryEquiv.symm_apply_apply]
  · intro ha
    let pack : (Fin 2 → SU2Model) →L[ℝ] Matrix2 :=
      ({ toFun := fun c i j => c j i
         map_add' := fun x y => by ext i j; rfl
         map_smul' := fun r x => by ext i j; rfl } :
        (Fin 2 → SU2Model) →ₗ[ℝ] Matrix2).toContinuousLinearMap
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 2 → SU2Model) ∞
        (fun y j => ASDReference.endCoefficient E side y ((restrictedFrame E a y).symm (B j))) q := by
      apply contMDiffAt_pi_space.mpr
      intro j
      have hs := restrictedFrame_inverse_smoothAt E a q ha (fun _ => B j) contMDiffAt_const
      have ht := (ep.contMDiffAt_section_iff (IB := 𝓡 4) hb).mp hs
      apply ht.congr_of_eventuallyEq
      filter_upwards with y
      exact hread y ((restrictedFrame E a y).symm (B j))
    exact pack.contMDiff.contMDiffAt.comp q hc
  · intro b
    filter_upwards [ep.open_baseSet.mem_nhds hb] with y hy
    have hy' : y.val ∈ e.baseSet := hy
    let c := e.continuousLinearEquivAt ℂ y.val hy'
    let T : SU2Model →L[ℂ] SU2Model := c.toContinuousLinearMap.comp
      ((restrictedFrame E b y).symm : SU2Model →L[ℂ] E.Fiber y)
    have hT (x : SU2Model) :
        T x = ASDReference.endCoefficient E side y ((restrictedFrame E b y).symm x) := by
      change c ((restrictedFrame E b y).symm x) = _
      unfold c
      rw [Trivialization.continuousLinearEquivAt_apply, hread]
    have hop : frameOp (cols E side b y) = T := by
      rw [cols_op E side b y T hT, frameOp.apply_symm_apply]
    ext i j
    let x := restrictedFrame E b y ((restrictedFrame E a y).symm (B j))
    change _ = (frameOp (cols E side b y) x) i
    rw [hop,hT]
    unfold x
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl

end

private theorem change_cancel (R T g A B' dR dT dg : Matrix2)
    (hu : g * star g = 1) (hr : R = T * g)
    (hd : dR = dT * g + T * dg) (ha : g * A = B' * g + dg) :
    (T * B' - dT) * star T = (R * A - dR) * star R := by
  have h : R * A - dR = (T * B' - dT) * g := by
    rw [hr, Matrix.mul_assoc, ha, hd]
    noncomm_ring
  rw [h, hr, star_mul, ← Matrix.mul_assoc _ (star g), Matrix.mul_assoc _ g, hu, mul_one]

theorem the_actual_end_frame_has_one_matrix_on_every_velocity_independent_of_the_cut_normalized_columns :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {p : P S | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    let cut := fun (a : P S) (χ : P S → ℝ) (p : P S) =>
      p ∈ complementFrameDomain E a ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E a χ j)) ∧
      χ =ᶠ[𝓝 p] (fun _ => 1)
    ∃ (D : P S → P S → Matrix2)
      (C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P S, TangentSpace (𝓡 4) p → Matrix2),
      (∀ p : P S, ∃ (a : P S) (χ : P S → ℝ), cut a χ p) ∧
      (∀ p ∈ U, ∀ a, D a p ∈ SU2 ∧
        (∀ w, op (D a p) (restrictedFrame E a p w) = ASDReference.endCoefficient E side p w) ∧
        (p ∈ complementFrameDomain E a → ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (D a) p)) ∧
      ∀ p ∈ U, ∀ a χ, cut a χ p →
        ∀ (A : ASDConfiguration.SmoothSU2Connection E) (v : TangentSpace (𝓡 4) p),
          C A p v = (D a p * cutColumnMatrix E a χ A p v -
            mvfderiv (𝓡 4) (D a) p v) * star (D a p) := by
  intro Knot disk ν omega S side
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E Z op U cut
  have hcut : ∀ p : P S, ∃ (a : P S) (χ : P S → ℝ), cut a χ p := by
    intro p
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (complementFrameDomain_cover E (Set.mem_univ p))
    obtain ⟨χ,ψ,_,_,hχ,_,hs,ht,hψ⟩ :=
      the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs S.completion
        {p} (complementFrameDomain E a) isCompact_singleton (complementFrameDomain_open E a)
          (Set.singleton_subset_iff.mpr ha)
    have hmem : p ∈ support ψ := by
      rw [Function.mem_support, hψ p (Set.mem_singleton p)]
      exact one_ne_zero
    refine ⟨a,χ,ha,original_normalized_cut_column_smooth E a χ hχ hs,?_⟩
    exact mem_interior_iff_mem_nhds.mp (ht (subset_closure hmem)).2
  choose b ψ hb using hcut
  let D := cols E side
  let C := fun (A : ASDConfiguration.SmoothSU2Connection E) (p : P S)
      (v : TangentSpace (𝓡 4) p) =>
    (D (b p) p * cutColumnMatrix E (b p) (ψ p) A p v -
      mvfderiv (𝓡 4) (D (b p)) p v) * star (D (b p) p)
  refine ⟨D,C,fun p => ⟨b p,ψ p,hb p⟩,?_,?_⟩
  · rintro p ⟨r,x,rfl⟩ a
    have h := end_cols E side (sliceParameter (K := Knot) side r x)
      (slice_off_axis S.completion side r x) a
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro p hp a χ ha A v
    have hend : ∀ t : P S,
        (p ∈ complementFrameDomain E t → ContMDiffAt (𝓡 4) 𝓘(ℝ, Matrix2) ∞ (D t) p) ∧
        ∀ s : P S, D t =ᶠ[𝓝 p] (fun y => D s y * actualNormTransition E t s y) := by
      obtain ⟨r,x,hx⟩ := hp
      rw [hx]
      intro t
      exact (end_cols E side (sliceParameter (K := Knot) side r x)
        (slice_off_axis S.completion side r x) t).2.2
    have hz : p ∈ complementFrameDomain E a ∩ complementFrameDomain E (b p) :=
      ⟨ha.1,(hb p).1⟩
    have hg := ((actualNormTransition_pointwise_smooth E a (b p)) p hz).contMDiffAt
      (((complementFrameDomain_open E a).inter (complementFrameDomain_open E (b p))).mem_nhds hz)
    have ht := (hend (b p)).1 hz.2
    have he := (hend a).2 (b p)
    have hd := DFunLike.congr_fun
      (KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq (𝓡 4) he) v
    change mvfderiv (𝓡 4) (D a) p v =
      mvfderiv (𝓡 4) (fun y => D (b p) y * actualNormTransition E a (b p) y) p v at hd
    rw [matrix_mvfderiv_mul_apply (𝓡 4) v (ht.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))] at hd
    have hprod := the_same_native_connection_has_the_actual_normalized_overlap_product_rule
      E A a (b p) χ (ψ p) ha.2.1 (hb p).2.1 p hz ha.2.2 (hb p).2.2 v
    exact change_cancel _ _ (actualNormTransition E a (b p) p)
      (cutColumnMatrix E a χ A p v) (cutColumnMatrix E (b p) (ψ p) A p v) _ _ _
      (actualNormTransitionGroup E a (b p) p).property.1.2 he.self_of_nhds hd hprod

end KnotHolonomy.ProofExecution20261113.OriginalOnTheTwoOpenEndsAllNormalizedFramesShareOneTrueConnectionMatrix
