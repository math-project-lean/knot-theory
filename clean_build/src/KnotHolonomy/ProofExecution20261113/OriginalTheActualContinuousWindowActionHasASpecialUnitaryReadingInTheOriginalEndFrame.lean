import KnotHolonomy.ProofExecution20261113.OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
import KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
import KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits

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
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.FullContracts20261013.CobordismPerturbations (EndRestrictionOutput EndRestrictionRelation)
open private endUnitary endUnitary_apply endSlice end_slice_smooth end_slice_derivative sliceParameter
  slice_off_axis slice_parameter_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open private actual_su_in_unitary_frame from
  KnotHolonomy.ProofExecution20261113.OriginalASDSmallGaugeHasItsActualNativeAdjointLogarithm
open private OriginalSU2 op ofOp op_ofOp operatorMatrix operatorMatrix_comp operatorMatrix_id
  operatorMatrix_adjoint operatorMatrix_injective matrix_entry actual_su2_matrix_conditions from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private actual_matrix_of_operator from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualIntertwiningGaugeHasBothLiteralEndLimits
open OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
set_option synthInstance.maxHeartbeats 1600000
set_option maxRecDepth 58000
set_option maxHeartbeats 90000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualContinuousWindowActionHasASpecialUnitaryReadingInTheOriginalEndFrame

universe u

private theorem read_operator (A : SU2Model →L[ℂ] SU2Model) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (operatorMatrix A) = A := by
  apply operatorMatrix_injective
  exact actual_matrix_of_operator (operatorMatrix A)

private theorem read_column (M : Matrix2) (i j : Fin 2) :
    M i j = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
      (EuclideanSpace.basisFun (Fin 2) ℂ j) i := by
  let A := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have he := matrix_entry (ofOp A) i j
  change operatorMatrix (op (ofOp A)) i j =
    op (ofOp A) (EuclideanSpace.basisFun (Fin 2) ℂ j) i at he
  rw [op_ofOp] at he
  have hM : operatorMatrix A = M := actual_matrix_of_operator M
  rw [hM] at he
  exact he

private theorem special_reading
    {Knot : Representative} {disk : ImmersedDisk Knot} {H : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk H) (p : ASDGeometry.Complement H)
    (f : E.Fiber p ≃L[ℂ] E.Fiber p) (L : E.Fiber p ≃ₗᵢ[ℂ] SU2Model)
    (hH : ∀ v w, E.Hermitian p (f v) (f w) = E.Hermitian p v w)
    (hD : ∀ v w, E.Determinant p (f v) (f w) = E.Determinant p v w) :
    ∃ g : SU2, ∀ w, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (g : Matrix2) (L w) = L (f w) := by
  let := H.ambientCharts
  let := H.ambientManifold
  let A : SU2Model →L[ℂ] SU2Model :=
    L.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (f.toContinuousLinearMap.comp L.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hA (z : SU2Model) : A z = L (f (L.symm z)) := rfl
  have hS := actual_su_in_unitary_frame L (E.bundle.determinant p.val)
    (E.bundle.determinant_nonzero p.val) (fun x => f x) hH hD
  have h : OriginalSU2 (ofOp A) := by
    constructor
    · intro z z'
      rw [op_ofOp, hA, hA]
      exact hS.1 z z'
    · intro z z'
      rw [op_ofOp, hA, hA]
      exact hS.2 z z'
  obtain ⟨hGram, hDet⟩ := (actual_su2_matrix_conditions (ofOp A)).mp h
  change (operatorMatrix (op (ofOp A))).det = 1 at hDet
  rw [op_ofOp] at hGram hDet
  have hM := congrArg operatorMatrix hGram
  rw [operatorMatrix_comp, operatorMatrix_adjoint, operatorMatrix_id] at hM
  have hmem : operatorMatrix A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff'.mpr hM, hDet⟩
  refine ⟨⟨operatorMatrix A, hmem⟩, ?_⟩
  intro w
  change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (operatorMatrix A) (L w) = _
  rw [read_operator, hA, L.symm_apply_apply]

private theorem window_continuity
    {Knot : Representative} {disk : ImmersedDisk Knot} {H : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk H) (side : Bool) (r : Completion.PositiveTime) :
    letI := H.ambientCharts
    letI := H.ambientManifold
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice H side r
    let P := ASDGeometry.Complement H
    let X := ASDWeightedGauge.OriginalTotal E
    let C := fun x => ASDReference.endCoefficient E side (q x)
    ∀ (U : Set P) (f : ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p) (g : Z → SU2),
      IsOpen U →
      ContinuousOn (fun z : X => (⟨z.proj, f z.proj z.snd⟩ : X))
        ((fun z : X => z.proj) ⁻¹' U) →
      (∀ x w, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (g x : Matrix2) (C x w) = C x (f (q x) w)) →
      ∀ x, q x ∈ U → ContinuousAt (fun y => (g y : Matrix2)) x := by
  intro Z q P X C U f g hU hf hg t ht
  let := H.ambientCharts
  let := H.ambientManifold
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.complexVectorBundle
  let := E.fiberBundle
  let := E.realVectorBundle
  let := E.complexVectorBundle
  let e := if side then E.outer else E.inner
  let : e.IsLinear ℂ := by cases side <;> dsimp [e] <;> infer_instance
  let : MemTrivializationAtlas e := by cases side <;> dsimp [e] <;> infer_instance
  let ep := e.pullback (FramedLine.complementInclusion H)
  have hbase (x : Z) : q x ∈ ep.baseSet := by
    change (q x).val ∈ e.baseSet
    let p := sliceParameter side r x
    let pe : UnitS3 × Completion.EndTime := (p.1, Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨pe, rfl⟩
    · exact E.outer_end ⟨pe, rfl⟩
  have hread (x : Z) (w : E.Fiber (q x)) : (ep ⟨q x,w⟩).2 = C x w := by
    cases side <;> rfl
  have hq : Continuous q := (end_slice_smooth H side r).continuous
  have ho : IsOpen ((fun z : X => z.proj) ⁻¹' U) :=
    hU.preimage (FiberBundle.continuous_proj SU2Model E.Fiber)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  let b := EuclideanSpace.basisFun (Fin 2) ℂ j
  let v (x : Z) := ep.symm (q x) b
  let s (x : Z) : X := ⟨q x, v x⟩
  have hs : ContinuousAt s t := by
    have hpt : (q t, b) ∈ ep.target := ep.mem_target.mpr (hbase t)
    have hc := ep.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
      (ep.open_target.mem_nhds hpt)
    have hp : ContinuousAt (fun x : Z => (q x, b)) t :=
      hq.continuousAt.prodMk continuousAt_const
    apply (hc.comp_of_eq hp rfl).congr_of_eventuallyEq
    exact .of_forall (fun x => ep.mk_symm (hbase x) b)
  let F (z : X) : X := ⟨z.proj, f z.proj z.snd⟩
  have hF : ContinuousAt F (s t) := hf.continuousAt (ho.mem_nhds (show s t ∈ _ from ht))
  have hsource : F (s t) ∈ ep.source := ep.mem_source.mpr (hbase t)
  have hcoord : ContinuousAt (fun x => (ep (F (s x))).2) t :=
    ((ep.toOpenPartialHomeomorph.continuousOn.continuousAt
      (ep.open_source.mem_nhds hsource)).comp_of_eq (hF.comp hs) rfl).snd
  have hi : ContinuousAt (fun x => (ep (F (s x))).2 i) t :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.continuousAt.comp hcoord
  apply hi.congr_of_eventuallyEq
  refine .of_forall (fun x => ?_)
  have hb : C x (v x) = b := by
    rw [← hread x]
    exact congrArg Prod.snd (ep.apply_mk_symm (hbase x) b)
  change (g x : Matrix2) i j = (ep ⟨q x, f (q x) (v x)⟩).2 i
  have hx := hg x (v x)
  rw [hb] at hx
  exact (read_column (g x : Matrix2) i j).trans
    (congrArg (fun z : SU2Model => z i) (hx.trans (hread x (f (q x) (v x))).symm))

private theorem relative_product
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A L : W ≃ₗᵢ[ℂ] SU2Model) (V K G : ℕ → SU2) (M : ℕ → Matrix2) :
    let act : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ n w, act (K n : Matrix2) (L w) =
      L (A.symm (act (V n : Matrix2) (A w)))) →
    (∀ n w, act (G n : Matrix2) (L w) =
      L (A.symm (act (M n) (A w)))) →
    CauchySeq (fun n => (V n : Matrix2) * star (M n)) →
    CauchySeq (fun n => (K n : Matrix2) * star (G n : Matrix2)) := by
  intro act hK hG hC
  let D := A.symm.trans L
  obtain ⟨_, _, _, _, _, T, _, _, hconj, hT, _, _, _, hmul⟩ :=
    each_unitary_identification_transports_the_actual_adjoint_matrix_and_all_special_unitary_values D
  have hstar (N : Matrix2) : T (star N) = star (T N) := by
    rw [hconj, hconj, star_mul, star_mul, star_star, mul_assoc]
  have transport (R N : Matrix2)
      (h : ∀ w, act R (L w) = L (A.symm (act N (A w)))) : T N = R := by
    apply act.injective
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := L.surjective z
    change act (T N) (L w) = act R (L w)
    rw [h]
    have ht : act (T N) (L (A.symm (A w))) = L (A.symm (act N (A w))) :=
      hT N (A w)
    rw [A.symm_apply_apply] at ht
    exact ht
  have heq : (fun n => (K n : Matrix2) * star (G n : Matrix2)) =
      T ∘ (fun n => (V n : Matrix2) * star (M n)) := by
    funext n
    change _ = T ((V n : Matrix2) * star (M n))
    rw [hmul, hstar, transport _ _ (hK n), transport _ _ (hG n)]
  rw [heq]
  exact T.uniformContinuous.comp_cauchySeq hC

theorem the_same_window_automorphisms_are_continuous_in_the_end_frame_and_preserve_each_relative_cauchy_reading :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (side : Bool) (r : Completion.PositiveTime),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let q := endSlice S.completion side r
    let act : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let P := ASDGeometry.Complement S.completion
    let X₀ := ASDWeightedGauge.OriginalTotal E
    let C := fun x => ASDReference.endCoefficient E side (q x)
    ∀ (U : Set P) (f : ℕ → ∀ p : P, E.Fiber p ≃L[ℂ] E.Fiber p),
      IsOpen U →
      (∀ n p v w, E.Hermitian p (f n p v) (f n p w) = E.Hermitian p v w) →
      (∀ n p v w, E.Determinant p (f n p v) (f n p w) = E.Determinant p v w) →
      (∀ n, ContinuousOn (fun z : X₀ => (⟨z.proj, f n z.proj z.snd⟩ : X₀))
        ((fun z : X₀ => z.proj) ⁻¹' U)) →
      ∃ G : ℕ → Z → SU2,
        (∀ n x w, act (G n x : Matrix2) (C x w) = C x (f n (q x) w)) ∧
        (∀ n x, q x ∈ U → ContinuousAt (fun y => (G n y : Matrix2)) x) ∧
        ∀ (x : Z) (A : E.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model) (V K : ℕ → SU2)
          (M : ℕ → Matrix2),
          (∀ n w, act (K n : Matrix2) (C x w) =
            C x (A.symm (act (V n : Matrix2) (A w)))) →
          (∀ n w, act (M n) (A w) = A (f n (q x) w)) →
          CauchySeq (fun n => (V n : Matrix2) * star (M n)) →
          CauchySeq (fun n => (K n : Matrix2) * star (G n x : Matrix2)) := by
  intro Knot disk ν omega S side r E Z q act P X₀ C U f hU hH hD hf
  let L (x : Z) : E.Fiber (q x) ≃ₗᵢ[ℂ] SU2Model :=
    endUnitary E side (sliceParameter side r x) (slice_off_axis S.completion side r x)
  have hL (x : Z) (w : E.Fiber (q x)) : C x w = L x w :=
    endUnitary_apply E side (sliceParameter side r x) (slice_off_axis S.completion side r x) w
  have hspecial (n : ℕ) (x : Z) :
      ∃ g : SU2, ∀ w, act (g : Matrix2) (L x w) = L x (f n (q x) w) :=
    special_reading E (q x) (f n (q x)) (L x) (hH n (q x)) (hD n (q x))
  choose G hG using hspecial
  have hread (n : ℕ) (x : Z) (w : E.Fiber (q x)) :
      act (G n x : Matrix2) (C x w) = C x (f n (q x) w) := by
    rw [hL, hL]
    exact hG n x w
  refine ⟨G, hread, ?_, ?_⟩
  · intro n
    exact window_continuity E side r U (f n) (G n) hU (hf n) (hread n)
  · intro x A V K M hK hM hC
    refine relative_product A (L x) V K (fun n => G n x) M ?_ ?_ hC
    · intro n w
      have hk := hK n w
      rw [hL, hL] at hk
      exact hk
    · intro n w
      change act (G n x : Matrix2) (L x w) = L x (A.symm (act (M n) (A w)))
      rw [hM, A.symm_apply_apply]
      exact hG n x w

end KnotHolonomy.ProofExecution20261113.OriginalTheActualContinuousWindowActionHasASpecialUnitaryReadingInTheOriginalEndFrame
