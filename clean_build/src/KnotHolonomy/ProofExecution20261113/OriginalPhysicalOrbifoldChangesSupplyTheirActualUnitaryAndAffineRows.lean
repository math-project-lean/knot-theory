import KnotHolonomy.ProofExecution20261113.OriginalOrbifoldTransitionsDifferentiateTheSameActualNativeReference
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open ASDSectors (SU2Model)
open OriginalOrbifoldTransitionsDifferentiateTheSameActualNativeReference
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 32000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbifoldChangesSupplyTheirActualUnitaryAndAffineRows

universe u

open private opEquiv readInFrame readInFrame_value compare_frames_at_same_point
  transport_adjoint_value from
  KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
open private conjugation from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndFrobeniusHasItsSmoothEquivariantSU2Retraction
open private matrixOperator matrixOperator_read from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature

/- Compare the given unitary frames over the same physical point first.
   This comparison is pointwise and requires no lift of the chart family. -/
private theorem forward_frame_operator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry disk} {E : ASDSectors.FramedSU2Bundle.{u} disk G}
    {C C' : ASDAdjoint.OrbifoldChart E ν omega}
    (F : ASDAdjoint.OrbifoldTransition E C C')
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (w : ASDAdjoint.OffAxisSource (G := G) ν C'.chart)
    (hz : z.val ∈ F.change.source) (hw : w.val = F.change z.val)
    (h : ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z) :
    ∃ U : SU2Model ≃ₗᵢ[ℂ] SU2Model, ∀ (x : V) (v : SU2Model),
      U (ASDAdjoint.AdjointFiber.toEnd SU2Model x (U.symm v)) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (F.linear z.val x) v := by
  classical
  let M := ASDGeometry.Complement G
  let _ : ∀ q : M, NormedAddCommGroup (E.Fiber q) := ASDSectors.FramedSU2Bundle.normedFiber E
  let _ : ∀ q : M, InnerProductSpace ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.hermitianFiber E
  let _ : ∀ q : M, NormedSpace ℝ (E.Fiber q) := ASDSectors.FramedSU2Bundle.realNormedFiber E
  let _ : ∀ q : M, IsScalarTower ℝ ℂ (E.Fiber q) := ASDSectors.FramedSU2Bundle.scalarTower E
  let _ : ∀ q : M, FiniteDimensional ℂ (E.Fiber q) := ASDAdjoint.fiberFiniteDimensional E
  let _ : ∀ q : M, CompleteSpace (E.Fiber q) := ASDAdjoint.fiberCompleteSpace E
  let e := C.unitaryFrame z
  let f := C'.unitaryFrame w
  let U : SU2Model ≃ₗᵢ[ℂ] SU2Model := e.symm.trans (h ▸ f)
  let Y := fun p : M => ASDAdjoint.FrobeniusEnd (E.Fiber p)
  have hCompare (x : Y (ASDAdjoint.coverPoint ν C.chart z)) :
      conjugation U.toContinuousLinearEquiv (readInFrame e x) = readInFrame f (h.symm ▸ x) :=
    compare_frames_at_same_point E.Fiber h e f x
  have hAdj (x : V) : conjugation U.toContinuousLinearEquiv x.val = (F.linear z.val x).val := by
    let t₀ := (C.fiberIsometry z).symm x
    let t₁ : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C'.chart w) := h.symm ▸ t₀
    have he : readInFrame e t₀.val = (C.fiberIsometry z t₀).val := by
      apply opEquiv.injective
      rw [readInFrame_value,opEquiv.apply_symm_apply]
      exact (C.frame_conjugation z t₀).symm
    have hf : readInFrame f t₁.val = (C'.fiberIsometry w t₁).val := by
      apply opEquiv.injective
      rw [readInFrame_value,opEquiv.apply_symm_apply]
      exact (C'.frame_conjugation w t₁).symm
    have hL₀ : C.fiberIsometry z t₀ = x := (C.fiberIsometry z).apply_symm_apply x
    have hAct : F.linear z.val (C.fiberIsometry z t₀) = C'.fiberIsometry w t₁ :=
      F.actual_transition z w hz hw h t₀
    have hTrans : (h.symm ▸ t₀.val : Y (ASDAdjoint.coverPoint ν C'.chart w)) = t₁.val :=
      transport_adjoint_value E.Fiber h t₀
    rw [← hL₀, ← he, hCompare, hTrans, hf]
    rw [← hAct, hL₀]
  refine ⟨U,?_⟩
  intro x v
  exact congrArg (fun T => opEquiv T v) (hAdj x)

/- The inverse frame is represented by U.symm.  Its adjoint is U, which
   gives both identities in the matrix algebra and fixes the side of D. -/
private theorem inverse_frame_matrix
    (T : V ≃ₗᵢ[ℝ] V) (U : SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hU : ∀ (x : V) (v : SU2Model),
      U (ASDAdjoint.AdjointFiber.toEnd SU2Model x (U.symm v)) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (T x) v) :
    ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
      ∀ a : V, matrixRead (T.symm a) = D * matrixRead a * star D := by
  let D := matrixOperator.symm (U.symm : SU2Model →L[ℂ] SU2Model)
  have hD : matrixOperator D = (U.symm : SU2Model →L[ℂ] SU2Model) :=
    matrixOperator.apply_symm_apply _
  have hS : matrixOperator (star D) = (U : SU2Model →L[ℂ] SU2Model) := by
    rw [map_star, hD]
    exact U.symm.star_eq_symm
  refine ⟨D,?_,?_,?_⟩
  · apply matrixOperator.injective
    change matrixOperator (star D * D) = matrixOperator 1
    rw [map_mul, hS, hD, map_one]
    apply ContinuousLinearMap.ext
    intro v
    exact U.apply_symm_apply v
  · apply matrixOperator.injective
    change matrixOperator (D * star D) = matrixOperator 1
    rw [map_mul, hD, hS, map_one]
    apply ContinuousLinearMap.ext
    intro v
    exact U.symm_apply_apply v
  · intro a
    apply matrixOperator.injective
    change matrixOperator (matrixRead (T.symm a)) = matrixOperator (D * matrixRead a * star D)
    rw [matrixOperator_read, map_mul, map_mul, hD, hS, matrixOperator_read]
    apply ContinuousLinearMap.ext
    intro v
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (T.symm a) v =
      U.symm (ASDAdjoint.AdjointFiber.toEnd SU2Model a (U v))
    apply U.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hh := hU (T.symm a) (U v)
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] at hh
    exact hh

private theorem signed_difference_of_brackets
    (τ : V ≃ₗᵢ[ℝ] V) (D : Matrix2) (hD : star D * D = 1)
    (hread : ∀ a : V, matrixRead (τ a) = D * matrixRead a * star D)
    (x y a : V) :
    τ (bracket y a) - bracket x (τ a) = bracket (τ a) (x - τ y) := by
  obtain ⟨hinj,hsub,_,hbr,_⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  have cov : τ (bracket y a) = bracket (τ y) (τ a) := by
    apply hinj
    simp only [hbr,hread,mul_sub,sub_mul,mul_assoc]
    have cancel (A : Matrix2) : star D * (D * A) = A := by
      rw [← mul_assoc,hD,one_mul]
    simp only [cancel]
  have skew (u v : V) : bracket u v = -bracket v u := by
    apply eq_neg_iff_add_eq_zero.mpr
    have h : bracket u v = 0 - bracket v u := by
      apply hinj
      have hz : matrixRead 0 = 0 := by
        simpa using hsub u u
      rw [hsub,hz,hbr,hbr,zero_sub,neg_sub]
    rw [h, sub_add_cancel]
  rw [cov, skew (τ y) (τ a), skew x (τ a), map_sub]
  abel

private theorem spatial_expansion (v : Model 4) :
    ∑ j, v.ofLp j • S4StereographicMetric.basis j = v := by
  simpa only [S4StereographicMetric.basis, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul]
    using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' v

private theorem one_form_expansion
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    {G : Completion.Geometry disk} {E : ASDSectors.FramedSU2Bundle.{u} disk G}
    (C : ASDAdjoint.OrbifoldChart E ν omega)
    (w : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (a : ASDAdjoint.CovariantTensor E 1) (v : Model 4) :
    let e := S4StereographicMetric.basis
    let q := ASDAdjoint.coverPoint ν C.chart w
    let t := ASDAdjoint.coverTangent ν C.chart w
    C.fiberIsometry w (a q ![t v]) =
      ∑ j, v.ofLp j • C.fiberIsometry w (a q ![t (e j)]) := by
  intro e q t
  let A := (a q).toContinuousLinearMap (fun _ => 0) 0
  let W : Model 4 →L[ℝ] V :=
    (C.fiberIsometry w).toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp t)
  have evalW (x : Model 4) : W x = C.fiberIsometry w (a q ![t x]) := by
    have upd : Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 4) q)) 0 (t x) =
        ![t x] := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp
    change C.fiberIsometry w (a q (Function.update (fun _ => 0) 0 (t x))) = _
    rw [upd]
  calc
    _ = W v := (evalW v).symm
    _ = W (∑ j, v.ofLp j • e j) := congrArg W (spatial_expansion v).symm
    _ = _ := by
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [evalW]

theorem the_actual_unitary_implements_the_inverse_frame_with_the_same_affine_difference_and_signed_derivative :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (C C' : ASDAdjoint.OrbifoldChart S.bundle ν omega)
      (F : ASDAdjoint.OrbifoldTransition S.bundle C C')
      (B B' : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V),
      let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let U' := ASDAdjoint.OffAxisSource (G := G) ν C'.chart
      let τ := fun x => (F.linear x).symm
      let L := fun x => (τ x).toContinuousLinearEquiv.toContinuousLinearMap
      let P := fun x => fderiv ℝ (fun y => F.change y) x
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val S.nativeAdjoint B →
      ASDAdjoint.CoverConnectionCondition S.bundle C' S.adjoint S.reference.val.val S.nativeAdjoint B' →
      ∀ (z : ↥U), z.val ∈ F.change.source → ∃ w : ↥U',
        w.val = F.change z.val ∧
        ASDAdjoint.coverPoint ν C'.chart w = ASDAdjoint.coverPoint ν C.chart z ∧
        (∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
          ∀ a : V, matrixRead (τ z.val a) = D * matrixRead a * star D) ∧
        ∀ (r r' : Fin 4 → V),
          let e := S4StereographicMetric.basis
          let p := fun i j => (P z.val (e i)).ofLp j
          let R := fun i => r i - τ z.val (∑ j, p i j • r' j)
          (∀ i, bracket (r i) = B z.val (e i)) →
          (∀ j, bracket (r' j) = B' w.val (e j)) →
          (∀ i (a : V), (fderiv ℝ L z.val (e i)) a = bracket (τ z.val a) (R i)) ∧
          ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) i,
            r i + C.fiberIsometry z (a (ASDAdjoint.coverPoint ν C.chart z)
              ![ASDAdjoint.coverTangent ν C.chart z (e i)]) =
            τ z.val (∑ j, p i j • (r' j + C'.fiberIsometry w
              (a (ASDAdjoint.coverPoint ν C'.chart w)
                ![ASDAdjoint.coverTangent ν C'.chart w (e j)]))) + R i := by
  intro K disk ν omega S G
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro C C' F B B' U U' τ L P hB hB' z hz
  obtain ⟨w,hw,hp,_,hform,hder⟩ :=
    the_actual_inverse_orbifold_frame_intertwines_every_one_form_and_differentiates_by_the_two_native_connections
      S C C' F B B' hB hB' z hz
  obtain ⟨Q,hQ⟩ := forward_frame_operator F z w hz hw hp
  obtain ⟨D,hD,hD',hread⟩ := inverse_frame_matrix (F.linear z.val) Q hQ
  refine ⟨w,hw,hp,⟨D,hD,hD',hread⟩,?_⟩
  intro r r' e p R hr hr'
  let y := fun i => ∑ j, p i j • r' j
  have htarget (i : Fin 4) : bracket (y i) = B' w.val (P z.val (e i)) := by
    calc
      _ = ∑ j, p i j • bracket (r' j) := by
        simp only [y, map_sum, map_smul]
      _ = B' w.val (∑ j, p i j • e j) := by
        simp only [hr', map_sum, map_smul]
      _ = _ := congrArg (B' w.val) (spatial_expansion (P z.val (e i)))
  constructor
  · intro i a
    calc
      _ = τ z.val (B' w.val (P z.val (e i)) a) - B z.val (e i) (τ z.val a) :=
        hder (e i) a
      _ = τ z.val (bracket (y i) a) - bracket (r i) (τ z.val a) := by
        rw [htarget, hr]
      _ = _ := signed_difference_of_brackets (τ z.val) D hD hread (r i) (y i) a
  · intro a i
    let q := ASDAdjoint.coverPoint ν C'.chart w
    let t := ASDAdjoint.coverTangent ν C'.chart w
    let b := fun j => C'.fiberIsometry w (a q ![t (e j)])
    have expand : C'.fiberIsometry w (a q ![t (P z.val (e i))]) =
        ∑ j, p i j • b j :=
      one_form_expansion C' w a (P z.val (e i))
    have splitSum : (∑ j, p i j • (r' j + b j)) =
        y i + ∑ j, p i j • b j := by
      simp only [smul_add, Finset.sum_add_distrib, y]
    rw [hform a (e i)]
    change r i + τ z.val (C'.fiberIsometry w (a q ![t (P z.val (e i))])) =
      τ z.val (∑ j, p i j • (r' j + b j)) + (r i - τ z.val (y i))
    rw [expand, splitSum, map_add]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalOrbifoldChangesSupplyTheirActualUnitaryAndAffineRows
