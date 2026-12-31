import KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAdjointDirectionsGiveTheSameExactExteriorCancellation
import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open scoped InnerProductSpace
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAdjointDirectionsGiveTheSameExactExteriorCancellation
local notation "H" => HilbertSU2

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis

universe u

/-- The trace test is on the original complex vector space. The real
submodule defining adjoint vectors retains the complex trace equation. -/
private theorem scalar_must_vanish
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (hdim : Module.finrank ℂ V = 2)
    (n : ASDAdjoint.AdjointFiber V) (z : ℂ)
    (hz : ∀ a : V, ASDAdjoint.AdjointFiber.toEnd V n a = z • a) :
    z = 0 := by
  let L := (ASDAdjoint.AdjointFiber.toEnd V n).toLinearMap
  have htr : LinearMap.trace ℂ V L = 0 := n.property.2
  have hL : L = z • LinearMap.id := by
    apply LinearMap.ext
    intro a
    exact hz a
  rw [hL, map_smul, LinearMap.trace_id, hdim] at htr
  simp only [smul_eq_mul] at htr
  exact (mul_eq_zero.mp htr).resolve_right (by norm_num)

/-- Faithfulness here concerns the inclusion into endomorphisms and
does not require any comparison of operator and Frobenius norms. -/
private theorem no_scalar_unit
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [CompleteSpace V]
    (hdim : Module.finrank ℂ V = 2)
    (n : ASDAdjoint.AdjointFiber V) (hn : ‖n‖ = 1) :
    ¬ ∃ z : ℂ, ∀ a : V, ASDAdjoint.AdjointFiber.toEnd V n a = z • a := by
  rintro ⟨z, hz⟩
  have hz0 := scalar_must_vanish hdim n z hz
  have hn0 : n = 0 := by
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd V n = (0 : V →L[ℂ] V)
    apply ContinuousLinearMap.ext
    intro a
    change ASDAdjoint.AdjointFiber.toEnd V n a = 0
    rw [hz, hz0, zero_smul]
  rw [hn0, norm_zero] at hn
  exact zero_ne_one hn

/-- Evaluate a framed operator on the image of an actual test vector.
Only the inverse laws for the frame are used. -/
private theorem act_in_frame
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] SU2Model) (L : V →L[ℂ] V)
    (M : SU2Model →L[ℂ] SU2Model)
    (hM : ∀ w : SU2Model, M w = U (L (U.symm w)))
    (a : V) :
    M (U a) = U (L a) := by
  rw [hM, U.symm_apply_apply]

/-- A common unitary frame sends the two ordered products into the
respective products of model operators. -/
private theorem commute_in_frame
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] SU2Model) (L R : V →L[ℂ] V)
    (M N : SU2Model →L[ℂ] SU2Model)
    (hM : ∀ w : SU2Model, M w = U (L (U.symm w)))
    (hN : ∀ w : SU2Model, N w = U (R (U.symm w)))
    (h : ∀ a : V, L (R a) = R (L a)) :
    M.toLinearMap.comp N.toLinearMap = N.toLinearMap.comp M.toLinearMap := by
  apply LinearMap.ext
  intro w
  obtain ⟨a, rfl⟩ := U.surjective w
  change M (N (U a)) = N (M (U a))
  calc
    M (N (U a)) = M (U (R a)) :=
      congrArg M (act_in_frame U R N hN a)
    _ = U (L (R a)) := act_in_frame U L M hM (R a)
    _ = U (R (L a)) := congrArg U (h a)
    _ = N (U (L a)) := (act_in_frame U R N hN (L a)).symm
    _ = N (M (U a)) :=
      congrArg N (act_in_frame U L M hM a).symm

private abbrev standardBasis := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

/-- Check each column in the standard orthonormal basis. This is what
fixes the multiplication order when passing to Hilbert coordinates. -/
private theorem read_model (T : ASDAdjoint.AdjointModel) :
    toMatrix (modelLinearEquiv T) =
      LinearMap.toMatrix standardBasis standardBasis
        (ASDAdjoint.AdjointFiber.toEnd SU2Model T).toLinearMap := by
  rw [modelLinearEquiv_full_value]
  ext i j
  simp [ASDAdjoint.modelMatrix, LinearMap.toMatrix_apply, standardBasis]

private theorem read_product (A B : ASDAdjoint.AdjointModel) :
    toMatrix (modelLinearEquiv A) * toMatrix (modelLinearEquiv B) =
      LinearMap.toMatrix standardBasis standardBasis
        ((ASDAdjoint.AdjointFiber.toEnd SU2Model A).toLinearMap.comp
          (ASDAdjoint.AdjointFiber.toEnd SU2Model B).toLinearMap) := by
  rw [read_model, read_model,
    LinearMap.toMatrix_comp standardBasis standardBasis standardBasis]

/-- The Hilbert bracket is detected by the literal commutator in the
ambient matrix algebra. -/
private theorem bracket_zero_of_products (j t : H)
    (h : toMatrix j * toMatrix t = toMatrix t * toMatrix j) :
    adjoint (toActual j) t = 0 := by
  have hm : toMatrix (adjoint (toActual j) t) = 0 := by
    rw [toMatrix_adjoint, toActual_coe, sub_eq_zero]
    exact h
  apply toActual.injective
  apply Subtype.ext
  change toMatrix (adjoint (toActual j) t) = toMatrix 0
  rw [hm, map_zero]

private theorem zero_in_coordinates (A B : ASDAdjoint.AdjointModel)
    (h : (ASDAdjoint.AdjointFiber.toEnd SU2Model A).toLinearMap.comp
           (ASDAdjoint.AdjointFiber.toEnd SU2Model B).toLinearMap =
         (ASDAdjoint.AdjointFiber.toEnd SU2Model B).toLinearMap.comp
           (ASDAdjoint.AdjointFiber.toEnd SU2Model A).toLinearMap) :
    adjoint (toActual (modelLinearEquiv A)) (modelLinearEquiv B) = 0 := by
  apply bracket_zero_of_products
  rw [read_product, read_product, h]

/-- The double bracket forces a linear dependence before any division.
In particular the transported axis need not have unit length. -/
private theorem dependence (j t : H)
    (h : adjoint (toActual j) t = 0) :
    ⟪j, j⟫_ℝ • t = ⟪t, j⟫_ℝ • j := by
  have hd :=
    (the_two_unit_adjoint_directions_give_the_same_exact_exterior_cancellation
      j t j j).2.1
  change adjoint (toActual (adjoint (toActual j) t)) j =
    (4 : ℝ) • (⟪j, j⟫_ℝ • t - ⟪t, j⟫_ℝ • j) at hd
  have hz : adjoint (toActual (adjoint (toActual j) t)) j = 0 := by
    rw [h, map_zero, adjoint_apply, zero_lie, map_zero]
  rw [hz] at hd
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd.symm).resolve_left (by norm_num))

private theorem coordinate_multiple (j t : H)
    (hj : j ≠ 0) (h : adjoint (toActual j) t = 0) :
    ∃ c : ℝ, t = c • j := by
  have hpos : ⟪j, j⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hj)
  refine ⟨(⟪j, j⟫_ℝ)⁻¹ * ⟪t, j⟫_ℝ, ?_⟩
  calc
    t = ((⟪j, j⟫_ℝ)⁻¹ * ⟪j, j⟫_ℝ) • t := by
      rw [inv_mul_cancel₀ hpos, one_smul]
    _ = (⟪j, j⟫_ℝ)⁻¹ • (⟪j, j⟫_ℝ • t) := mul_smul _ _ _
    _ = (⟪j, j⟫_ℝ)⁻¹ • (⟪t, j⟫_ℝ • j) := by rw [dependence j t h]
    _ = _ := (mul_smul _ _ _).symm

/-- Recover the coefficient in the original inner product, where
normalization is known. No metric is pulled through the trivialization. -/
private theorem recover_projection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e : V ≃ₗ[ℝ] H) (n T : V) (hn : ‖n‖ = 1)
    (h : adjoint (toActual (e n)) (e T) = 0) :
    T = ⟪n, T⟫_ℝ • n := by
  have hn0 : n ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  have hj : e n ≠ 0 := by
    intro he
    apply hn0
    exact e.injective (he.trans (map_zero e).symm)
  obtain ⟨c, hc⟩ := coordinate_multiple (e n) (e T) hj h
  have hT : T = c • n := by
    apply e.injective
    rw [map_smul]
    exact hc
  have hcoef : ⟪n, T⟫_ℝ = c := by
    rw [hT, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one]
  rw [hcoef]
  exact hT

theorem every_commuting_adjoint_in_the_actual_rank_two_fiber_is_a_real_multiple_of_its_unit_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    ∀ (q : P) (n : ASDAdjoint.Fiber E q), ‖n‖ = 1 →
      Module.finrank ℂ (E.Fiber q) = 2 ∧
      (¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ n a = z • a) ∧
      ∀ T : ASDAdjoint.Fiber E q,
        (∀ s : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ n
          (ASDAdjoint.AdjointFiber.toEnd _ T s) =
          ASDAdjoint.AdjointFiber.toEnd _ T (ASDAdjoint.AdjointFiber.toEnd _ n s)) →
        T = ⟪n, T⟫_ℝ • n := by
  intro K disk ν omega S W P E q n hn
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  -- Use a single chart, based at the point of evaluation.
  let τ := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  have hq : q ∈ τ.baseSet :=
    mem_baseSet_trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q
  let U : E.Fiber q ≃ₗᵢ[ℂ] SU2Model := S.adjoint.unitaryFrame q q hq
  have hdim : Module.finrank ℂ (E.Fiber q) = 2 := by
    calc
      Module.finrank ℂ (E.Fiber q) = Module.finrank ℂ SU2Model :=
        U.toLinearEquiv.finrank_eq
      _ = 2 := finrank_euclideanSpace_fin
  refine ⟨hdim, no_scalar_unit hdim n hn, ?_⟩
  intro T hcomm
  let e : ASDAdjoint.Fiber E q ≃L[ℝ] ASDAdjoint.AdjointModel :=
    τ.continuousLinearEquivAt ℝ q hq
  let read : ASDAdjoint.Fiber E q ≃ₗ[ℝ] H :=
    e.toLinearEquiv.trans modelLinearEquiv
  -- The action of the chart is pinned on every actual endomorphism.
  have hframe (A : ASDAdjoint.Fiber E q) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (e A) =
        ASDAdjoint.conjugateInFrame E q U A :=
    S.adjoint.frame_conjugation q q hq A
  have hact (A : ASDAdjoint.Fiber E q) (w : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (e A) w =
        U (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) A (U.symm w)) := by
    exact congrArg (fun L : SU2Model →L[ℂ] SU2Model => L w) (hframe A)
  have hmodel :=
    commute_in_frame U
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) n)
      (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) T)
      (ASDAdjoint.AdjointFiber.toEnd SU2Model (e n))
      (ASDAdjoint.AdjointFiber.toEnd SU2Model (e T))
      (hact n) (hact T) hcomm
  have hzero : adjoint (toActual (read n)) (read T) = 0 :=
    zero_in_coordinates (e n) (e T) hmodel
  exact recover_projection read n T hn hzero

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let E := S.bundle
    ∀ (q : P) (n : ASDAdjoint.Fiber E q), ‖n‖ = 1 →
      Module.finrank ℂ (E.Fiber q) = 2 ∧
      (¬ ∃ z : ℂ, ∀ a : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ n a = z • a) ∧
      ∀ T : ASDAdjoint.Fiber E q,
        (∀ s : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ n
          (ASDAdjoint.AdjointFiber.toEnd _ T s) =
          ASDAdjoint.AdjointFiber.toEnd _ T (ASDAdjoint.AdjointFiber.toEnd _ n s)) →
        T = ⟪n, T⟫_ℝ • n := every_commuting_adjoint_in_the_actual_rank_two_fiber_is_a_real_multiple_of_its_unit_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryCommutingAdjointInTheActualRankTwoFiberIsARealMultipleOfItsUnitAxis
