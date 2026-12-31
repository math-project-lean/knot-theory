import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactDeckTensorDescendsThroughItsActualAtlas
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
import KnotHolonomy.ProofExecution20261113.OriginalGoodAffineWindowsHaveTheirActualCoulombGauges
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
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead actualAd unitaryFrame the_original_adjoint_rows_read_the_same_unitary_matrix)
open OriginalDeckConnectionHasItsActualSmallEnergyCoulombGauge (integerDeck integerRotationEntry integerLift)
open OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCoverRowsIntertwineTheirActualDeckActions

universe u

open ASDSectors (SU2Model)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open private unitaryFrame_inverse_apply matrix_inverse_left from
  KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open private actual_deck_coordinate_tangent from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private global_adjoint_smooth_section_with_value original_cover_local_adjoint_lift_is_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

set_option backward.isDefEq.respectTransparency false

section
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
  {G : Completion.Geometry disk} {E : ASDSectors.FramedSU2Bundle.{u} disk G}

private theorem chart_actions (C : ASDAdjoint.OrbifoldChart E ν omega) (k : ℤ) :
    (∃ R : E4 ≃ₗᵢ[ℝ] E4, ∀ x, R x = integerDeck ν k x) ∧
    (∀ T : V, C.isotropy k T = actualAd (integerLift ν C.ell k) T) ∧
    (∀ T : V, C.isotropy (-k) T = actualAd (integerLift ν C.ell k)⁻¹ T) := by
  let : NeZero ν := ⟨Nat.ne_of_gt C.positive_order⟩
  let τ := actualFiniteDeckLift ν C.ell
  let g (m : ℤ) : DeckGroup ν := Multiplicative.ofAdd (m : ZMod ν)
  obtain ⟨O,hO,_,_,_,_,hτ,hOne,hMul,_,hAct⟩ :=
    the_same_original_finite_deck_keeps_its_actual_spatial_and_adjoint_actions ν C.ell
  have lift (m : ℤ) : τ (g m) = integerLift ν C.ell m := hτ m
  have neg (m : ℤ) : integerLift ν C.ell (-m) = (integerLift ν C.ell m)⁻¹ := by
    rw [← lift, ← lift]
    apply eq_inv_of_mul_eq_one_left
    change actualFiniteDeckLift ν C.ell (g (-m)) * actualFiniteDeckLift ν C.ell (g m) = 1
    rw [← hMul, show g (-m) * g m = 1 by simp [g], hOne]
  have frame (m : ℤ) (v : SU2Model) :
      unitaryFrame (integerLift ν C.ell m) v = ASDAdjoint.deckUnitaryAction ν C.ell m v := by
    rw [← lift]
    apply WithLp.ofLp_injective 2
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (τ (g m) : Matrix2) v).ofLp =
      (ASDAdjoint.deckUnitaryAction ν C.ell m v).ofLp
    rw [Matrix.ofLp_toEuclideanCLM]
    exact congrArg (fun x : SU2Model => x.ofLp) (hAct m v)
  have act (m : ℤ) (T : V) :
      C.isotropy m T = actualAd (integerLift ν C.ell m) T := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (C.isotropy m T) v =
      unitaryFrame (integerLift ν C.ell m)
        (ASDAdjoint.AdjointFiber.toEnd SU2Model T ((unitaryFrame (integerLift ν C.ell m)).symm v))
    rw [C.isotropy_actual, ← frame, ← frame, neg, unitaryFrame_inverse_apply]
    rfl
  exact ⟨⟨O (g k),hO k⟩,act k,fun T => by rw [act,neg]⟩

private theorem bracket_covariance (U : SU2) (X Y : V) :
    bracket (actualAd U X) (actualAd U Y) = actualAd U (bracket X Y) := by
  obtain ⟨hinj,hsub,_,hbr,had⟩ := the_original_adjoint_rows_read_the_same_unitary_matrix
  apply hinj
  simp only [hbr,had,mul_sub,sub_mul,mul_assoc]
  have cancel (A : Matrix2) :
      (↑(U⁻¹ : SU2) : Matrix2) * ((U : Matrix2) * A) = A := by
    rw [← mul_assoc, matrix_inverse_left, one_mul]
  simp only [cancel]

private theorem read_same_section (C : ASDAdjoint.OrbifoldChart E ν omega)
    (k : ℤ) (z w : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (hw : w.val = integerDeck ν k z.val)
    (hp : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z)
    (σ : ASDAdjoint.Section E) :
    C.fiberIsometry w (σ (ASDAdjoint.coverPoint ν C.chart w)) =
      C.isotropy k (C.fiberIsometry z (σ (ASDAdjoint.coverPoint ν C.chart z))) := by
  have transport {p q : ASDGeometry.Complement G} (h : p = q) :
      σ p = h.symm ▸ σ q := by
    subst q
    rfl
  rw [transport hp]
  exact C.deck_fibers k z w hw hp _

private theorem differentiate_lift (C : ASDAdjoint.OrbifoldChart E ν omega)
    (k : ℤ) (R : E4 ≃ₗᵢ[ℝ] E4) (hR : ∀ x, R x = integerDeck ν k x)
    (z w : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (hw : w.val = integerDeck ν k z.val) (σ : ASDAdjoint.Section E)
    (hσ : ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C σ)
      (ASDAdjoint.OffAxisSource (G := G) ν C.chart)) (v : E4) :
    fderiv ℝ (ASDAdjoint.localLift E C σ) w.val (R v) =
      C.isotropy k (fderiv ℝ (ASDAdjoint.localLift E C σ) z.val v) := by
  let F := ASDAdjoint.localLift E C σ
  let U := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let r := R.toContinuousLinearEquiv.toContinuousLinearMap
  let t := (C.isotropy k).toContinuousLinearEquiv.toContinuousLinearMap
  have he : r z.val = w.val := (hR _).trans hw.symm
  have read (x : ↥U) : F x.val = C.fiberIsometry x (σ (ASDAdjoint.coverPoint ν C.chart x)) :=
    dite_eq_left x.property
  have germ : (F ∘ r) =ᶠ[𝓝 z.val] (t ∘ F) := by
    filter_upwards [C.offAxis_open.mem_nhds z.property] with x hx
    obtain ⟨y,hy,hval,_⟩ := actual_deck_coordinate_tangent E C k ⟨x,hx⟩
    have hr : r x = y.val := (hR x).trans hval.symm
    change F (r x) = C.isotropy k (F x)
    rw [hr, read y, show F x = _ from read ⟨x,hx⟩]
    exact read_same_section C k ⟨x,hx⟩ y hval hy σ
  have dz : DifferentiableAt ℝ F z.val :=
    (hσ.contDiffAt (C.offAxis_open.mem_nhds z.property)).differentiableAt (by simp)
  have dw : DifferentiableAt ℝ F (r z.val) := by
    rw [he]
    exact (hσ.contDiffAt (C.offAxis_open.mem_nhds w.property)).differentiableAt (by simp)
  have left := dw.hasFDerivAt.comp z.val (r.hasFDerivAt (x := z.val))
  have right := (t.hasFDerivAt (x := F z.val)).comp z.val dz.hasFDerivAt
  have eq := left.fderiv.symm.trans ((germ.fderiv_eq (𝕜 := ℝ)).trans right.fderiv)
  rw [he] at eq
  exact congrArg (fun A : E4 →L[ℝ] V => A v) eq
end

private theorem connection_at_deck_points
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (C : ASDAdjoint.OrbifoldChart S.bundle ν omega)
    (B : E4 → E4 →L[ℝ] V →L[ℝ] V)
    (hB : ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val
      S.nativeAdjoint B)
    (k : ℤ) (R : E4 ≃ₗᵢ[ℝ] E4) (hR : ∀ x, R x = integerDeck ν k x)
    (z w : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart)
    (hw : w.val = integerDeck ν k z.val)
    (hp : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z)
    (ht : ∀ v : E4, (ASDAdjoint.coverTangent ν C.chart w (R v) : Model 4) =
      (ASDAdjoint.coverTangent ν C.chart z v : Model 4))
    (v : E4) (T : V) :
    B w.val (integerDeck ν k v) (C.isotropy k T) = C.isotropy k (B z.val v T) := by
  let G := S.completion
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let p := ASDAdjoint.coverPoint ν C.chart
  obtain ⟨σ,hσ,hval⟩ := global_adjoint_smooth_section_with_value S (p z)
    ((C.fiberIsometry z).symm T)
  have hz : ASDAdjoint.localLift S.bundle C σ z.val = T := by
    have h : ASDAdjoint.localLift S.bundle C σ z.val = C.fiberIsometry z (σ (p z)) :=
      dite_eq_left z.property
    rw [h,hval,LinearIsometryEquiv.apply_symm_apply]
  have hwσ : ASDAdjoint.localLift S.bundle C σ w.val = C.isotropy k T := by
    have h : ASDAdjoint.localLift S.bundle C σ w.val = C.fiberIsometry w (σ (p w)) :=
      dite_eq_left w.property
    exact h.trans ((read_same_section C k z w hw hp σ).trans
      (congrArg (C.isotropy k) (by
        change C.fiberIsometry z (σ (p z)) = T
        rw [hval,LinearIsometryEquiv.apply_symm_apply])))
  have smooth := original_cover_local_adjoint_lift_is_smooth S.bundle S.adjoint C σ hσ
  have deriv := differentiate_lift C k R hR z w hw σ smooth v
  have dz := hB.2.2 σ hσ z v
  have dw := hB.2.2 σ hσ w (R v)
  rw [fderivWithin_of_isOpen C.offAxis_open z.property, hz] at dz
  rw [fderivWithin_of_isOpen C.offAxis_open w.property, hwσ, deriv] at dw
  let D := S.nativeAdjoint.val
  let u : Model 4 := ASDAdjoint.coverTangent ν C.chart z v
  have native :
      C.fiberIsometry w (D σ (p w) (ASDAdjoint.coverTangent ν C.chart w (R v))) =
        C.isotropy k (C.fiberIsometry z (D σ (p z) u)) := by
    calc
      _ = C.fiberIsometry w (D σ (p w) u) :=
        congrArg (fun x : Model 4 => C.fiberIsometry w (D σ (p w) x)) (ht v)
      _ = _ := read_same_section C k z w hw hp (fun q => D σ q u)
  rw [← hR]
  apply add_left_cancel (a := C.isotropy k (fderiv ℝ (ASDAdjoint.localLift S.bundle C σ) z.val v))
  rw [dw, ← map_add, dz]
  exact native


theorem the_actual_cover_connection_and_its_native_rows_intertwine_each_integer_deck_action :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (B : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
      (L : (V →L[ℝ] V) →L[ℝ] V),
      let C := S.atlas.charts s
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let e := S4StereographicMetric.basis
      let atRow := fun (a : ASDAdjoint.CovariantTensor S.bundle 1) (z : ↥U₀) (i : Fin 4) =>
        L (B z.val (e i)) + C.fiberIsometry z (a (ASDAdjoint.coverPoint ν C.chart z)
          ![ASDAdjoint.coverTangent ν C.chart z (e i)])
      ASDAdjoint.CoverConnectionCondition S.bundle C S.adjoint S.reference.val.val S.nativeAdjoint B →
      Function.LeftInverse L bracket →
      ∀ (k : ℤ) (z : ↥U₀), ∃ w : ↥U₀, w.val = integerDeck ν k z.val ∧
        ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z ∧
        (∀ (v : E4) (T : V), B w.val (integerDeck ν k v) (C.isotropy k T) =
          C.isotropy k (B z.val v T)) ∧
        ((∀ i, bracket (L (B z.val (e i))) = B z.val (e i)) →
         (∀ i, bracket (L (B w.val (e i))) = B w.val (e i)) →
         ∀ (a : ASDAdjoint.CovariantTensor S.bundle 1) (i : Fin 4), atRow a z i =
           ∑ j, integerRotationEntry ν k j i • actualAd (integerLift ν C.ell k)⁻¹ (atRow a w j)) := by
  intro K disk ν omega S G
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  intro s B L C U₀ e atRow hB hL k z
  obtain ⟨⟨R,hR⟩,hAct,hInv⟩ := chart_actions C k
  obtain ⟨w,hp,hw,ht⟩ := actual_deck_coordinate_tangent S.bundle C k z
  have tangent (v : E4) : (ASDAdjoint.coverTangent ν C.chart w (R v) : Model 4) =
      (ASDAdjoint.coverTangent ν C.chart z v : Model 4) := by
    have he : (fun x => R x) = ASDAdjoint.deckCoordinates ν k := funext hR
    have hd : fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val =
        R.toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [← he]
      exact (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := z.val)).fderiv
    have h := ht v
    rw [hd] at h
    exact h
  have equiv := connection_at_deck_points S C B hB k R hR z w hw hp tangent
  refine ⟨w,hw,hp,equiv,?_⟩
  intro hz hwB a i
  let U := integerLift ν C.ell k
  have decomp : ∑ j, integerRotationEntry ν k j i • e j = R (e i) := by
    rw [hR]
    simpa only [integerRotationEntry,e,S4StereographicMetric.basis,EuclideanSpace.basisFun_apply]
      using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr' (integerDeck ν k (e i))
  have range : bracket (L (B w.val (R (e i)))) = B w.val (R (e i)) := by
    rw [← decomp]
    simp only [map_sum,map_smul,hwB]
  have readB : L (B w.val (R (e i))) = C.isotropy k (L (B z.val (e i))) := by
    apply hL.injective
    rw [range]
    apply ContinuousLinearMap.ext
    intro Y
    obtain ⟨T,rfl⟩ := (C.isotropy k).surjective Y
    rw [hR,equiv,hAct,hAct,hAct,bracket_covariance,hz]
  let p := ASDAdjoint.coverPoint ν C.chart
  let t := ASDAdjoint.coverTangent ν C.chart
  have readA :
      C.fiberIsometry w (a (p w) ![t w (R (e i))]) =
        C.isotropy k (C.fiberIsometry z (a (p z) ![t z (e i)])) := by
    calc
      _ = C.fiberIsometry w (a (p w) ![t z (e i)]) :=
        congrArg (fun x : Model 4 => C.fiberIsometry w (a (p w) ![x])) (tangent (e i))
      _ = _ := read_same_section C k z w hw hp (fun q => a q ![t z (e i)])
  let A := (a (p w)).toContinuousLinearMap (fun _ => 0) 0
  let W : E4 →L[ℝ] V := (L.comp (B w.val)) +
    (C.fiberIsometry w).toContinuousLinearEquiv.toContinuousLinearMap.comp (A.comp (t w))
  have evalW (x : E4) : W x = L (B w.val x) + C.fiberIsometry w (a (p w) ![t w x]) := by
    have upd : Function.update (fun _ : Fin 1 => (0 : TangentSpace (𝓡 4) (p w))) 0 (t w x) =
        ![t w x] := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simp
    change L (B w.val x) + C.fiberIsometry w
      (a (p w) (Function.update (fun _ => 0) 0 (t w x))) = _
    rw [upd]
  have readW : W (R (e i)) = C.isotropy k (atRow a z i) := by
    rw [evalW, readB, readA, ← map_add]

  calc
    atRow a z i = C.isotropy (-k) (W (R (e i))) := by
      rw [readW, ← C.isotropy_add, neg_add_cancel, C.isotropy_zero]
      rfl
    _ = actualAd U⁻¹ (W (∑ j, integerRotationEntry ν k j i • e j)) := by
      rw [decomp,hInv]
    _ = _ := by
      simp only [map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [evalW]


end KnotHolonomy.ProofExecution20261113.OriginalNativeCoverRowsIntertwineTheirActualDeckActions
