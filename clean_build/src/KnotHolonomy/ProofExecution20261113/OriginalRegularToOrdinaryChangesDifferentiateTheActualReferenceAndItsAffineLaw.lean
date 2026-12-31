import KnotHolonomy.ProofExecution20261113.OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDOrbifoldOverlapCarriesItsActualFullEndTransition
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDeckKeepsItsActualSpatialAndAdjointActions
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
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 26000000
set_option maxRecDepth 20000
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange
open OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
set_option maxHeartbeats 34000000

namespace KnotHolonomy.ProofExecution20261113.OriginalRegularToOrdinaryChangesDifferentiateTheActualReferenceAndItsAffineLaw

universe u

/-- Agreement of every entry in the fixed coefficient basis identifies
the operator on all of the adjoint model. -/
private theorem recover_ordinary_operator
    (B : V →L[ℝ] V) (r : V)
    (h : ∀ k l : Fin ASDDomains.coefficientDimension,
      ASDDomains.coefficientBasis.repr
        (B (ASDDomains.coefficientBasis l)) k =
      ASDDomains.coefficientBasis.repr
        (bracket r (ASDDomains.coefficientBasis l)) k) :
    B = bracket r := by
  let b := ASDDomains.coefficientBasis
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro l
  apply b.repr.injective
  apply Finsupp.ext
  intro k
  exact h k l

/-- Differentiate the spatial transition on its open source, then pull
the ordinary reference coefficients back with its four columns. -/
private theorem smooth_pulled_difference
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (W U : Set (Model 4)) (r r' : Fin 4 → Model 4 → V)
    (τ : Model 4 → V ≃ₗᵢ[ℝ] V)
    (hW : W = F.source) (hU : F.target ⊆ U)
    (hF : ContDiffOn ℝ ∞ F F.source)
    (hr : ∀ i, ContDiffOn ℝ ∞ (r i) W ∧ ContDiffOn ℝ ∞ (r' i) U)
    (hL : ContDiffOn ℝ ∞
      (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) W) :
    let e := S4StereographicMetric.basis
    let p := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
    ∀ i, ContDiffOn ℝ ∞ (fun z =>
      r i z - τ z (∑ j, p i j z • r' j (F z))) W := by
  intro e p i
  let dF := fderiv ℝ (fun w => F w)
  have hdF : ContDiffOn ℝ ∞ dF W := by
    rw [hW]
    exact ((contDiffOn_infty_iff_fderiv_of_isOpen F.open_source).mp hF).2
  have hdFi : ContDiffOn ℝ ∞ (fun z => dF z (e i)) W :=
    hdF.clm_apply contDiffOn_const
  have hp (j : Fin 4) : ContDiffOn ℝ ∞ (p i j) W :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hdFi
  have hFW : ContDiffOn ℝ ∞ F W := hW.symm ▸ hF
  have hmaps : MapsTo F W U := by
    intro z hz
    exact hU (F.map_source (hW ▸ hz))
  have hcomp (j : Fin 4) :
      ContDiffOn ℝ ∞ (fun z => r' j (F z)) W :=
    (hr j).2.comp hFW hmaps
  have hsum : ContDiffOn ℝ ∞
      (fun z => ∑ j, p i j z • r' j (F z)) W := by
    apply ContDiffOn.sum
    intro j _
    exact (hp j).smul (hcomp j)
  exact (hr i).1.sub (hL.clm_apply hsum)

/-- Transport the already evaluated linear reading, whose codomain no
longer depends on the base point. This applies to the native derivative
and to the evaluation of an arbitrary covariant one-form. -/
private theorem linear_reading_at_equal_points
    {P : Type*}
    (C : P → Model 4 →L[ℝ] V)
    (x y : P) (hxy : y = x)
    (d : Model 4) (t : Fin 4 → Model 4) (p : Fin 4 → ℝ)
    (hd : d = ∑ j, p j • t j) :
    C x d = ∑ j, p j • C y (t j) := by
  calc
    C x d = C y d := congrArg (fun b => C b d) hxy.symm
    _ = C y (∑ j, p j • t j) := congrArg (C y) hd
    _ = _ := by rw [map_sum]; simp only [map_smul]

/-- A source section agreeing with one column near the point detects
the derivative of that column without differentiating the section twice. -/
private theorem derivative_of_source_reading
    (L : Model 4 → V →L[ℝ] V)
    (g : Model 4 → V)
    (z w : Model 4) (v : V)
    (hd : DifferentiableAt ℝ L z)
    (hg : ∀ᶠ x in 𝓝 z, g x = L x v) :
    fderiv ℝ g z w = (fderiv ℝ L z w) v := by
  have heq : g =ᶠ[𝓝 z] (fun x => L x v) := hg
  have heval := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)
  have hlin := (heq.fderiv_eq (𝕜 := ℝ)).trans heval.fderiv
  have happ := congrArg (fun H : Model 4 →L[ℝ] V => H w) hlin
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply] using happ

/-- With the frame acting from ordinary coordinates to source coordinates,
skew symmetry puts the transported test vector in the first slot. -/
private theorem signed_bracket_difference
    (τ : V ≃ₗᵢ[ℝ] V) (D : Matrix2) (hD : star D * D = 1)
    (hread : ∀ a : V, matrixRead (τ a) = D * matrixRead a * star D)
    (x y v : V) :
    τ (bracket y v) - bracket x (τ v) = bracket (τ v) (x - τ y) := by
  obtain ⟨hinj, hsub, _, hbr, _⟩ :=
    the_original_adjoint_rows_read_the_same_unitary_matrix
  have cov : τ (bracket y v) = bracket (τ y) (τ v) := by
    apply hinj
    simp only [hbr, hread, mul_sub, sub_mul, mul_assoc]
    have cancel (A : Matrix2) : star D * (D * A) = A := by
      rw [← mul_assoc, hD, one_mul]
    simp only [cancel]
  have skew (u w : V) : bracket u w = -bracket w u := by
    apply eq_neg_iff_add_eq_zero.mpr
    have h : bracket u w = 0 - bracket w u := by
      apply hinj
      have hz : matrixRead 0 = 0 := by
        simpa using hsub u u
      rw [hsub, hz, hbr, hbr, zero_sub, neg_sub]
    rw [h, sub_add_cancel]
  rw [cov, skew (τ y) (τ v), skew x (τ v), map_sub]
  abel

theorem constant_target_sections_force_the_same_affine_shift_and_derivative_for_all_actual_regular_readings :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (a : P) (W : Set (Model 4)) (q : Model 4 → P)
      (ρ : ∀ z, ASDAdjoint.Fiber E (q z) →L[ℝ] V),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let read := fun (Y : ASDAdjoint.Section E) z => ρ z (Y (q z))
      IsOpen W → ContinuousOn q W → MapsTo q W T.baseSet →
      (∀ z ∈ W, ∃ (L : ASDAdjoint.Fiber E (q z) ≃ₗᵢ[ℝ] V)
          (U : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model),
        (∀ v, ρ z v = L v) ∧ ∀ v, ASDAdjoint.AdjointFiber.toEnd _ (L v) =
          ASDAdjoint.conjugateInFrame E (q z) U v) →
      ∀ (F : OpenPartialHomeomorph (Model 4) (Model 4))
        (d : Fin 4 → ∀ z, TangentSpace (𝓡 4) (q z))
        (r r' : Fin 4 → Model 4 → V),
        let χ := extChartAt (𝓡 4) a
        let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
        let b := ASDDomains.coefficientBasis
        let e := S4StereographicMetric.basis
        let p := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
        W = F.source → F.target ⊆ U → ContDiffOn ℝ ∞ F F.source →
        (∀ z ∈ W, χ.symm (F z) = q z) →
        (∀ z ∈ W, ∀ i, (d i z : Model 4) =
          ∑ j : Fin 4, p i j z • (chartFrame a (F z) j : Model 4)) →
        (∀ i, ContDiffOn ℝ ∞ (r i) W ∧ ContDiffOn ℝ ∞ (r' i) U) →
        (∀ z ∈ U, ∀ i (k l : Fin ASDDomains.coefficientDimension),
          b.repr (bracket (r' i z) (b l)) k =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i k l z) →
        (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          ContDiffOn ℝ ∞ (read Y) W ∧ ∀ z ∈ W, ∀ i,
            fderiv ℝ (read Y) z (e i) + bracket (r i z) (read Y z) =
              ρ z (S.nativeAdjoint.val Y (q z) (d i z))) →
        ∃ τ : Model 4 → V ≃ₗᵢ[ℝ] V,
          let L := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
          let R := fun (i : Fin 4) z => r i z - τ z (∑ j, p i j z • r' j (F z))
          ContDiffOn ℝ ∞ L W ∧ (∀ i, ContDiffOn ℝ ∞ (R i) W) ∧
          (∀ z ∈ W, ∀ v, ρ z v = τ z (T.continuousLinearMapAt ℝ (q z) v)) ∧
          (∀ z ∈ W, ∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
            ∀ v : V, matrixRead (τ z v) = D * matrixRead v * star D) ∧
          (∀ z ∈ W, ∀ i v, (fderiv ℝ L z (e i)) v = bracket (τ z v) (R i z)) ∧
          ∀ z ∈ W, ∀ (A : ASDAdjoint.CovariantTensor E 1) i,
            r i z + ρ z (A (q z) ![d i z]) =
              τ z (∑ j, p i j z • (r' j (F z) +
                T.continuousLinearMapAt ℝ (χ.symm (F z))
                  (A (χ.symm (F z)) ![chartFrame a (F z) j]))) + R i z := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P a W q ρ T read hW hq hT hframes
  intro F d r r' χ U b e p hsource htarget hF hpoint hd hr hcoeff hnative
  obtain ⟨τ, hL, hρ, hmatrix, hgerms⟩ :=
    smooth_readings_of_global_sections_recover_the_physical_ordinary_transition_and_each_constant_germ
      S a W q ρ hW hq hT hframes (fun Y hY => (hnative Y hY).1)
  obtain ⟨B, _, hentries, hequation⟩ :=
    the_actual_native_ordinary_connection_has_its_same_smooth_coordinate_coefficient S a
  have hB (x : Model 4) (hx : x ∈ U) (j : Fin 4) :
      B x (e j) = bracket (r' j x) := by
    apply recover_ordinary_operator
    intro k l
    exact (hentries x hx j k l).trans (hcoeff x hx j k l).symm
  have hmap (z : Model 4) (hz : z ∈ W) : F z ∈ U :=
    htarget (F.map_source (hsource ▸ hz))
  let ordinary := fun (Y : ASDAdjoint.Section E) (x : Model 4) =>
    T.continuousLinearMapAt ℝ (χ.symm x) (Y (χ.symm x))
  let tangent := fun (z : Model 4) (j : Fin 4) =>
    (chartFrame a (F z) j : Model 4)
  let pull := fun (i : Fin 4) z => ∑ j, p i j z • r' j (F z)
  refine ⟨τ, ?_⟩
  intro L R
  refine ⟨hL, smooth_pulled_difference F W U r r' τ hsource htarget hF hr hL,
    hρ, hmatrix, ?_, ?_⟩
  · intro z hz i v
    obtain ⟨Y, hY, hconstant, hcolumn⟩ := hgerms z hz v
    have hx : F z ∈ U := hmap z hz
    have hχ : ContinuousAt χ.symm (F z) :=
      continuousAt_extChartAt_symm'' (I := 𝓡 4) hx.1
    have htend : Tendsto χ.symm (𝓝 (F z)) (𝓝 (q z)) := by
      rw [← hpoint z hz]
      exact hχ.tendsto
    have hlocal : ordinary Y =ᶠ[𝓝 (F z)] (fun _ => v) :=
      htend.eventually hconstant
    have hvalue : ordinary Y (F z) = v := hlocal.self_of_nhds
    have hzero : fderiv ℝ (ordinary Y) (F z) = 0 := by
      rw [hlocal.fderiv_eq, fderiv_const_apply]
    let C : P → Model 4 →L[ℝ] V := fun y =>
      (T.continuousLinearMapAt ℝ y).comp (S.nativeAdjoint.val Y y)
    have hframe (j : Fin 4) :
        C (χ.symm (F z)) (tangent z j) = bracket (r' j (F z)) v := by
      have he := (hequation Y hY).2 (F z) hx (e j)
      change fderiv ℝ (ordinary Y) (F z) (e j) +
        B (F z) (e j) (ordinary Y (F z)) =
        C (χ.symm (F z))
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) χ.symm (F z) (e j)) at he
      rw [hzero, ContinuousLinearMap.zero_apply, zero_add, hvalue,
        hB (F z) hx j] at he
      have hb : EuclideanSpace.basisFun (Fin 4) ℝ j = e j :=
        EuclideanSpace.basisFun_apply _ _ j
      rw [← hb] at he
      exact he.symm
    have htargetD : C (q z) (d i z) = bracket (pull i z) v := by
      calc
        _ = ∑ j, p i j z • C (χ.symm (F z)) (tangent z j) :=
          linear_reading_at_equal_points C (q z) (χ.symm (F z))
            (hpoint z hz) (d i z) (tangent z) (fun j => p i j z) (hd z hz i)
        _ = ∑ j, p i j z • bracket (r' j (F z)) v := by
          simp only [hframe]
        _ = bracket.flip v (pull i z) := by
          unfold pull
          rw [map_sum]
          simp only [map_smul, ContinuousLinearMap.flip_apply]
        _ = _ := rfl
    have hsourceD :
        ρ z (S.nativeAdjoint.val Y (q z) (d i z)) =
          τ z (bracket (pull i z) v) := by
      rw [hρ z hz]
      exact congrArg (τ z) htargetD
    have hdL : DifferentiableAt ℝ L z :=
      (hL.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp)
    have hder : fderiv ℝ (read Y) z (e i) = (fderiv ℝ L z (e i)) v :=
      derivative_of_source_reading L (read Y) z (e i) v hdL hcolumn
    have hread : read Y z = τ z v := hcolumn.self_of_nhds
    have he := (hnative Y hY).2 z hz i
    rw [hder, hread, hsourceD] at he
    obtain ⟨D, hD, _, hconj⟩ := hmatrix z hz
    calc
      _ = τ z (bracket (pull i z) v) - bracket (r i z) (τ z v) :=
        eq_sub_of_add_eq he
      _ = bracket (τ z v) (R i z) :=
        signed_bracket_difference (τ z) D hD hconj (r i z) (pull i z) v
  · intro z hz A i
    let C : P → Model 4 →L[ℝ] V := fun y =>
      (T.continuousLinearMapAt ℝ y).comp
        ((A y).toContinuousLinearMap (fun _ => 0) 0)
    have hC (y : P) (w : TangentSpace (𝓡 4) y) :
        C y w = T.continuousLinearMapAt ℝ y (A y ![w]) := by
      have hupd : Function.update
          (fun _ : Fin 1 => (0 : TangentSpace (𝓡 4) y)) 0 w = ![w] := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        simp
      change T.continuousLinearMapAt ℝ y
        (A y (Function.update (fun _ => 0) 0 w)) = _
      rw [hupd]
    let t := fun j => T.continuousLinearMapAt ℝ (χ.symm (F z))
      (A (χ.symm (F z)) ![chartFrame a (F z) j])
    have htargetA (j : Fin 4) :
        C (χ.symm (F z)) (tangent z j) = t j :=
      hC (χ.symm (F z)) (chartFrame a (F z) j)
    have ha : ρ z (A (q z) ![d i z]) = τ z (∑ j, p i j z • t j) := by
      rw [hρ z hz, ← hC (q z) (d i z)]
      apply congrArg (τ z)
      calc
        _ = ∑ j, p i j z • C (χ.symm (F z)) (tangent z j) :=
          linear_reading_at_equal_points C (q z) (χ.symm (F z))
            (hpoint z hz) (d i z) (tangent z) (fun j => p i j z) (hd z hz i)
        _ = _ := by simp only [htargetA]
    have hsplit : (∑ j, p i j z • (r' j (F z) + t j)) =
        pull i z + ∑ j, p i j z • t j := by
      simp only [pull, smul_add, Finset.sum_add_distrib]
    rw [ha]
    change r i z + τ z (∑ j, p i j z • t j) =
      τ z (∑ j, p i j z • (r' j (F z) + t j)) + (r i z - τ z (pull i z))
    rw [hsplit, map_add]
    abel

end KnotHolonomy.ProofExecution20261113.OriginalRegularToOrdinaryChangesDifferentiateTheActualReferenceAndItsAffineLaw
