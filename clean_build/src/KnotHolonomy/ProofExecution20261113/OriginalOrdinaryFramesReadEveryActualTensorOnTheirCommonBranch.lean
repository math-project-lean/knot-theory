import KnotHolonomy.ProofExecution20261113.OriginalRegularToOrdinaryChangesDifferentiateTheActualReferenceAndItsAffineLaw
import KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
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
import KnotHolonomy.ProofExecution20261113.OriginalASDEndOffAxisChartsGiveTheirActualTensorRecoding
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalWeakAdjointJetsTransferToTheirActualCover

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
open OriginalRegularToOrdinaryChangesDifferentiateTheActualReferenceAndItsAffineLaw
open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
open OriginalOrdinaryNativeConnectionHasItsActualCoordinateCoefficient
set_option maxHeartbeats 33000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFramesReadEveryActualTensorOnTheirCommonBranch

universe u

private theorem identify_native_operator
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

private theorem native_reading_on_source :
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
    let e := S4StereographicMetric.basis
    let b := ASDDomains.coefficientBasis
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    ∀ (a : P) (r : Fin 4 → Model 4 → V),
      let read := fun (Y : ASDAdjoint.Section E) z =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (Y ((χ a).symm z))
      (∀ z ∈ U a, ∀ i (k l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r i z) (b l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i k l z) →
      ∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
        ContDiffOn ℝ ∞ (read Y) (U a) ∧
        ∀ z ∈ U a, ∀ i, fderiv ℝ (read Y) z (e i) + bracket (r i z) (read Y z) =
          (T a).continuousLinearMapAt ℝ ((χ a).symm z)
            (S.nativeAdjoint.val Y ((χ a).symm z) (chartFrame a z i)) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P e b χ T U a r read hcoeff
  obtain ⟨B, _, hentries, hequation⟩ :=
    the_actual_native_ordinary_connection_has_its_same_smooth_coordinate_coefficient S a
  intro Y hY
  obtain ⟨hsmooth, hderiv⟩ := hequation Y hY
  refine ⟨hsmooth, ?_⟩
  intro z hz i
  have hB : B z (e i) = bracket (r i z) := by
    apply identify_native_operator
    intro k l
    exact (hentries z hz i k l).trans (hcoeff z hz i k l).symm
  rw [← hB]
  have hb : EuclideanSpace.basisFun (Fin 4) ℝ i = e i :=
    EuclideanSpace.basisFun_apply _ _ i
  unfold chartFrame
  rw [hb]
  exact hderiv z hz (e i)

private theorem source_frame_on_domain :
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
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    ∀ (a : P) (z : Model 4), z ∈ U a →
      let x := (χ a).symm z
      ∃ (L : ASDAdjoint.Fiber E x ≃ₗᵢ[ℝ] V) (f : E.Fiber x ≃ₗᵢ[ℂ] SU2Model),
        (∀ v, (T a).continuousLinearMapAt ℝ x v = L v) ∧
        ∀ v, ASDAdjoint.AdjointFiber.toEnd _ (L v) =
          ASDAdjoint.conjugateInFrame E x f v := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P χ T U a z hz x
  have hx : x ∈ (T a).baseSet := hz.2
  let L := AdjointUnitaryFrame.frameIsometry E J a x hx
  let f := J.unitaryFrame a x hx
  refine ⟨L, f, ?_, ?_⟩
  · intro v
    rw [(T a).continuousLinearMapAt_apply_of_mem ℝ hx]
    rfl
  · intro v
    exact J.frame_conjugation a x hx v

private theorem reconstruct_tensor_from_coefficients :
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
    let b := ASDDomains.coefficientBasis
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    ∀ (a : P) (z : Model 4), z ∈ U a →
      ∀ (A : ASDAdjoint.CovariantTensor E 1) (i : Fin 4),
        (∑ l, CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z • b l) =
          (T a).continuousLinearMapAt ℝ ((χ a).symm z)
            (A ((χ a).symm z) ![chartFrame a z i]) := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P b χ T U a z hz A i
  let x := (χ a).symm z
  have hx : x ∈ (T a).baseSet := hz.2
  have hargs : (fun j : Fin 1 => chartFrame a z (![i] j)) =
      ![chartFrame a z i] := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  let v := A x ![chartFrame a z i]
  let y := (T a).continuousLinearMapAt ℝ x v
  have hentry (l : Fin ASDDomains.coefficientDimension) :
      CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z = b.repr y l := by
    change b.repr ((T a) ⟨x, A x (fun j : Fin 1 => chartFrame a z (![i] j))⟩).2 l =
      b.repr ((T a).continuousLinearMapAt ℝ x v) l
    rw [hargs, (T a).continuousLinearMapAt_apply_of_mem ℝ hx]
  calc
    _ = ∑ l, b.repr y l • b l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [hentry l]
    _ = y := b.sum_repr y

theorem the_actual_ordinary_reference_and_coordinate_tensor_transform_together_on_a_common_smooth_branch :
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
    let e := S4StereographicMetric.basis
    let b := ASDDomains.coefficientBasis
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let U := fun a : P => (χ a).target ∩ ((χ a).symm ⁻¹' (T a).baseSet)
    let row := fun (a : P) (r : Fin 4 → Model 4 → V) (A : ASDAdjoint.CovariantTensor E 1)
      (i : Fin 4) (z : Model 4) =>
        r i z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b A a ![i] l z • b l
    let ref := fun (a : P) (r : Fin 4 → Model 4 → V) =>
      (∀ i, ContDiffOn ℝ ∞ (r i) (U a)) ∧
      ∀ z ∈ U a, ∀ i (k l : Fin ASDDomains.coefficientDimension),
        b.repr (bracket (r i z) (b l)) k =
          CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i k l z
    ∀ (a a' : P) (r r' : Fin 4 → Model 4 → V)
      (W B : Set (Model 4)) (z₀ : Model 4),
      IsOpen W → W ⊆ U a → IsOpen B → B ⊆ U a' → z₀ ∈ W →
      (χ a).symm z₀ ∈ (χ a').source → χ a' ((χ a).symm z₀) ∈ B →
      ref a r → ref a' r' →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
        (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (R : Fin 4 → Model 4 → V),
        let L := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
        let p := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
        z₀ ∈ F.source ∧ F.source ⊆ W ∧ F.target ⊆ B ∧
        ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
        ContDiffOn ℝ ∞ L F.source ∧ (∀ i, ContDiffOn ℝ ∞ (R i) F.source) ∧
        (∀ z ∈ F.source, (χ a').symm (F z) = (χ a).symm z ∧
          F z = χ a' ((χ a).symm z) ∧
          (∀ v, (T a).continuousLinearMapAt ℝ ((χ a).symm z) v =
            τ z ((T a').continuousLinearMapAt ℝ ((χ a).symm z) v)) ∧
          (∃ D : Matrix2, star D * D = 1 ∧ D * star D = 1 ∧
            ∀ v : V, matrixRead (τ z v) = D * matrixRead v * star D) ∧
          ∀ i v, (fderiv ℝ L z (e i)) v = bracket (τ z v) (R i z)) ∧
        ∀ z ∈ F.source, ∀ (A : ASDAdjoint.CovariantTensor E 1) i,
          row a r A i z = τ z (∑ j, p i j z • row a' r' A j (F z)) + R i z := by
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P e b χ T U row ref
  intro a a' r r' W B z₀ hW hWU hB hBU hzW hzχ hzB hr hr'
  obtain ⟨hordinary, _⟩ :=
    the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
      S a' B hB
  obtain ⟨F, hzF, hsrc, htgt, hF, hinv, hbranch⟩ :=
    hordinary a W z₀ hW hzW (hWU hzW).1 hzχ hzB
  have hFW : F.source ⊆ W := fun _ hz => (hsrc hz).2
  have hFB : F.target ⊆ B := fun _ hz => (htgt hz).2
  have hsource : F.source ⊆ U a := hFW.trans hWU
  have htarget : F.target ⊆ U a' := hFB.trans hBU
  let q : Model 4 → P := (χ a).symm
  let ρ : ∀ z, ASDAdjoint.Fiber E (q z) →L[ℝ] V :=
    fun z => (T a).continuousLinearMapAt ℝ (q z)
  let d : Fin 4 → ∀ z, TangentSpace (𝓡 4) (q z) :=
    fun i z => chartFrame a z i
  let p := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
  have hq : ContinuousOn q F.source := by
    have hc : ContinuousOn q (χ a).target := continuousOn_extChartAt_symm a
    apply hc.mono
    exact fun _ hz => (hsrc hz).1
  have hbase : MapsTo q F.source (T a').baseSet := by
    intro z hz
    have hx : (χ a').symm (F z) ∈ (T a').baseSet :=
      (htarget (F.map_source hz)).2
    change (χ a).symm z ∈ (T a').baseSet
    rw [← (hbranch z hz).1]
    exact hx
  have hpoint (z : Model 4) (hz : z ∈ F.source) :
      (χ a').symm (F z) = q z := (hbranch z hz).1
  have htangent (z : Model 4) (hz : z ∈ F.source) (i : Fin 4) :
      (d i z : Model 4) =
        ∑ j : Fin 4, p i j z • (chartFrame a' (F z) j : Model 4) :=
    (hbranch z hz).2.2 i
  have hsmooth (i : Fin 4) :
      ContDiffOn ℝ ∞ (r i) F.source ∧ ContDiffOn ℝ ∞ (r' i) (U a') :=
    ⟨(hr.1 i).mono hsource, hr'.1 i⟩
  have hnative := native_reading_on_source S a r hr.2
  obtain ⟨τ, hL, hR, hread, hmatrix, hderiv, haffine⟩ :=
    constant_target_sections_force_the_same_affine_shift_and_derivative_for_all_actual_regular_readings
      S a' F.source q ρ F.open_source hq hbase
      (fun z hz => source_frame_on_domain S a z (hsource hz))
      F d r r' rfl htarget hF hpoint htangent hsmooth hr'.2
      (fun Y hY => ⟨(hnative Y hY).1.mono hsource,
        fun z hz => (hnative Y hY).2 z (hsource hz)⟩)
  let R := fun (i : Fin 4) z => r i z - τ z (∑ j, p i j z • r' j (F z))
  refine ⟨F, τ, R, hzF, hFW, hFB, hF, hinv, hL, hR, ?_, ?_⟩
  · intro z hz
    exact ⟨hpoint z hz, (hbranch z hz).2.1, hread z hz, hmatrix z hz, hderiv z hz⟩
  intro z hz A i
  have hrow : row a r A i z = r i z + ρ z (A (q z) ![d i z]) :=
    congrArg (fun v : V => r i z + v)
      (reconstruct_tensor_from_coefficients S a z (hsource hz) A i)
  have hrow' (j : Fin 4) :
      row a' r' A j (F z) = r' j (F z) +
        (T a').continuousLinearMapAt ℝ ((χ a').symm (F z))
          (A ((χ a').symm (F z)) ![chartFrame a' (F z) j]) :=
    congrArg (fun v : V => r' j (F z) + v)
      (reconstruct_tensor_from_coefficients S a' (F z)
        (htarget (F.map_source hz)) A j)
  have hsum :
      (∑ j, p i j z • row a' r' A j (F z)) =
        ∑ j, p i j z • (r' j (F z) +
          (T a').continuousLinearMapAt ℝ ((χ a').symm (F z))
            (A ((χ a').symm (F z)) ![chartFrame a' (F z) j])) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hrow' j]
  exact hrow.trans ((haffine z hz A i).trans
    (congrArg (fun v : V => τ z v + R i z) hsum.symm))

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryFramesReadEveryActualTensorOnTheirCommonBranch
