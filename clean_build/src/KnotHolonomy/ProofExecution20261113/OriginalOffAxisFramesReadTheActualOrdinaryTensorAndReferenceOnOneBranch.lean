import KnotHolonomy.ProofExecution20261113.OriginalRegularToOrdinaryChangesDifferentiateTheActualReferenceAndItsAffineLaw
import KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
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
set_option maxHeartbeats 34000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOffAxisFramesReadTheActualOrdinaryTensorAndReferenceOnOneBranch

universe u

open private original_cover_local_adjoint_lift_is_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeGaugeActsOnOriginalConnections

private theorem restrict_native_rows
    (H : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
    (A₀ : (V →L[ℝ] V) →L[ℝ] V)
    {O X : Set (Model 4)}
    (hH : ContDiffOn ℝ ∞ H O)
    (hX : X ⊆ O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => A₀ (H z (S4StereographicMetric.basis i))) X := by
  have h : ContDiffOn ℝ ∞ (fun z => H z (S4StereographicMetric.basis i)) X :=
    (hH.mono hX).clm_apply contDiffOn_const
  exact A₀.contDiff.comp_contDiffOn h

private theorem read_cover_section
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (s : Completion.Surface disk)
      (H : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V)
      (r : Fin 4 → Model 4 → V),
      let C := S.atlas.charts s
      let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let p := ASDAdjoint.coverPoint ν C.chart
      let e := S4StereographicMetric.basis
      ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint H →
      ∀ (X : Set (Model 4)) (w : Model 4 → ↥D),
        IsOpen X → X ⊆ D →
        (∀ z : ↥D, w z.val = z) →
        (∀ i z, z ∈ X → bracket (r i z) = H z (e i)) →
        ∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          let read := fun z => C.fiberIsometry (w z) (Y (p (w z)))
          ContDiffOn ℝ ∞ read X ∧ ∀ z ∈ X, ∀ i,
            fderiv ℝ read z (e i) + bracket (r i z) (read z) =
              C.fiberIsometry (w z) (S.nativeAdjoint.val Y (p (w z))
                (ASDAdjoint.coverTangent ν C.chart (w z) (e i))) := by
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro s H r C D p e hH X w hX hXD hw hr Y hY read
  let lift := ASDAdjoint.localLift E C Y
  have hsm : ContDiffOn ℝ ∞ lift D :=
    original_cover_local_adjoint_lift_is_smooth E J C Y hY
  have heq : EqOn read lift X := by
    intro z hz
    let t : ↥D := ⟨z, hXD hz⟩
    change C.fiberIsometry (w t.val) (Y (p (w t.val))) = lift t.val
    rw [hw t]
    symm
    exact dite_eq_left t.property
  refine ⟨(hsm.mono hXD).congr heq, ?_⟩
  intro z hz i
  have hgerm : read =ᶠ[𝓝 z] lift := by
    filter_upwards [hX.mem_nhds hz] with y hy
    exact heq hy
  have hd : fderiv ℝ read z = fderiv ℝ lift z := hgerm.fderiv_eq
  rw [hd, heq hz, hr i z hz]
  let t : ↥D := ⟨z, hXD hz⟩
  have hwt : w z = t := hw t
  rw [hwt]
  have native := hH.2.2 Y hY t (e i)
  rw [fderivWithin_of_isOpen C.offAxis_open t.property] at native
  exact native

private theorem recover_one_form_row
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let b := ASDDomains.coefficientBasis
    ∀ (a : ASDGeometry.Complement G) (x : Model 4),
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      χ.symm x ∈ T.baseSet →
      ∀ (A : ASDAdjoint.CovariantTensor E 1) (j : Fin 4),
        T.continuousLinearMapAt ℝ (χ.symm x)
            (A (χ.symm x) ![chartFrame a x j]) =
          ∑ l, CovariantWeakSobolev.tensorCoefficient V b A a ![j] l x • b l := by
  intro G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro b a x χ T hx A j
  have hv : (![chartFrame a x j] : Fin 1 → Model 4) =
      (fun k : Fin 1 => (chartFrame a x (![j] k) : Model 4)) := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  rw [T.continuousLinearMapAt_apply_of_mem ℝ hx]
  have ht : A (χ.symm x) ![chartFrame a x j] =
      A (χ.symm x) (fun k => chartFrame a x (![j] k)) :=
    congrArg (fun v => A (χ.symm x) v) hv
  rw [ht]
  exact (b.sum_repr _).symm

theorem the_original_cover_reading_and_ordinary_reference_obey_the_signed_affine_law_on_every_regular_branch :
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
    ∀ (s : Completion.Surface disk) (a : P) (r' : Fin 4 → Model 4 → V)
      (W B : Set (Model 4)),
      let C := S.atlas.charts s
      let D := ASDAdjoint.OffAxisSource (G := G) ν C.chart
      let p := ASDAdjoint.coverPoint ν C.chart
      ∀ z₀ : ↥D, IsOpen W → IsOpen B → B ⊆ U a → z₀.val ∈ W →
      p z₀ ∈ (χ a).source → χ a (p z₀) ∈ B → ref a r' →
      ∀ (H : Model 4 → Model 4 →L[ℝ] V →L[ℝ] V) (A₀ : (V →L[ℝ] V) →L[ℝ] V),
      let r := fun i z => A₀ (H z (e i))
      ASDAdjoint.CoverConnectionCondition E C J S.reference.val.val S.nativeAdjoint H →
      (∀ i z, z ∈ W → bracket (r i z) = H z (e i)) →
      ∃ (F : OpenPartialHomeomorph (Model 4) (Model 4))
        (τ : Model 4 → V ≃ₗᵢ[ℝ] V) (R : Fin 4 → Model 4 → V),
        let L := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
        let P₀ := fun (i j : Fin 4) z => (fderiv ℝ (fun w => F w) z (e i)).ofLp j
        z₀.val ∈ F.source ∧ F.source ⊆ D ∩ W ∧ F.target ⊆ B ∧
        ContDiffOn ℝ ∞ F F.source ∧ ContDiffOn ℝ ∞ F.symm F.target ∧
        ContDiffOn ℝ ∞ L F.source ∧ (∀ i, ContDiffOn ℝ ∞ (R i) F.source) ∧
        (∀ z : ↥D, z.val ∈ F.source →
          (χ a).symm (F z.val) = p z ∧ F z.val = χ a (p z) ∧
          ∀ v, C.fiberIsometry z v = τ z.val ((T a).continuousLinearMapAt ℝ (p z) v)) ∧
        (∀ z ∈ F.source, ∃ M : Matrix2, star M * M = 1 ∧ M * star M = 1 ∧
          ∀ v : V, matrixRead (τ z v) = M * matrixRead v * star M) ∧
        (∀ z ∈ F.source, ∀ i v, (fderiv ℝ L z (e i)) v = bracket (τ z v) (R i z)) ∧
        ∀ z : ↥D, z.val ∈ F.source → ∀ (A : ASDAdjoint.CovariantTensor E 1) i,
          r i z.val + C.fiberIsometry z (A (p z) ![ASDAdjoint.coverTangent ν C.chart z (e i)]) =
            τ z.val (∑ j, P₀ i j z.val • row a r' A j (F z.val)) + R i z.val := by
  classical
  intro K disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P e b χ T U row ref s a r' W B C D p z₀ hW hB hBU hzW hzχ hzB href
  intro H A₀ r hH hr
  obtain ⟨F, hzF, hFW, hFB, hF, hFinv, hphysical⟩ :=
    (the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
      S a B hB).2 s W z₀ hW hzW hzχ hzB
  have hFD : F.source ⊆ D := fun _ hz => (hFW hz).1
  have htarget : F.target ⊆ B := fun _ hz => (hFB hz).2
  have hU : F.target ⊆ U a := htarget.trans hBU
  let w (z : Model 4) : ↥D := if hz : z ∈ D then ⟨z, hz⟩ else z₀
  have hw (t : ↥D) : w t.val = t := by
    unfold w
    rw [dif_pos t.property]
  have hwval (z : Model 4) (hz : z ∈ F.source) : (w z).val = z :=
    congrArg Subtype.val (hw ⟨z, hFD hz⟩)
  let q := fun z => p (w z)
  let ρ : ∀ z, ASDAdjoint.Fiber E (q z) →L[ℝ] V :=
    fun z => (C.fiberIsometry (w z)).toContinuousLinearEquiv.toContinuousLinearMap
  let d : Fin 4 → ∀ z, TangentSpace (𝓡 4) (q z) :=
    fun i z => ASDAdjoint.coverTangent ν C.chart (w z) (e i)
  let P₀ := fun (i j : Fin 4) z => (fderiv ℝ (fun y => F y) z (e i)).ofLp j
  have hpoint (z : Model 4) (hz : z ∈ F.source) :
      (χ a).symm (F z) = q z := by
    have hv := hwval z hz
    have h := (hphysical (w z) (hv.symm ▸ hz)).1
    rw [hv] at h
    exact h
  have htangent (z : Model 4) (hz : z ∈ F.source) (i : Fin 4) :
      (d i z : Model 4) =
        ∑ j : Fin 4, P₀ i j z • (chartFrame a (F z) j : Model 4) := by
    have hv := hwval z hz
    have h := (hphysical (w z) (hv.symm ▸ hz)).2.2 i
    rw [hv] at h
    exact h
  have hq : ContinuousOn q F.source := by
    have hm : MapsTo F F.source (χ a).target :=
      fun _ hz => (hU (F.map_source hz)).1
    have hinv : ContinuousOn (χ a).symm (χ a).target := continuousOn_extChartAt_symm a
    have hc := hinv.comp hF.continuousOn hm
    exact hc.congr (fun z hz => (hpoint z hz).symm)
  have hT : MapsTo q F.source (T a).baseSet := by
    intro z hz
    rw [← hpoint z hz]
    exact (hU (F.map_source hz)).2
  have hframes (z : Model 4) (_hz : z ∈ F.source) :
      ∃ (L : ASDAdjoint.Fiber E (q z) ≃ₗᵢ[ℝ] V)
        (M : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model),
        (∀ v, ρ z v = L v) ∧ ∀ v, ASDAdjoint.AdjointFiber.toEnd _ (L v) =
          ASDAdjoint.conjugateInFrame E (q z) M v :=
    ⟨C.fiberIsometry (w z), C.unitaryFrame (w z), fun _ => rfl,
      C.frame_conjugation (w z)⟩
  have hrows (i : Fin 4) :
      ContDiffOn ℝ ∞ (r i) F.source ∧ ContDiffOn ℝ ∞ (r' i) (U a) :=
    ⟨restrict_native_rows H A₀ hH.1 (fun _ hz => (hFD hz).1) i, href.1 i⟩
  have hread := read_cover_section S s H r hH F.source w F.open_source hFD hw
    (fun i z hz => hr i z (hFW hz).2)
  obtain ⟨τ, hL, hR, hρ, hmatrix, hderivative, haffine⟩ :=
    constant_target_sections_force_the_same_affine_shift_and_derivative_for_all_actual_regular_readings
      S a F.source q ρ F.open_source hq hT hframes F d r r' rfl hU hF
      hpoint htangent hrows href.2 hread
  let R := fun (i : Fin 4) z => r i z - τ z (∑ j, P₀ i j z • r' j (F z))
  refine ⟨F, τ, R, hzF, hFW, htarget, hF, hFinv, hL, hR, ?_, hmatrix, hderivative, ?_⟩
  · intro t ht
    refine ⟨(hphysical t ht).1, (hphysical t ht).2.1, ?_⟩
    have h : ∀ v, C.fiberIsometry (w t.val) v =
        τ t.val ((T a).continuousLinearMapAt ℝ (p (w t.val)) v) :=
      hρ t.val ht
    rw [hw t] at h
    exact h
  · intro t ht A i
    have h : r i t.val +
        C.fiberIsometry (w t.val)
          (A (p (w t.val)) ![ASDAdjoint.coverTangent ν C.chart (w t.val) (e i)]) =
        τ t.val (∑ j, P₀ i j t.val • (r' j (F t.val) +
          (T a).continuousLinearMapAt ℝ ((χ a).symm (F t.val))
            (A ((χ a).symm (F t.val)) ![chartFrame a (F t.val) j]))) + R i t.val :=
      haffine t.val ht A i
    rw [hw t] at h
    refine h.trans ?_
    apply congrArg (fun v => τ t.val v + R i t.val)
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun v : V => P₀ i j t.val • (r' j (F t.val) + v))
    exact recover_one_form_row S a (F t.val) (hU (F.map_source ht)).2 A j

end KnotHolonomy.ProofExecution20261113.OriginalOffAxisFramesReadTheActualOrdinaryTensorAndReferenceOnOneBranch
