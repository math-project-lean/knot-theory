import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
import KnotHolonomy.ProofExecution20261113.OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisPhysicalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
import KnotHolonomy.ProofExecution20261113.AdjointTensorEvaluation
import KnotHolonomy.ProofExecution20261113.AdjointFirstCovariantTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalCompletedConfigurationCenteredNativeWeakRowsSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open scoped _root_.Topology ContDiff Manifold Bundle ENNReal NNReal BigOperators InnerProductSpace Classical

set_option maxHeartbeats 1070000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDRegularSourcePRO002OrdinaryAnchoredHomRead
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)


open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalCompletedConfigurationSuppliesItsActualCenteredCoverWeakRows
open OriginalOrdinaryWeakCoefficientsAreTheActualAffineRows
open OriginalOrdinaryPhysicalNullSetsAndMomentsSurviveTheChart
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
set_option maxHeartbeats 1300000000
set_option maxRecDepth 184000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualOrdinaryWeakConnectionDifferenceHasItsTrueScaledExteriorReadInTheReferenceFrame

universe u

theorem all_ordinary_weak_first_rows_read_the_scaled_exterior_derivative_and_every_bracket_in_the_same_physical_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let μ := S.measure
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let A₀ := S.reference.val.val
    let D₀ := S.nativeAdjoint
    let V := ASDAdjoint.AdjointModel
    let X := Model 4
    let e := S4StereographicMetric.basis
    let H := ASDAdjoint.CovariantTensor E 1
    let T := ASDAdjoint.CovariantTensor E 2
    let Two := ASDClosedGraph.TwoForm E
    let Phys := fun (x : S.Configuration) (h : H) =>
      ASDDomains.PhysicalRealization E J S.atlas g μ A₀ D₀ 1 (S.order-1) (fun _ => 1) x h
    let Weak := fun (h : H) (d : T) =>
      CovariantWeakSobolev.WeakCovariantDerivative V g D₀.val b h d
    let EqAt := fun (h : H) (d : T) (t : ℝ) (Y : Two) (q : P) =>
      ∀ v w : TangentSpace (𝓡 4) q, Y q ![v,w] =
        d q ![v,w] - d q ![w,v] + t • originalAdjointCommutator (E.Fiber q) (h q ![v]) (h q ![w])
    S.GeometryConditions →
    ∀ (a : P) (x : S.Configuration) (h : H) (d : T),
      let χ := extChartAt (𝓡 4) a
      let U := AdjointTensorChartReadout.chartDomain E J a
      let φ := fun z => (trivializationAt V (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ (χ.symm z)
      Phys x h → Weak h d →
      ∀ (K O : Set X), IsCompact K → K ⊆ U → IsOpen O → O ⊆ K →
        ∃ (A : Fin 4 → X → V) (D : Fin 4 → Fin 4 → X → V),
          OriginalNativeAffineWeakRows K O A D ∧
          (∀ i, MemLp (A i) 4 ((volume : Measure X).restrict K)) ∧
          ∀ z ∈ U, (∀ j, A j z = anchoredHomRead V a h z (e j)) ∧
          ∀ (r : Fin 4 → X → V),
            (∀ j (o l : Fin ASDDomains.coefficientDimension),
              b.repr (bracket (r j z) (b l)) o =
                CovariantWeakSobolev.connectionCoefficient V D₀.val b a j o l z) →
            ∀ (t : ℝ) (Y : Two), EqAt h d t Y (χ.symm z) → ∀ j i : Fin 4,
              φ z (Y (χ.symm z) ![chartFrame a z j, chartFrame a z i]) =
              D j i z - D i j z + bracket (r j z) (A i z) -
                bracket (r i z) (A j z) + t • bracket (A j z) (A i z) := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro P
  let : MeasurableSpace P := borel _
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro μ g b A₀ D₀ V X e H T Two Phys Weak EqAt hG a x h d χ U φ hp hd K O hK hKU hO hOK
  let Tr := trivializationAt V (ASDAdjoint.Fiber E) a
  let A (j : Fin 4) (z : X) :=
    ∑ l, CovariantWeakSobolev.tensorCoefficient V b h a ![j] l z • b l
  let D (i j : Fin 4) (z : X) :=
    ∑ l, CovariantWeakSobolev.weakPartialCoefficient V g D₀.val b h d a i ![j] l z • b l
  have hrows : OriginalNativeAffineWeakRows K O A D ∧
      (∀ j, MemLp (A j) 4 ((volume : Measure X).restrict K)) := by
    have h4 :=
      CriticalOriginalSupport.the_same_actual_unweighted_completed_configuration_read_has_its_l4
        S hG x h hp
    have hKt : K ⊆ χ.target := fun _ hz => (hKU hz).1
    have hPull :=
      (the_same_physical_ordinary_chart_transfers_all_null_sets_and_compact_moments
        S hG a K hK hKt).2 _ 4 h4.norm
    have hr := the_same_ordinary_weak_partial_coefficients_form_the_actual_critical_affine_rows
      S a h d (fun _ _ => 0) hd (fun _ => contDiffOn_const) K O hK hKU hO hOK hPull
    have hd0 (z v : Model 4) :
        fderiv ℝ (fun _ : Model 4 => (0 : ASDAdjoint.AdjointModel)) z v = 0 := by
      rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : ASDAdjoint.AdjointModel) z).fderiv]
      rfl
    simpa only [hd0, zero_add] using hr
  refine ⟨A, D, hrows.1, hrows.2, ?_⟩
  intro z hz
  constructor
  · intro j
    have hh := same_anchored_hom_basis_read_is_the_original_tensor_coefficient V a h z hz j
    rw [EuclideanSpace.basisFun_apply] at hh
    refine Eq.trans ?_ hh.symm
    have hj : (![j] : Fin 1 → Fin 4) = fun _ => j := by
      funext t
      rw [show t = 0 from Subsingleton.elim _ _]
      rfl
    unfold A
    rw [hj]
    exact b.sum_repr _
  intro r hconn t Y hY i j
  let q := χ.symm z
  have hq : q ∈ Tr.baseSet := hz.2
  let ψ := Tr.continuousLinearEquivAt ℝ q hq
  have hψ (u : ASDAdjoint.Fiber E q) : Tr.continuousLinearMapAt ℝ q u = ψ u :=
    Tr.continuousLinearMapAt_apply_of_mem ℝ hq u
  let v := fun l => chartFrame a z l
  let Hf := fun l => ψ (h q ![v l])
  let B := fun l m => ψ (d q ![v l,v m])
  let c := fun l m => CovariantWeakSobolev.tensorCoefficient V b h a ![l] m z
  have hs (l : Fin 4) : (∑ m, c l m • b m) = Hf l := by
    have he : (fun t : Fin 1 => chartFrame a z (![l] t)) = ![v l] := by
      funext t
      fin_cases t
      rfl
    unfold c CovariantWeakSobolev.tensorCoefficient
    rw [he]
    exact b.sum_repr (Hf l)
  have hk (l n : Fin 4) :
      (∑ m, CovariantWeakSobolev.tensorCoefficient V b d a
        (Fin.cases l ![n]) m z • b m) = B l n := by
    have he : (fun t : Fin 2 => chartFrame a z (Fin.cases l ![n] t)) = ![v l,v n] := by
      funext t
      fin_cases t <;> rfl
    unfold CovariantWeakSobolev.tensorCoefficient
    rw [he]
    exact b.sum_repr (B l n)
  have hC (l n : Fin 4) :
      (∑ m, (∑ t, CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a
        l m t z * c n t) • b m) = originalModelCommutatorBilinear (r l z) (Hf n) := by
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm, ← hs n, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_smul, ← b.sum_repr (originalModelCommutatorBilinear (r l z) (b t)),
      Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [hconn, mul_comm, mul_smul]
  let Γ := fun (l n : Fin 4) =>
    ∑ m, (∑ t : Fin 4, CovariantSobolev.christoffel g a z t l n * c t m) • b m
  have hΓ (i j : Fin 4) : Γ i j = Γ j i := by
    unfold Γ
    simp only [fun t => ChartLeviCivita.christoffel_lower_symmetric g a z t i j]
  have hA (l : Fin 4) : A l z = Hf l := hs l
  have hD (l n : Fin 4) : D l n z = 
      (B l n - originalModelCommutatorBilinear (r l z) (Hf n) + Γ l n) := by
    have hu (t : Fin 4) : Function.update (![n] : Fin 1 → Fin 4) 0 t = ![t] := by
      funext s
      fin_cases s
      simp
    unfold D CovariantWeakSobolev.weakPartialCoefficient
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hu, add_smul, sub_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hk, hC]
  have hbr (u w : ASDAdjoint.Fiber E q) :
      ψ (originalAdjointCommutator (E.Fiber q) u w) =
        originalModelCommutatorBilinear (ψ u) (ψ w) := by
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (ψ _) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (originalModelCommutatorBilinear _ _)
    have hc (t : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd SU2Model (ψ t) =
          ASDAdjoint.conjugateInFrame E q (J.unitaryFrame a q hq) t :=
      J.frame_conjugation a q hq t
    rw [hc, originalModelCommutatorBilinear_full_value, hc, hc]
    apply ContinuousLinearMap.ext
    intro y
    let W := J.unitaryFrame a q hq
    change W (ASDAdjoint.AdjointFiber.toEnd _ u (ASDAdjoint.AdjointFiber.toEnd _ w (W.symm y)) -
        ASDAdjoint.AdjointFiber.toEnd _ w (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm y))) =
      W (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm (W (ASDAdjoint.AdjointFiber.toEnd _ w (W.symm y))))) -
        W (ASDAdjoint.AdjointFiber.toEnd _ w (W.symm (W (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm y)))))
    simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
  change Tr.continuousLinearMapAt ℝ q (Y q ![v i,v j]) = _
  rw [hY (v i) (v j), hψ, map_add, map_sub, map_smul, hbr, hD, hD, hA, hA, hΓ i j]
  change B i j - B j i + t • bracket (Hf i) (Hf j) = _
  abel

end KnotHolonomy.ProofExecution20261113.OriginalTheActualOrdinaryWeakConnectionDifferenceHasItsTrueScaledExteriorReadInTheReferenceFrame
