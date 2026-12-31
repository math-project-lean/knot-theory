import KnotHolonomy.ProofExecution20261113.OriginalAffineWeakConnectionEntersItsActualCoulombGraph
import KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature
import KnotHolonomy.ProofExecution20261113.AdjointUnitaryFrame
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
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalASDDataToCoulombQuotient
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature

universe u

theorem the_actual_ordinary_weak_partials_preserve_the_original_curvature_row_in_the_given_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    let V := ASDAdjoint.AdjointModel
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let b := ASDDomains.coefficientBasis
      let g := S.metricData.metric
      let e := S4StereographicMetric.basis
      ∀ (h : ASDAdjoint.CovariantTensor E 1) (k : ASDAdjoint.CovariantTensor E 2)
        (r : Fin 4 → Model 4 → V),
        let A := fun (j : Fin 4) (z : Model 4) =>
          r j z + ∑ l, CovariantWeakSobolev.tensorCoefficient V b h a ![j] l z • b l
        let D := fun (i j : Fin 4) (z : Model 4) =>
          fderiv ℝ (r j) z (e i) +
            ∑ l, CovariantWeakSobolev.weakPartialCoefficient V g S.nativeAdjoint.val b
              h k a i ![j] l z • b l
        ∀ (Fref F : ASDClosedGraph.TwoForm E) (z : Model 4), z ∈ U →
        (∀ i (m l : Fin ASDDomains.coefficientDimension),
          b.repr (originalModelCommutatorBilinear (r i z) (b l)) m =
            CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a i m l z) →
        (∀ i j, curvatureRow (fun i => r i z) (fun i j => fderiv ℝ (r j) z (e i)) i j =
          T.continuousLinearMapAt ℝ (χ.symm z) (Fref (χ.symm z) ![chartFrame a z i, chartFrame a z j])) →
        let q := χ.symm z
        (∀ (X Y : TangentSpace (𝓡 4) q) (s : E.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (F q ![X,Y]) s =
            ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![X,Y]) s +
            ASDAdjoint.AdjointFiber.toEnd _ (k q ![X,Y] - k q ![Y,X]) s +
            ASDAdjoint.AdjointFiber.toEnd _ (h q ![X]) (ASDAdjoint.AdjointFiber.toEnd _ (h q ![Y]) s) -
            ASDAdjoint.AdjointFiber.toEnd _ (h q ![Y]) (ASDAdjoint.AdjointFiber.toEnd _ (h q ![X]) s)) →
        ∀ i j, curvatureRow (fun i => A i z) (fun i j => D i j z) i j =
          T.continuousLinearMapAt ℝ q (F q ![chartFrame a z i, chartFrame a z j]) := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J V
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro a χ T U b g e h k r A D Fref F z hz hconn href q hF i j
  have hq : q ∈ T.baseSet := hz.2
  let φ := T.continuousLinearEquivAt ℝ q hq
  have hφ (u : ASDAdjoint.Fiber E q) : T.continuousLinearMapAt ℝ q u = φ u :=
    T.continuousLinearMapAt_apply_of_mem ℝ hq u
  let v := fun l => chartFrame a z l
  let H := fun l => φ (h q ![v l])
  let B := fun l m => φ (k q ![v l,v m])
  let c := fun l m => CovariantWeakSobolev.tensorCoefficient V b h a ![l] m z
  have hs (l : Fin 4) : (∑ m, c l m • b m) = H l := by
    have he : (fun t : Fin 1 => chartFrame a z (![l] t)) = ![v l] := by
      funext t
      fin_cases t
      rfl
    unfold c CovariantWeakSobolev.tensorCoefficient
    rw [he]
    exact b.sum_repr (H l)
  have hk (l n : Fin 4) :
      (∑ m, CovariantWeakSobolev.tensorCoefficient V b k a
        (Fin.cases l ![n]) m z • b m) = B l n := by
    have he : (fun t : Fin 2 => chartFrame a z (Fin.cases l ![n] t)) = ![v l,v n] := by
      funext t
      fin_cases t <;> rfl
    unfold CovariantWeakSobolev.tensorCoefficient
    rw [he]
    exact b.sum_repr (B l n)
  have hC (l n : Fin 4) :
      (∑ m, (∑ t, CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b a
        l m t z * c n t) • b m) = originalModelCommutatorBilinear (r l z) (H n) := by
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
  have hΓ : Γ i j = Γ j i := by
    unfold Γ
    simp only [fun t => ChartLeviCivita.christoffel_lower_symmetric g a z t i j]
  have hA (l : Fin 4) : A l z = r l z + H l := congrArg (r l z + ·) (hs l)
  have hD (l n : Fin 4) : D l n z = fderiv ℝ (r n) z (e l) +
      (B l n - originalModelCommutatorBilinear (r l z) (H n) + Γ l n) := by
    have hu (t : Fin 4) : Function.update (![n] : Fin 1 → Fin 4) 0 t = ![t] := by
      funext s
      fin_cases s
      simp
    unfold D CovariantWeakSobolev.weakPartialCoefficient
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hu, add_smul, sub_smul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hk, hC]
  have hbr (u w : ASDAdjoint.Fiber E q) :
      φ (originalAdjointCommutator (E.Fiber q) u w) =
        originalModelCommutatorBilinear (φ u) (φ w) := by
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd SU2Model (φ _) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (originalModelCommutatorBilinear _ _)
    have hc (t : ASDAdjoint.Fiber E q) :
        ASDAdjoint.AdjointFiber.toEnd SU2Model (φ t) =
          ASDAdjoint.conjugateInFrame E q (J.unitaryFrame a q hq) t :=
      J.frame_conjugation a q hq t
    rw [hc, originalModelCommutatorBilinear_full_value, hc, hc]
    apply ContinuousLinearMap.ext
    intro x
    let W := J.unitaryFrame a q hq
    change W (ASDAdjoint.AdjointFiber.toEnd _ u (ASDAdjoint.AdjointFiber.toEnd _ w (W.symm x)) -
        ASDAdjoint.AdjointFiber.toEnd _ w (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm x))) =
      W (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm (W (ASDAdjoint.AdjointFiber.toEnd _ w (W.symm x))))) -
        W (ASDAdjoint.AdjointFiber.toEnd _ w (W.symm (W (ASDAdjoint.AdjointFiber.toEnd _ u (W.symm x)))))
    simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]
  have hn : F q ![v i,v j] = Fref q ![v i,v j] +
      (k q ![v i,v j] - k q ![v j,v i]) +
      originalAdjointCommutator (E.Fiber q) (h q ![v i]) (h q ![v j]) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro s
    refine (hF (v i) (v j) s).trans ?_
    change _ = ASDAdjoint.AdjointFiber.toEnd _ (Fref q ![v i,v j]) s +
      ASDAdjoint.AdjointFiber.toEnd _ (k q ![v i,v j] - k q ![v j,v i]) s +
      (ASDAdjoint.AdjointFiber.toEnd _ (h q ![v i]) (ASDAdjoint.AdjointFiber.toEnd _ (h q ![v j]) s) -
       ASDAdjoint.AdjointFiber.toEnd _ (h q ![v j]) (ASDAdjoint.AdjointFiber.toEnd _ (h q ![v i]) s))
    abel
  have hswap (x y : V) :
      originalModelCommutatorBilinear x y = -originalModelCommutatorBilinear y x := by
    apply Subtype.ext
    change ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear x y) =
      -ASDAdjoint.AdjointFiber.toEnd _ (originalModelCommutatorBilinear y x)
    rw [originalModelCommutatorBilinear_full_value, originalModelCommutatorBilinear_full_value]
    abel
  calc
    _ = curvatureRow (fun l => r l z) (fun l n => fderiv ℝ (r n) z (e l)) i j +
        (B i j - B j i) + originalModelCommutatorBilinear (H i) (H j) := by
      simp only [curvatureRow, hA, hD, bracket, map_add, _root_.add_apply, hΓ]
      rw [hswap (H i) (r j z)]
      abel
    _ = _ := by
      rw [href i j]
      change T.continuousLinearMapAt ℝ q (Fref q ![v i,v j]) + _ + _ =
        T.continuousLinearMapAt ℝ q (F q ![v i,v j])
      rw [hn, hφ, hφ, map_add, map_add, map_sub, hbr]

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryWeakPartialRowsReadTheSameNativeCurvature
