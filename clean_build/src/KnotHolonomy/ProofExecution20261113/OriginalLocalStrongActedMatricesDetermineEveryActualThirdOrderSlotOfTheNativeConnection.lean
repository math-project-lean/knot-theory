import KnotHolonomy.ProofExecution20261113.OriginalAllTheStrongMatrixRowsReadTheSameOrderedWeakGermsInEverySmoothFiniteFrame
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalAllTheStrongMatrixRowsReadTheSameOrderedWeakGermsInEverySmoothFiniteFrame
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors oneReadTwelve)
open private modelActualEquiv from KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 920000000
set_option maxRecDepth 162000

namespace KnotHolonomy.ProofExecution20261113.OriginalLocalStrongActedMatricesDetermineEveryActualThirdOrderSlotOfTheNativeConnection

private theorem colorCount : Colors = 3 := by
  let f : ASDAdjoint.AdjointModel ≃ₗ[ℝ] (ℝ × ℂ) :=
    modelActualEquiv.trans SU2Coordinates.coordinates.toLinearEquiv
  change Module.finrank ℝ ASDAdjoint.AdjointModel = 3
  rw [f.finrank_eq, Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]

private def column (j : Fin 4) : ASDAdjoint.AdjointModel →L[ℝ] FullRead 1 :=
  let e := stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun p : (Fin 1 → Fin 4) × Fin Colors =>
        if p.1 0 = j then e.repr v p.2 else 0)
      map_add' := by
        intro u v
        apply PiLp.ext
        rintro ⟨w, i⟩
        by_cases h : w 0 = j <;> simp [h, PiLp.add_apply]
      map_smul' := by
        intro r u
        apply PiLp.ext
        rintro ⟨w, i⟩
        by_cases h : w 0 = j <;> simp [h, PiLp.smul_apply] }

private theorem pack (u : FullRead 1) (a : Fin 4 → ASDAdjoint.AdjointModel)
    (hu : ∀ j, ∀ i : Fin Colors, u.ofLp (![j], i) =
      (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr (a j) i) :
    u = ∑ j, column j (a j) := by
  apply PiLp.ext
  rintro ⟨w, i⟩
  have hw : w = ![w 0] := by
    funext t
    rewrite [Subsingleton.elim t (0 : Fin 1)]
    rfl
  let p : FullRead 1 →L[ℝ] ℝ := EuclideanSpace.proj (w, i)
  change u.ofLp (w, i) = p (∑ j, column j (a j))
  have hp (j : Fin 4) : p (column j (a j)) =
      if w 0 = j then (stdOrthonormalBasis ℝ ASDAdjoint.AdjointModel).repr (a j) i else 0 := rfl
  rw [map_sum]
  simp only [hp, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (congrArg (fun q : Fin 1 → Fin 4 => u.ofLp (q, i)) hw).trans (hu (w 0) i)

theorem the_actual_four_matrix_rows_determine_the_same_full_ordered_connection_jets_on_every_small_physical_ball :
  ∀ (k : ℕ) (x : V) (U : Set V), x ∈ Metric.ball (0 : V) 1 →
    IsOpen U → x ∈ U →
    let E := ASDAdjoint.AdjointModel
    let e := stdOrthonormalBasis ℝ E
    ∀ (c : Fin 4 → ℕ → V → Matrix2) (R : Fin 4 → V → E),
      (∀ j, StrongReadAt k x (c j)) → (∀ j, ContDiffOn ℝ ∞ (R j) U) →
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
        let O := Metric.ball x r
        let μ := (volume : Measure V).restrict O
        Metric.closedBall x r ⊆ U ∧
        ∀ (a : Fin 4 → ℕ → V → E) (J : ℕ → List (Fin 4) → Lp (FullRead 1) 2 μ),
          (∀ n, OrderedWeakJets O k (J n)) →
          (∀ n, ∀ᵐ z ∂μ, ∀ j,
            matrixRead (a j n z + R j z) = c j n z ∧
            ∀ i : Fin Colors, (J n [] z).ofLp (![j], i) = e.repr (a j n z) i) →
          ∀ l : List (Fin 4), l.length ≤ k → CauchySeq (fun n => J n l) := by
  intro k x U hx hU hxU
  let E := ASDAdjoint.AdjointModel
  dsimp only
  intro c R hc hR
  obtain ⟨read, project, hread, _, hleft, _⟩ :=
    OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra.the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  have hinv (v : E) : project (matrixRead v) = v := by
    rw [← hread]
    exact DFunLike.congr_fun hleft v
  let A := fun (j : Fin 4) (_ : V) => (column j).comp project
  let b := fun z => -(∑ j, column j (R j z))
  have hb : ContDiffOn ℝ ∞ b U := by
    apply ContDiffOn.neg
    refine ContDiffOn.sum (f := fun j z => column j (R j z)) ?_
    intro j _
    have ht : ContDiff ℝ ∞ (fun v : E => column j v) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := FullRead 1) (column j)
    exact ht.comp_contDiffOn (hR j)
  let T := oneReadTwelve colorCount
  let inc := T.toContinuousLinearEquiv.toContinuousLinearMap
  let proj := T.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have H :=
    the_same_finite_smooth_affine_read_of_all_strong_rows_has_its_actual_ordered_weak_words
      k x U c A b inc proj hx hU hxU hc (fun _ => contDiffOn_const) hb
      (fun y => T.symm_apply_apply y)
  filter_upwards [H.2] with r hr
  obtain ⟨hsub, D, hD, hC, huniq⟩ := hr
  refine ⟨hsub, ?_⟩
  intro a J hJ hz l hl
  have hzero (n : ℕ) : (fun z => J n [] z) =ᵐ[(volume : Measure V).restrict (Metric.ball x r)]
      (fun z => b z + ∑ j, A j z (c j n z)) := by
    filter_upwards [hz n] with z hz'
    have hj (j : Fin 4) : A j z (c j n z) = column j (a j n z) + column j (R j z) := by
      change column j (project (c j n z)) = _
      rw [← (hz' j).1, hinv, map_add]
    rw [pack (J n [] z) (fun j => a j n z) (fun j => (hz' j).2)]
    simp only [hj, Finset.sum_add_distrib, b]
    abel
  have he : (fun n => J n l) = (fun n => D n l) :=
    funext (huniq J (fun n => ⟨hJ n, hzero n⟩) l hl)
  rw [he]
  exact hC l hl

end KnotHolonomy.ProofExecution20261113.OriginalLocalStrongActedMatricesDetermineEveryActualThirdOrderSlotOfTheNativeConnection
