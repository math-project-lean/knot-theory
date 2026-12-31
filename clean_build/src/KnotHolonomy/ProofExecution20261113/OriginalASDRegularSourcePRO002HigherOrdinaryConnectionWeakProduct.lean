import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeakEquationBridge

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal InnerProductSpace BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryRoughConnectionRows
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFixedReadWeakJets

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryConnectionWeakProduct

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev Slots (O : Set V) := List (Fin 4) → Lp C 2 ((volume : Measure V).restrict O)

/-- The original twelve-coordinate connection contraction gains no false
regularity and loses no current order: H^s a times H^k u is H^k for s>=4,
k<s. It is exactly the same fixed kappa product occurring in the actual rough
ordinary lower row, with the same smooth physical principal matrix. -/
theorem same_original_twelve_coordinate_connection_product_retains_the_current_weak_order
    (κ : Fin 3 → Fin 3 → Fin 3 → ℝ) (j : Fin 4)
    (x0 : V) (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hBox : Metric.closedBall x0 R ⊆
      {x : V | ∀ i : Fin 4, WithLp.ofLp x i ∈ Ioo (-Real.pi) Real.pi})
    (U : Set V) (hU : IsOpen U) (hRU : Metric.closedBall x0 R ⊆ U)
    (Mout : V → C →L[ℝ] C) (hMout : ContDiffOn ℝ ∞ Mout U)
    (s k : ℕ) (hs : 4 ≤ s) (hks : k < s)
    (a u : Slots (Metric.ball x0 R))
    (ha : OrderedWeakJets (Metric.ball x0 R) s a)
    (hu : OrderedWeakJets (Metric.ball x0 R) k u) :
    ∃ out : Slots (Metric.ball x0 r),
      OrderedWeakJets (Metric.ball x0 r) k out ∧
      ((fun x => out [] x) =ᵐ[(volume : Measure V).restrict (Metric.ball x0 r)]
        fun x => Mout x (connectionAction κ j (a [] x) (u [] x))) := by
  let n := Fintype.card I
  let Fc := EuclideanSpace ℝ (Fin n)
  let e : C ≃ₗᵢ[ℝ] Fc :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin I)
  let A := e.toContinuousLinearEquiv.toContinuousLinearMap
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let μR := (volume : Measure V).restrict (Metric.ball x0 R)
  let μr := (volume : Measure V).restrict (Metric.ball x0 r)
  let a' := fun word => A.compLpL 2 μR (a word)
  let u' := fun word => A.compLpL 2 μR (u word)
  let T : Fc →L[ℝ] Fc →L[ℝ] Fc :=
    ((ContinuousLinearMap.compL ℝ C C Fc A).comp (connectionAction κ j)).bilinearComp B B
  let Mout' := fun x => (A.comp (Mout x)).comp B
  have hMout' : ContDiffOn ℝ ∞ Mout' U :=
    (contDiffOn_const.clm_comp hMout).clm_comp contDiffOn_const
  have ha' :
      OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts.WeakOrdered n
        (Metric.ball x0 R) s a' :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet A
      (Metric.ball x0 R) s a ha
  have hu' :
      OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts.WeakOrdered n
        (Metric.ball x0 R) k u' :=
    same_fixed_linear_read_preserves_every_actual_ordered_weak_jet A
      (Metric.ball x0 R) k u hu
  obtain ⟨D,hD,hProduct⟩ :=
    OriginalASDRegularSourcePRO002HigherAsymmetricPhysicalProducts.same_higher_connection_preserves_the_current_physical_weak_order
      n n n x0 R r hr hrR hBox U hU hRU
      (fun _ => ContinuousLinearMap.id ℝ Fc) Mout' contDiffOn_const hMout' s k hs hks
  obtain ⟨out,hWeak,hZero,hNorm⟩ := hProduct T a' u' ha' hu'
  let outC := fun word => B.compLpL 2 μr (out word)
  refine ⟨outC,?_,?_⟩
  · exact same_fixed_linear_read_preserves_every_actual_ordered_weak_jet B
      (Metric.ball x0 r) k out hWeak
  · have hMon : μr ≤ μR :=
      Measure.restrict_mono (Metric.ball_subset_ball hrR.le) le_rfl
    have hPoint (x : V) (av uv : C) :
        B (Mout' x (T (A av) (A uv))) = Mout x (connectionAction κ j av uv) := by
      change e.symm (e (Mout x (e.symm (e
        (connectionAction κ j (e.symm (e av)) (e.symm (e uv))))))) = _
      simp only [e.symm_apply_apply]
    filter_upwards [B.coeFn_compLpL (out []),hZero,
      ae_mono hMon (A.coeFn_compLpL (a [])),
      ae_mono hMon (A.coeFn_compLpL (u []))] with x hb hz ha hu
    change B.compLpL 2 μr (out []) x = _
    rw [hb,hz]
    change B (Mout' x (T (a' [] x) (u' [] x))) = _
    rw [ha,hu]
    exact hPoint x (a [] x) (u [] x)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherOrdinaryConnectionWeakProduct
