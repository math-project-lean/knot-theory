import KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open private matrix_reading_is_bounded from
  KnotHolonomy.ProofExecution20261113.OriginalTheActualUniformChartRowsReadAlongEveryBoundedFamilyOfLiftedVelocities
set_option maxHeartbeats 192000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

namespace KnotHolonomy.ProofExecution20261113.OriginalAllFourActualGaugeRowsDefineOneSmoothCorrectedVelocityOperatorIncludingBothEndFaces

/-- Read the four coefficients in two stages. Linearity in the velocity gives
the operator, while linearity in the tuple gives smooth dependence on all rows. -/
private theorem four_row_operator :
    ∃ D : (Fin 4 → V) →L[ℝ] E4 →L[ℝ] Matrix2,
      ∀ (b : Fin 4 → V) (v : E4),
        D b v = ∑ j : Fin 4, v j • matrixRead (b j) := by
  obtain ⟨M, hM⟩ := matrix_reading_is_bounded
  let A : (Fin 4 → V) → E4 →ₗ[ℝ] Matrix2 := fun b =>
    { toFun := fun v => ∑ j : Fin 4, v j • M (b j)
      map_add' := by
        intro u v
        change (∑ j : Fin 4, (u j + v j) • M (b j)) =
          (∑ j : Fin 4, u j • M (b j)) + ∑ j : Fin 4, v j • M (b j)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r v
        change (∑ j : Fin 4, (r * v j) • M (b j)) =
          r • ∑ j : Fin 4, v j • M (b j)
        simp only [mul_smul, Finset.smul_sum] }
  let B : (Fin 4 → V) → E4 →L[ℝ] Matrix2 :=
    fun b => (A b).toContinuousLinearMap
  have hB (b : Fin 4 → V) (v : E4) :
      B b v = ∑ j : Fin 4, v j • M (b j) := rfl
  let C : (Fin 4 → V) →ₗ[ℝ] E4 →L[ℝ] Matrix2 :=
    { toFun := B
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro v
        change B (a + b) v = B a v + B b v
        simp only [hB, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r b
        apply ContinuousLinearMap.ext
        intro v
        change B (r • b) v = r • B b v
        rw [hB, hB, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.smul_apply, map_smul]
        exact smul_comm (v j) r (M (b j)) }
  refine ⟨C.toContinuousLinearMap, ?_⟩
  intro b v
  change B b v = _
  simp only [hB, hM]

/-- The chart velocity is read before the matrix transformation. The additive
correction acts directly on the original velocity. -/
private theorem corrected_operator_on_chart
    (W : Set E4) (H : E4 → E4) (T : E4 → Matrix2 →L[ℝ] Matrix2)
    (R : E4 → E4 →L[ℝ] Matrix2)
    (hW : IsOpen W) (hH : ContDiffOn ℝ ∞ H W)
    (hT : ContDiffOn ℝ ∞ T W) (hR : ContDiffOn ℝ ∞ R W) :
    ∃ P : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2,
      ContDiffOn ℝ ∞ P (W ×ˢ Set.univ) ∧
      ∀ x ∈ W, ∀ (b : Fin 4 → V) (v : E4),
        P (x,b) v =
          T x (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (b j)) + R x v := by
  obtain ⟨D, hD⟩ := four_row_operator
  let P := fun p : E4 × (Fin 4 → V) =>
    (T p.1).comp ((D p.2).comp (fderiv ℝ H p.1)) + R p.1
  refine ⟨P, ?_, ?_⟩
  · let U : Set (E4 × (Fin 4 → V)) := W ×ˢ Set.univ
    have hfst : ContDiffOn ℝ ∞ (Prod.fst : E4 × (Fin 4 → V) → E4) U :=
      contDiffOn_fst
    have hmap : MapsTo Prod.fst U W := fun _ hp => hp.1
    have hdH : ContDiffOn ℝ ∞ (fderiv ℝ H) W :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hW).mp hH).2
    have hv : ContDiffOn ℝ ∞ (fun p : E4 × (Fin 4 → V) => fderiv ℝ H p.1) U :=
      hdH.comp hfst hmap
    have hd : ContDiffOn ℝ ∞ (fun p : E4 × (Fin 4 → V) => D p.2) U :=
      (D.contDiff.comp contDiff_snd).contDiffOn
    have hread : ContDiffOn ℝ ∞
        (fun p : E4 × (Fin 4 → V) => (D p.2).comp (fderiv ℝ H p.1)) U :=
      hd.clm_comp hv
    exact ((hT.comp hfst hmap).clm_comp hread).add (hR.comp hfst hmap)
  · intro x _ b v
    change T x (D b (fderiv ℝ H x v)) + R x v = _
    rw [hD]

/-- Lift a change of parameters by the identity on the tuple. Only the first
factor contributes a derivative to the velocity argument. -/
private theorem smooth_velocity_pullback
    {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set A} {Z : Set E}
    {P : A × (Fin 4 → V) → A →L[ℝ] Matrix2} {f : E → A}
    (hP : ContDiffOn ℝ ∞ P (W ×ˢ Set.univ))
    (hZ : IsOpen Z) (hf : ContDiffOn ℝ ∞ f Z) (hmap : MapsTo f Z W) :
    ContDiffOn ℝ ∞
      (fun p : E × (Fin 4 → V) => (P (f p.1, p.2)).comp (fderiv ℝ f p.1))
      (Z ×ˢ Set.univ) := by
  let U : Set (E × (Fin 4 → V)) := Z ×ˢ Set.univ
  let lift := fun p : E × (Fin 4 → V) => (f p.1, p.2)
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : E × (Fin 4 → V) → E) U :=
    contDiffOn_fst
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : E × (Fin 4 → V) → (Fin 4 → V)) U :=
    contDiffOn_snd
  have hz : MapsTo Prod.fst U Z := fun _ hp => hp.1
  have hlift : ContDiffOn ℝ ∞ lift U :=
    (hf.comp hfst hz).prodMk hsnd
  have htarget : MapsTo lift U (W ×ˢ Set.univ) := by
    intro p hp
    exact ⟨hmap hp.1, Set.mem_univ _⟩
  have hbase : ContDiffOn ℝ ∞ (P ∘ lift) U :=
    hP.comp hlift htarget
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) Z :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hZ).mp hf).2
  exact hbase.clm_comp (hd.comp hfst hz)

/-- Apply the chain rule at a velocity in an arbitrary normed parameter space.
Openness allows ordinary derivatives at both points. -/
private theorem composite_velocity
    {A E G : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : Set A} {Z : Set E} {g : A → G} {f : E → A}
    (hW : IsOpen W) (hg : ContDiffOn ℝ ∞ g W)
    (hZ : IsOpen Z) (hf : ContDiffOn ℝ ∞ f Z) (hmap : MapsTo f Z W)
    (x : E) (hx : x ∈ Z) (v : E) :
    fderiv ℝ (g ∘ f) x v = fderiv ℝ g (f x) (fderiv ℝ f x v) := by
  have hx' : f x ∈ W := hmap hx
  have hdg : DifferentiableAt ℝ g (f x) :=
    (hg.differentiableOn (by simp) (f x) hx').differentiableAt (hW.mem_nhds hx')
  have hdf : DifferentiableAt ℝ f x :=
    (hf.differentiableOn (by simp) x hx).differentiableAt (hZ.mem_nhds hx)
  exact congrArg (fun D : E →L[ℝ] G => D v) (fderiv_comp x hdg hdf)

/-- Apply the first restriction formula to the face velocity. The chart term
and the correction use different composites, so retain both chain rules. -/
private theorem restrict_corrected_formula_to_face
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Z : Set E} {Y : Set F} {f q : E → E4} {e : F → E}
    (T : E4 → Matrix2 →L[ℝ] Matrix2) (R : E4 → E4 →L[ℝ] Matrix2)
    (P : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2)
    (hZ : IsOpen Z) (hf : ContDiffOn ℝ ∞ f Z) (hq : ContDiffOn ℝ ∞ q Z)
    (hY : IsOpen Y) (he : ContDiffOn ℝ ∞ e Y) (heZ : MapsTo e Y Z)
    (hread : ∀ x ∈ Z, ∀ (b : Fin 4 → V) (u : E),
      P (f x,b) (fderiv ℝ f x u) =
        T (f x) (∑ j : Fin 4, (fderiv ℝ q x u) j • matrixRead (b j)) +
          R (f x) (fderiv ℝ f x u))
    (y : F) (hy : y ∈ Y) (b : Fin 4 → V) (v : F) :
    let u := fderiv ℝ e y v
    P (f (e y),b) (fderiv ℝ f (e y) u) =
        P ((f ∘ e) y,b) (fderiv ℝ (f ∘ e) y v) ∧
    P (f (e y),b) (fderiv ℝ f (e y) u) =
        T (f (e y)) (∑ j : Fin 4, (fderiv ℝ (q ∘ e) y v) j • matrixRead (b j)) +
          R (f (e y)) (fderiv ℝ (f ∘ e) y v) := by
  have hfv := composite_velocity hZ hf hY he heZ y hy v
  have hqv := composite_velocity hZ hq hY he heZ y hy v
  constructor
  · exact congrArg (fun w : E4 => P (f (e y),b) w) hfv.symm
  · rw [hqv, hfv]
    exact hread (e y) (heZ hy) b (fderiv ℝ e y v)

theorem a_single_smooth_velocity_operator_reads_every_corrected_four_tuple_and_restricts_to_each_smooth_face :
  ∀ (W : Set E4) (H : E4 → E4) (T : E4 → Matrix2 →L[ℝ] Matrix2)
      (R : E4 → E4 →L[ℝ] Matrix2),
    IsOpen W → ContDiffOn ℝ ∞ H W → ContDiffOn ℝ ∞ T W → ContDiffOn ℝ ∞ R W →
    ∃ P : E4 × (Fin 4 → V) → E4 →L[ℝ] Matrix2,
    ContDiffOn ℝ ∞ P (W ×ˢ Set.univ) ∧
    (∀ x ∈ W, ∀ (b : Fin 4 → V) (v : E4),
      P (x,b) v = T x (∑ j : Fin 4, (fderiv ℝ H x v) j • matrixRead (b j)) + R x v) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (Z : Set E) (f : E → E4), IsOpen Z → ContDiffOn ℝ ∞ f Z → MapsTo f Z W →
      let q := H ∘ f
      let Q := fun p : E × (Fin 4 → V) => (P (f p.1, p.2)).comp (fderiv ℝ f p.1)
      ContDiffOn ℝ ∞ q Z ∧ ContDiffOn ℝ ∞ Q (Z ×ˢ Set.univ) ∧
      (∀ x ∈ Z, ∀ (b : Fin 4 → V) (v : E),
        Q (x,b) v = T (f x) (∑ j : Fin 4, (fderiv ℝ q x v) j • matrixRead (b j)) +
          R (f x) (fderiv ℝ f x v)) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (Y : Set F) (e : F → E), IsOpen Y → ContDiffOn ℝ ∞ e Y → MapsTo e Y Z →
        let L := fun p : F × (Fin 4 → V) => (Q (e p.1, p.2)).comp (fderiv ℝ e p.1)
        ContDiffOn ℝ ∞ (q ∘ e) Y ∧ ContDiffOn ℝ ∞ L (Y ×ˢ Set.univ) ∧
        ∀ y ∈ Y, ∀ (b : Fin 4 → V) (v : F),
          L (y,b) v = P ((f ∘ e) y,b) (fderiv ℝ (f ∘ e) y v) ∧
          L (y,b) v =
            T (f (e y)) (∑ j : Fin 4, (fderiv ℝ (q ∘ e) y v) j • matrixRead (b j)) +
              R (f (e y)) (fderiv ℝ (f ∘ e) y v) := by
  intro W H T R hW hH hT hR
  obtain ⟨P, hP, hread⟩ := corrected_operator_on_chart W H T R hW hH hT hR
  refine ⟨P, hP, hread, ?_⟩
  intro E _ _ Z f hZ hf hfW
  let q := H ∘ f
  let Q := fun p : E × (Fin 4 → V) =>
    (P (f p.1, p.2)).comp (fderiv ℝ f p.1)
  have hq : ContDiffOn ℝ ∞ q Z :=
    hH.comp hf hfW
  have hQ : ContDiffOn ℝ ∞ Q (Z ×ˢ Set.univ) :=
    smooth_velocity_pullback hP hZ hf hfW
  have hQread : ∀ x ∈ Z, ∀ (b : Fin 4 → V) (v : E),
      Q (x,b) v =
        T (f x) (∑ j : Fin 4, (fderiv ℝ q x v) j • matrixRead (b j)) +
          R (f x) (fderiv ℝ f x v) := by
    intro x hx b v
    have hv : fderiv ℝ q x v = fderiv ℝ H (f x) (fderiv ℝ f x v) :=
      composite_velocity hW hH hZ hf hfW x hx v
    rw [hv]
    exact hread (f x) (hfW hx) b (fderiv ℝ f x v)
  refine ⟨hq, hQ, hQread, ?_⟩
  intro F _ _ Y e hY he heZ
  let L := fun p : F × (Fin 4 → V) =>
    (Q (e p.1, p.2)).comp (fderiv ℝ e p.1)
  have hqe : ContDiffOn ℝ ∞ (q ∘ e) Y :=
    hq.comp he heZ
  have hL : ContDiffOn ℝ ∞ L (Y ×ˢ Set.univ) :=
    smooth_velocity_pullback hQ hY he heZ
  refine ⟨hqe, hL, ?_⟩
  intro y hy b v
  exact restrict_corrected_formula_to_face T R P hZ hf hq hY he heZ hQread y hy b v

end KnotHolonomy.ProofExecution20261113.OriginalAllFourActualGaugeRowsDefineOneSmoothCorrectedVelocityOperatorIncludingBothEndFaces
