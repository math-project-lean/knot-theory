import KnotHolonomy.ProofExecution20261113.OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
open OriginalWeakTransitionsRecoverTheirActualSmoothNativeRows (actualTransitionDerivative
  the_actual_four_matrix_rows_rebuild_their_real_continuous_derivative)
open scoped InnerProductSpace
set_option maxRecDepth 18000
open OriginalContinuousFirstComparisonRowsRecoverTheirActualClassicalDerivatives

namespace KnotHolonomy.ProofExecution20261113.OriginalComparisonProductsPatchWithTheirActualFirstRowsOnEveryOpenSubcover

universe u

-- Extension is only needed to give the derivative its ambient domain.
-- No regularity along the boundary of K is required.
private theorem extend_window_value
    {K : Set E4} {w : ↥K → Matrix2} (hw : Continuous w) :
    ∃ G : E4 → Matrix2, ContinuousOn G (interior K) ∧
      ∀ x, ∀ hx : x ∈ K, G x = w ⟨x, hx⟩ := by
  classical
  let G (x : E4) : Matrix2 :=
    if hx : x ∈ K then w ⟨x, hx⟩ else 0
  have hG (x : E4) (hx : x ∈ K) :
      G x = w ⟨x, hx⟩ := by
    dsimp only [G]
    rw [dite_eq_left hx]
  have hGK : ContinuousOn G K := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (fun y : ↥K => G y.val) = w := by
      funext y
      exact hG y.val y.property
    change Continuous (fun y : ↥K => G y.val)
    rw [heq]
    exact hw
  exact ⟨G, hGK.mono interior_subset, hG⟩

private theorem recover_one_window
    {O K : Set E4} (hKO : K ⊆ O)
    {f : E4 → Matrix2} {d : Fin 4 → E4 → Matrix2}
    {w : ↥K → Matrix2} {a : Fin 4 → ↥K → Matrix2}
    (hf : MemLp f ⊤ (volume.restrict O))
    (hd : ∀ k, MemLp (d k) 6 (volume.restrict O) ∧
      overlapWeakDerivative O f (d k) k)
    (hw : Continuous w) (ha : ∀ k, Continuous (a k))
    (he : ∀ᵐ x ∂volume.restrict K, ∀ hx : x ∈ K,
      w ⟨x,hx⟩ = f x ∧ ∀ k, a k ⟨x,hx⟩ = d k x) :
    ∃ G : E4 → Matrix2, ContDiffOn ℝ 1 G (interior K) ∧
      (G =ᵐ[volume.restrict (interior K)] f) ∧
      ∀ x, ∀ hx : x ∈ interior K,
        G x = w ⟨x,interior_subset hx⟩ ∧
        ∀ k, fderiv ℝ G x (S4StereographicMetric.basis k) =
          a k ⟨x,interior_subset hx⟩ := by
  obtain ⟨G, hG, hGw⟩ := extend_window_value hw
  have hex (k : Fin 4) :
      ∃ p : E4 → Matrix2, ContinuousOn p (interior K) ∧
        ∀ x, ∀ hx : x ∈ K, p x = a k ⟨x,hx⟩ :=
    extend_window_value (ha k)
  let P (k : Fin 4) := (hex k).choose
  have hP (k : Fin 4) : ContinuousOn (P k) (interior K) :=
    (hex k).choose_spec.1
  have hPa (k : Fin 4) (x : E4) (hx : x ∈ K) :
      P k x = a k ⟨x,hx⟩ :=
    (hex k).choose_spec.2 x hx
  have hsub : interior K ⊆ K := interior_subset
  have hO : interior K ⊆ O := hsub.trans hKO
  have he' : ∀ᵐ x ∂volume.restrict (interior K), ∀ hx : x ∈ K,
      w ⟨x,hx⟩ = f x ∧ ∀ k, a k ⟨x,hx⟩ = d k x :=
    ae_restrict_of_ae_restrict_of_subset hsub he
  have hmem : ∀ᵐ x ∂(volume : Measure E4).restrict (interior K),
      x ∈ interior K :=
    ae_restrict_mem isOpen_interior.measurableSet
  have hGf : G =ᵐ[volume.restrict (interior K)] f := by
    filter_upwards [he', hmem] with x hx hxI
    have hxK := hsub hxI
    exact (hGw x hxK).trans (hx hxK).1
  have hPd (k : Fin 4) : P k =ᵐ[volume.restrict (interior K)] d k := by
    filter_upwards [he', hmem] with x hx hxI
    have hxK := hsub hxI
    exact (hPa k x hxK).trans ((hx hxK).2 k)
  obtain ⟨hC, _, hrows⟩ :=
    a_continuous_pair_and_its_continuous_first_weak_rows_already_recover_the_actual_matrix_derivative
      O (interior K) f d G P isOpen_interior hO hf hd hG hP hGf hPd
  refine ⟨G, hC, hGf, ?_⟩
  intro x hx
  have hxK : x ∈ K := hsub hx
  refine ⟨hGw x hxK, ?_⟩
  intro k
  calc
    fderiv ℝ G x (S4StereographicMetric.basis k) =
        P k x := hrows k x hx
    _ = a k ⟨x,hxK⟩ := hPa k x hxK

private theorem agree_on_open_intersection
    {U V : Set E4} (hU : IsOpen U) (hV : IsOpen V)
    {F G f g : E4 → Matrix2}
    (hF : ContinuousOn F U) (hG : ContinuousOn G V)
    (hFf : F =ᵐ[volume.restrict U] f)
    (hGg : G =ᵐ[volume.restrict V] g)
    (hfg : f =ᵐ[volume.restrict (U ∩ V)] g) :
    EqOn F G (U ∩ V) := by
  have hleft : U ∩ V ⊆ U := inter_subset_left
  have hright : U ∩ V ⊆ V := inter_subset_right
  have heF : F =ᵐ[volume.restrict (U ∩ V)] f :=
    ae_restrict_of_ae_restrict_of_subset hleft hFf
  have heG : G =ᵐ[volume.restrict (U ∩ V)] g :=
    ae_restrict_of_ae_restrict_of_subset hright hGg
  have he : F =ᵐ[volume.restrict (U ∩ V)] G :=
    (heF.trans hfg).trans heG.symm
  have hUV : IsOpen (U ∩ V) := hU.inter hV
  have hFc : ContinuousOn F (U ∩ V) := hF.mono hleft
  have hGc : ContinuousOn G (U ∩ V) := hG.mono hright
  exact Measure.eqOn_open_of_ae_eq he hUV hFc hGc

-- Choose only at points in the union.  This also covers an empty family.
private theorem select_agreeing_values
    {ι : Type u} (U : ι → Set E4) (G : ι → E4 → Matrix2)
    (h : ∀ i j, EqOn (G i) (G j) (U i ∩ U j)) :
    ∃ H : E4 → Matrix2, ∀ i, EqOn H (G i) (U i) := by
  classical
  let W := ⋃ i, U i
  have hcover (x : E4) (hx : x ∈ W) : ∃ i, x ∈ U i :=
    mem_iUnion.mp hx
  let index (x : E4) (hx : x ∈ W) := (hcover x hx).choose
  have hindex (x : E4) (hx : x ∈ W) : x ∈ U (index x hx) :=
    (hcover x hx).choose_spec
  let H (x : E4) : Matrix2 :=
    if hx : x ∈ W then G (index x hx) x else 0
  refine ⟨H, ?_⟩
  intro i x hx
  have hxW : x ∈ W := mem_iUnion.mpr ⟨i, hx⟩
  have hchosen : H x = G (index x hxW) x := by
    dsimp only [H]
    rw [dite_eq_left hxW]
  calc
    H x = G (index x hxW) x := hchosen
    _ = G i x := h (index x hxW) i ⟨hindex x hxW, hx⟩

private theorem transfer_open_derivatives
    {ι : Type u} {U : ι → Set E4} (hU : ∀ i, IsOpen (U i))
    {G : ι → E4 → Matrix2} {H : E4 → Matrix2}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) (U i))
    (he : ∀ i, EqOn H (G i) (U i)) :
    ContDiffOn ℝ 1 H (⋃ i, U i) ∧
      ∀ i, EqOn (fderiv ℝ H) (fderiv ℝ (G i)) (U i) := by
  have hlocal (i : ι) (x : E4) (hx : x ∈ U i) :
      H =ᶠ[𝓝 x] G i := by
    filter_upwards [(hU i).mem_nhds hx] with y hy
    exact he i hy
  have hregular (x : E4) (hx : x ∈ ⋃ i, U i) :
      ContDiffAt ℝ 1 H x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have hGi : ContDiffAt ℝ 1 (G i) x :=
      (hG i).contDiffAt ((hU i).mem_nhds hi)
    exact hGi.congr_of_eventuallyEq (hlocal i x hi)
  have hglobal : ContDiffOn ℝ 1 H (⋃ i, U i) := by
    intro x hx
    exact (hregular x hx).contDiffWithinAt
  have hder (i : ι) :
      EqOn (fderiv ℝ H) (fderiv ℝ (G i)) (U i) := by
    intro x hx
    have hnear : H =ᶠ[𝓝 x] G i := hlocal i x hx
    exact hnear.fderiv_eq
  exact ⟨hglobal, hder⟩

theorem the_agreeing_weak_comparisons_have_one_classical_representative_reading_all_the_same_first_rows :
  ∀ {ι : Type u} (O K : ι → Set E4)
    (f : ι → E4 → Matrix2) (d : ι → Fin 4 → E4 → Matrix2)
    (w : ∀ i, ↥(K i) → Matrix2) (a : ∀ i, Fin 4 → ↥(K i) → Matrix2),
    let W := ⋃ i, interior (K i)
    (∀ i, K i ⊆ O i) →
    (∀ i, MemLp (f i) ⊤ ((volume : Measure E4).restrict (O i)) ∧
      (∀ k, MemLp (d i k) 6 ((volume : Measure E4).restrict (O i)) ∧
        overlapWeakDerivative (O i) (f i) (d i k) k) ∧
      Continuous (w i) ∧ (∀ k, Continuous (a i k)) ∧
      ∀ᵐ x ∂(volume : Measure E4).restrict (K i), ∀ hx : x ∈ K i,
        w i ⟨x,hx⟩ = f i x ∧ ∀ k, a i k ⟨x,hx⟩ = d i k x) →
    (∀ i j, f i =ᵐ[(volume : Measure E4).restrict (interior (K i) ∩ interior (K j))] f j) →
    ∃ H : E4 → Matrix2, ContDiffOn ℝ 1 H W ∧
      (∀ i x, ∀ hx : x ∈ interior (K i),
        H x = w i ⟨x,interior_subset hx⟩ ∧
        ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = a i k ⟨x,interior_subset hx⟩) ∧
      ∀ i, ∀ᵐ x ∂(volume : Measure E4).restrict (interior (K i)),
        H x = f i x ∧ ∀ k, fderiv ℝ H x (S4StereographicMetric.basis k) = d i k x := by
  intro ι O K f d w a W hKO hdata hpair
  let U (i : ι) := interior (K i)
  have hU (i : ι) : IsOpen (U i) := isOpen_interior
  have hlocal (i : ι) :
      ∃ G : E4 → Matrix2, ContDiffOn ℝ 1 G (U i) ∧
        (G =ᵐ[volume.restrict (U i)] f i) ∧
        ∀ x, ∀ hx : x ∈ U i,
          G x = w i ⟨x,interior_subset hx⟩ ∧
          ∀ k, fderiv ℝ G x (S4StereographicMetric.basis k) =
            a i k ⟨x,interior_subset hx⟩ := by
    obtain ⟨hf, hd, hw, ha, he⟩ := hdata i
    exact recover_one_window (hKO i) hf hd hw ha he
  let G (i : ι) := (hlocal i).choose
  have hG (i : ι) : ContDiffOn ℝ 1 (G i) (U i) :=
    (hlocal i).choose_spec.1
  have hGf (i : ι) : G i =ᵐ[volume.restrict (U i)] f i :=
    (hlocal i).choose_spec.2.1
  have hGa (i : ι) (x : E4) (hx : x ∈ U i) :
      G i x = w i ⟨x,interior_subset hx⟩ ∧
      ∀ k, fderiv ℝ (G i) x (S4StereographicMetric.basis k) =
        a i k ⟨x,interior_subset hx⟩ :=
    (hlocal i).choose_spec.2.2 x hx
  have hagree (i j : ι) : EqOn (G i) (G j) (U i ∩ U j) := by
    have hi : ContinuousOn (G i) (U i) := (hG i).continuousOn
    have hj : ContinuousOn (G j) (U j) := (hG j).continuousOn
    exact agree_on_open_intersection (hU i) (hU j) hi hj
      (hGf i) (hGf j) (hpair i j)
  obtain ⟨H, hHG⟩ := select_agreeing_values U G hagree
  have htransfer :
      ContDiffOn ℝ 1 H W ∧
        ∀ i, EqOn (fderiv ℝ H) (fderiv ℝ (G i)) (U i) :=
    transfer_open_derivatives hU hG hHG
  have hvalue (i : ι) (x : E4) (hx : x ∈ U i) :
      H x = w i ⟨x,interior_subset hx⟩ := by
    calc
      H x = G i x := hHG i hx
      _ = w i ⟨x,interior_subset hx⟩ := (hGa i x hx).1
  have hrow (i : ι) (x : E4) (hx : x ∈ U i) (k : Fin 4) :
      fderiv ℝ H x (S4StereographicMetric.basis k) =
        a i k ⟨x,interior_subset hx⟩ := by
    have hder : fderiv ℝ H x = fderiv ℝ (G i) x :=
      htransfer.2 i hx
    calc
      fderiv ℝ H x (S4StereographicMetric.basis k) =
          fderiv ℝ (G i) x (S4StereographicMetric.basis k) := by rw [hder]
      _ = a i k ⟨x,interior_subset hx⟩ := (hGa i x hx).2 k
  refine ⟨H, htransfer.1, ?_, ?_⟩
  · intro i x hx
    exact ⟨hvalue i x hx, hrow i x hx⟩
  · intro i
    have hsub : U i ⊆ K i := interior_subset
    have hae : ∀ᵐ x ∂(volume : Measure E4).restrict (U i),
        ∀ hx : x ∈ K i,
          w i ⟨x,hx⟩ = f i x ∧ ∀ k, a i k ⟨x,hx⟩ = d i k x :=
      ae_restrict_of_ae_restrict_of_subset hsub (hdata i).2.2.2.2
    have hmem : ∀ᵐ x ∂(volume : Measure E4).restrict (U i), x ∈ U i :=
      ae_restrict_mem (hU i).measurableSet
    filter_upwards [hae, hmem] with x he hx
    have hxK : x ∈ K i := hsub hx
    obtain ⟨hf, hd⟩ := he hxK
    constructor
    · calc
        H x = w i ⟨x,hxK⟩ := hvalue i x hx
        _ = f i x := hf
    · intro k
      calc
        fderiv ℝ H x (S4StereographicMetric.basis k) =
            a i k ⟨x,hxK⟩ := hrow i x hx k
        _ = d i k x := hd k

end KnotHolonomy.ProofExecution20261113.OriginalComparisonProductsPatchWithTheirActualFirstRowsOnEveryOpenSubcover
