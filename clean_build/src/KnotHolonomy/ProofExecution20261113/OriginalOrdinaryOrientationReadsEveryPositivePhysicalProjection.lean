import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection
open OriginalCoulombGaugeHasItsActualFourCoordinateRows (PairValues nativePairRead positiveProjectedPair)
open OriginalPhysicalCoulombHasItsSameLocalW16 (physicalVolume)
open scoped Matrix Matrix.Norms.Elementwise MatrixOrder
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 7500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection

universe u

open OriginalASDRegularSourcePRO002OrdinaryAffineOrientation
open private axis coordinate_sum bilinear_slots evaluated_top_form_basis_det
    physical_volume_coefficient_in_actual_axes native_ambient_inclusion_orientation_ne_zero
    hodge_in_physical_axes from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

theorem the_actual_ordinary_chart_reads_the_original_self_dual_part_in_every_positive_linear_frame :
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
    S.GeometryConditions →
    ∀ a : ASDGeometry.Complement G,
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let U := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
      let g := ASDGeometry.chartMetricGram G S.metricData.metric a
      let row := fun (H : ASDClosedGraph.TwoForm E) (z : Model 4) (i j : Fin 4) =>
        T.continuousLinearMapAt ℝ (χ.symm z) (H (χ.symm z) ![chartFrame a z i, chartFrame a z j])
      ∃ (R σ : ℝ), 0 < R ∧ Metric.closedBall (χ a) R ⊆ U ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ (L : Model 4 ≃L[ℝ] Model 4) (H : ASDClosedGraph.TwoForm E) (z : Model 4),
          let P : Matrix (Fin 4) (Fin 4) ℝ := fun a i => (L (S4StereographicMetric.basis i)).ofLp a
          let gL := Pᵀ * (g z * P)
          let FL := fun (Y : ASDClosedGraph.TwoForm E) (i j : Fin 4) =>
            ∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • row Y z a b
          0 < σ * P.det → z ∈ Metric.closedBall (χ a) R →
          ∀ l : Fin 6, positiveProjectedPair gL (nativePairRead (FL H)) l =
            FL (ASDClosedGraph.selfDualPart E S.metricData.metric H)
              (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) := by
  classical
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J V
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro _hG anchor χ T U gram row
  let Base := ASDGeometry.Complement G
  let t := trivializationAt (Model 4) (TangentSpace (𝓡 4)) anchor
  let dir := fun (q : Base) (i : Fin 4) => t.symmL ℝ q (axis i)
  let ρ := fun q : Base => ASDGeometry.orientationForm G q (dir q)
  have hsrc : anchor ∈ χ.source := mem_extChartAt_source anchor
  have hχ : χ.symm (χ anchor) = anchor := χ.left_inv hsrc
  have htarget := (isOpen_extChartAt_target anchor).mem_nhds (χ.map_source hsrc)
  have hinv : ContinuousAt χ.symm (χ anchor) :=
    (continuousOn_extChartAt_symm anchor).continuousAt htarget
  have hU : U ∈ 𝓝 (χ anchor) := by
    apply inter_mem htarget
    apply hinv.preimage_mem_nhds
    apply T.open_baseSet.mem_nhds
    rw [hχ]
    exact FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hne : ρ anchor ≠ 0 := by
    have hb : anchor ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    let C := t.continuousLinearEquivAt ℝ anchor hb
    let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map C.symm.toLinearEquiv
    have hbasis : (b : Fin 4 → TangentSpace (𝓡 4) anchor) = dir anchor := by
      funext i
      change C.symm (EuclideanSpace.basisFun (Fin 4) ℝ i) = t.symmL ℝ anchor (axis i)
      rw [EuclideanSpace.basisFun_apply]
      exact congrFun (t.symm_continuousLinearEquivAt_eq (R := ℝ) hb) _
    intro hz
    apply native_ambient_inclusion_orientation_ne_zero G anchor
    rw [evaluated_top_form_basis_det b, hbasis]
    exact mul_eq_zero_of_left hz _
  have hρ : ContinuousAt ρ (χ.symm (χ anchor)) := by
    rw [hχ]
    exact (same_fixed_anchored_coordinate_orientation_is_smooth G anchor
      (ContinuousLinearEquiv.refl ℝ (Model 4))).continuousOn.continuousAt
        ((isOpen_extChartAt_source anchor).mem_nhds hsrc)
  let σ : ℝ := if 0 < ρ anchor then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have hs : ∀ᶠ z in 𝓝 (χ anchor), (if 0 < ρ (χ.symm z) then (1 : ℝ) else -1) = σ := by
    have hlim : Tendsto (fun z => ρ (χ.symm z)) (𝓝 (χ anchor)) (𝓝 (ρ anchor)) := by
      simpa only [Function.comp_def, hχ] using (hρ.comp hinv).tendsto
    rcases lt_or_gt_of_ne hne with hn | hp
    · filter_upwards [hlim.eventually (Iio_mem_nhds hn)] with z hz
      have hz' : ρ (χ.symm z) < 0 := hz
      simp only [σ, ite_eq_right (not_lt_of_ge hz'.le), ite_eq_right (not_lt_of_ge hn.le)]
    · filter_upwards [hlim.eventually (Ioi_mem_nhds hp)] with z hz
      have hz' : 0 < ρ (χ.symm z) := hz
      simp only [σ, ite_eq_left hz', ite_eq_left hp]
  obtain ⟨R,hR,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hs)
  refine ⟨R,σ,hR,hball.trans inter_subset_left,hσ,?_⟩
  intro L H z P gL FL hdet hz
  have hzχ : z ∈ χ.target := (hball hz).1.1
  let q := χ.symm z
  have hq : q ∈ (chartAt (Model 4) anchor).source := by
    simpa only [q, χ, extChartAt_source] using χ.map_target hzχ
  have hb : q ∈ t.baseSet := by simpa only [t,TangentBundle.trivializationAt_baseSet] using hq
  let e := (t.continuousLinearEquivAt ℝ q hb).symm
  have hdir (i : Fin 4) : e (axis i) = dir q i :=
    congrFun (t.symm_continuousLinearEquivAt_eq (R := ℝ) hb) _
  have he (i : Fin 4) : e (axis i) = chartFrame anchor z i := by
    rw [hdir]
    have ht := TangentBundle.symmL_trivializationAt (I := 𝓡 4) hq
    rw [(𝓡 4).range_eq_univ, mfderivWithin_univ] at ht
    change t.symmL ℝ q (axis i) = _
    rw [ht]
    change mfderiv (𝓡 4) (𝓡 4) χ.symm (χ q) (axis i) = chartFrame anchor z i
    rw [χ.right_inv hzχ]
    simp only [chartFrame,axis,EuclideanSpace.basisFun_apply,χ]
    rfl
  let _ : ∀ q : Base, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  let _ : ∀ q : Base, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  let _ : ∀ q : Base, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  let _ : ∀ q : Base, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  let _ : ∀ q : Base, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : Base, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : Base, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : Base, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : Base, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let g := S.metricData.metric
  let f := T.continuousLinearMapAt ℝ q
  let v := fun i => e (axis i)
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v j)).ofLp i
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v i) (v j)
  have hAg : A = gram z := by
    funext i j
    change g.tensor q (e (axis i)) (e (axis j)) = _
    rw [he,he]; rfl
  have hA : A.PosDef := by
    rw [hAg]
    exact ChartLeviCivita.chartMetric_posDef g anchor z hzχ
  have hsign : (if 0 < ASDGeometry.orientationForm G q v then (1:ℝ) else -1) = σ := by
    have hvdir : v = dir q := funext hdir
    rw [hvdir]
    exact (hball hz).2
  have hOrient : ASDGeometry.volumeCoefficient G g q * M.det = σ * Real.sqrt A.det := by
    rw [← hsign]
    exact physical_volume_coefficient_in_actual_axes G g q e hA
      (native_ambient_inclusion_orientation_ne_zero G q)
  let e' := L.trans e
  let v' := fun i => e' (axis i)
  let M' : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => (ASDGeometry.tangentCoordinates G q (v' j)).ofLp i
  let A' : Matrix (Fin 4) (Fin 4) ℝ := fun i j => g.tensor q (v' i) (v' j)
  have hv (i : Fin 4) : v' i = ∑ a : Fin 4, P a i • v a := by
    calc
      v' i = e (L (axis i)) := rfl
      _ = e (∑ a : Fin 4, P a i • axis a) :=
        congrArg e (coordinate_sum (L (axis i))).symm
      _ = _ := by simp only [map_sum, map_smul, v]
  have hM : M' = M * P := by
    funext i j
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (ASDGeometry.tangentCoordinates G q (v' j)) = _
    rw [hv j, Matrix.mul_apply]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm (P a j) (M i a)
  have hGram : A' = Pᵀ * (A * P) := by
    funext i j
    change g.tensor q (v' i) (v' j) = _
    rw [hv i, hv j]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, A]
    first
    | apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
      done
    | rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
  have hA' : A' = gL := by rw [hGram, hAg]
  have hP : P.det ≠ 0 := fun heq => by rw [heq, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hPos : A'.PosDef := by
    rw [hGram]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
      (hA.conjTranspose_mul_mul_same (B := P) (Matrix.mulVec_injective_of_det_ne_zero hP))
  have hV : 0 < ASDGeometry.volumeCoefficient G g q * M'.det := by
    rw [hM, Matrix.det_mul, ← mul_assoc, hOrient, mul_right_comm]
    exact mul_pos hdet (Real.sqrt_pos.mpr hA.det_pos)
  have hp := physical_volume_coefficient_in_actual_axes G g q e' hPos
    (native_ambient_inclusion_orientation_ne_zero G q)
  have hh : ASDGeometry.volumeCoefficient G g q * M'.det = 1 * Real.sqrt A'.det := by
    change ASDGeometry.volumeCoefficient G g q * M'.det =
      (if 0 < ASDGeometry.orientationForm G q v' then (1:ℝ) else -1) * Real.sqrt A'.det at hp
    split_ifs at hp
    · exact hp
    · linarith [Real.sqrt_nonneg A'.det]
  let a := fun i => v' (ASDGeometry.pairFirst i)
  let b := fun i => v' (ASDGeometry.pairSecond i)
  have hslot (B : ASDClosedGraph.TwoForm S.bundle) (i j : Fin 4) :
      FL B i j = f (B q ![v' i,v' j]) := by
    symm
    change f ((B q).toContinuousMultilinearMap ![v' i,v' j]) = _
    rw [hv i, hv j, bilinear_slots _ v (fun a => P a i) (fun a => P a j), map_sum]
    unfold FL
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_smul]
    unfold v
    rw [he a, he b]; rfl
  intro l
  have ht := hodge_in_physical_axes G g q e' (H q) hPos 1 hh l
  change ASDGeometry.hodgeAt G g q (H q) ![a l,b l] = (1 : ℝ) •
    ∑ k : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A' l k •
      H q ![a k,b k] at ht
  rw [one_smul] at ht
  unfold positiveProjectedPair nativePairRead
  simp only [hslot,← hA']
  change (1 / 2 : ℝ) • (f (H q ![a l,b l]) + _) =
    f ((1 / 2 : ℝ) • (H q ![a l,b l] + ASDGeometry.hodgeAt G g q (H q) ![a l,b l]))
  rw [ht]
  simp only [map_smul,map_add,map_sum,a,b]
  rfl

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryOrientationReadsEveryPositivePhysicalProjection
