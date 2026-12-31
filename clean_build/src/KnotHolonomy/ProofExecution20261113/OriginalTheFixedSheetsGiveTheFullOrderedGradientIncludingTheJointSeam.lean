import KnotHolonomy.ProofExecution20261113.OriginalACompactPhysicalTestBankHasOneSmoothFiniteInverseSheetFormula
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Matrix
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise BigOperators
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.ProofExecution20261113
open OriginalBoundaryInteriorSignedTraceAtomHasItsActualSmoothPhysicalGradient
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000000
set_option maxRecDepth 75000
set_option synthInstance.maxHeartbeats 2200000
set_option synthInstance.maxSize 4500
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open B2900ActualCommonArcPhysicalGeometry B2900ActualCommonArcTransport
open B2900ActualCommonArcDoubledMatrixSupport
open OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalSignedNativeTransportDuhamel
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
open OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open private actualNativeSU2_inverse_is_star from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private traceDualOfActualLieRead traceDualOfActualLieRead_reads_exactly
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open OriginalACompactPhysicalTestBankHasOneSmoothFiniteInverseSheetFormula OriginalNativeCompactJointBoundarySlotPrefixTransport OriginalNativeCompactJointBoundaryClock
open private actualPhysicalRowTest actualCutoffProduct_tsupport actualSupportedBank_contDiff
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryInteriorTraceExactGeometricSupportB2885
open private nativeCommonSeamPackedDirection_mem_su2 nativeCommonSeamPackedDirection_contDiffOn
  nativeCommonSeamPackedDirection_reads_original_test actual_native_common_physical_scalar_reads_the_same_seam
  originalSeamCutoffDisks_preserve_support
  from KnotHolonomy.ProofExecution20261113.OriginalBoundaryJointClassHasItsActualSummedCommonArcSeam
open private original_native_joint_row_on_unit_is_continuous_interior_disk
  actualOriginalPairedTrace_affineCollection actualFullNativeJointSignedRow
  actual_integrated_disk_derivative_is_its_full_original_clock
  original_compact_joint_interior_scalar_is_the_sum_of_physical_rows
  original_compact_joint_one_summed_seam_has_the_same_density
  from KnotHolonomy.ProofExecution20261113.OriginalNativeCompactJointBoundarySlotPrefixTransport
set_option maxHeartbeats 550000000
set_option maxRecDepth 120000
set_option synthInstance.maxHeartbeats 4300000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFixedSheetsGiveTheFullOrderedGradientIncludingTheJointSeam

theorem one_fixed_finite_physical_formula_recovers_the_genuine_signed_gradient_for_every_background :
  ∀ {K : Representative} (ν : ℕ), (ν : ℝ) ≠ 0 → ∀ (G : IntrinsicGenerator K)
      (R : ℝ), 0 < R → R < 1 → ContDiff ℝ ∞ G.disk_density.density →
      (∀ z : ℂ, R ≤ ‖z‖ → G.disk_density.density z = 0) →
    let I := Option (Fin G.arity)
    let slot := fun (u : I) => u.getD ⟨0,G.arity_pos⟩
    let bank := fun (A : SmoothConnection K) (u : I) =>
      Option.elim u (nativeCommonSeamPackedDirection ν G A) (nativeOriginalJointSlotPhysicalTraceBank ν G A)
    ∃ (δ : ℝ) (m : I → ℕ)
      (H : ∀ u, Fin (m u) → OpenPartialHomeomorph (ℝ × ℂ) (Complement K))
      (b : ∀ u, Fin (m u) → Complement K → ℝ),
      0 < δ ∧ δ < G.tori.eta ∧ δ ≤ 1/4 ∧
      (∀ (u : I) j, let a := G.tori.q (slot u)
        (H u j).source ⊆ {x : ℝ × ℂ | ‖x.2‖ < 1} ∧
        EqOn (H u j) a (H u j).source ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (H u j).symm (H u j).target ∧
        (∀ p ∈ (H u j).target, a ((H u j).symm p) = p) ∧
        ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (b u j) ∧ HasCompactSupport (b u j) ∧
        tsupport (b u j) ⊆ (H u j).target ∧
        ∀ p ∈ tsupport (b u j), let x := (H u j).symm p
          ‖x.2‖ ≤ R ∧ Option.elim u (|x.1| < δ) (fun _ => x.1 ∈ Ioo (0:ℝ) 1)) ∧
      ∀ A : SmoothConnection K,
      ∃ Y : SmoothConnection K,
        (∀ p k, Y.val p (patchedConeFrame K (ν : ℝ) 1 p k) =
          ∑ u : I, ∑ j, b u j p • bank A u ((H u j).symm p) k) ∧
        ∀ B : SmoothConnection K,
          Integrable (tracePairingDensity ν Y B) (patchedConeMeasure K (ν:ℝ)) ∧
          HasDerivAt (fun s : ℝ => intrinsicValue G (affineLine A B s))
            (∫ p, tracePairingDensity ν Y B p ∂patchedConeMeasure K (ν:ℝ)) 0 := by
  classical
  intro K ν hν G R hR hR1 hρ hρGlobal I slot bank
  let δ : ℝ := min (G.tori.eta/2) (1/8)
  have hδ : 0 < δ := lt_min (by linarith [G.tori.eta_pos]) (by norm_num)
  have hη : δ < G.tori.eta :=
    (min_le_left _ _).trans_lt (by linarith [G.tori.eta_pos])
  have hSmall : δ ≤ 1/4 := (min_le_right _ _).trans (by norm_num)
  have hδUnit : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,by linarith⟩
  obtain ⟨ζ,χ,hζ,hχ,hζSupp,hχSupp,hClock⟩ :=
    original_unit_time_has_an_actual_smooth_sum_and_interior_partition δ hδ hSmall
  have hχUnit : tsupport χ ⊆ Icc (0:ℝ) 1 := fun t ht => by
    have hh := hχSupp ht
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hρSupp := originalSeamCutoffDisks_preserve_support G.disk_density R hρGlobal
  let clock (u : I) : ℝ → ℝ := Option.elim u ζ (fun _ => χ)
  let cutoff (u : I) (x : ℝ × ℂ) := clock u x.1 * G.disk_density.density x.2
  let C := Icc (-1:ℝ) 1 ×ˢ Metric.closedBall (0:ℂ) R
  let S := (Set.univ : Set ℝ) ×ˢ Metric.ball (0:ℂ) 1
  have hc (u : I) : ContDiff ℝ ∞ (cutoff u) := by
    have ht : ContDiff ℝ ∞ (clock u) := by
      cases u with
      | none => exact hζ
      | some i => exact hχ
    exact (ht.comp contDiff_fst).mul (hρ.comp contDiff_snd)
  have hC (u : I) : tsupport (cutoff u) ⊆ C := by
    intro x hx
    have h := actualCutoffProduct_tsupport (clock u) G.disk_density.density hx
    refine ⟨?_,hρSupp h.2⟩
    cases u with
    | none =>
      have ht := hζSupp h.1
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    | some i =>
      have ht := hχUnit h.1
      exact ⟨by linarith [ht.1],ht.2⟩
  have hS (u : I) : tsupport (cutoff u) ⊆ S := by
    intro x hx
    have hz := (hC u hx).2
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    refine ⟨mem_univ _,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact hz.trans_lt hR1
  let tor (u : I) := nativeSlot G.tori (slot u)
  choose m H b hsheet hformula using fun u : I =>
    one_finite_inverse_sheet_formula_with_fixed_smooth_weights_pushes_all_actual_physical_banks
      (tor u) G.disk_density ν hν R hR.le hR1 (cutoff u) (hc u) (hC u)
  refine ⟨δ,m,H,b,hδ,hη,hSmall,?_,?_⟩
  · intro u j
    obtain ⟨hs,he,hi,hr,hb,hk,ht,hw⟩ := hsheet u j
    refine ⟨hs,he,hi,hr,hb,hk,ht,?_⟩
    intro p hp
    let x := (H u j).symm p
    have hx : x ∈ tsupport (cutoff u) := hw p hp
    have hz := (hC u hx).2
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    refine ⟨hz,?_⟩
    have htime : x.1 ∈ tsupport (clock u) :=
      (actualCutoffProduct_tsupport (clock u) G.disk_density.density hx).1
    have hwhere (v : I) (t : ℝ) (h : t ∈ tsupport (clock v)) :
        Option.elim v (|t| < δ) (fun _ => t ∈ Ioo (0:ℝ) 1) := by
      cases v with
      | none => exact abs_lt.mpr (hζSupp h)
      | some i =>
        have h' := hχSupp h
        change t ∈ Ioo (0:ℝ) 1
        exact ⟨by linarith [h'.1],by linarith [h'.2]⟩
    exact hwhere u x.1 htime
  intro A
  have hsmooth (u : I) : ContDiff ℝ ∞ (fun x => cutoff u x • bank A u x) := by
    apply actualSupportedBank_contDiff (cutoff u) (hc u) (bank A u)
      (isOpen_univ.prod Metric.isOpen_ball) (hS u)
    cases u with
    | none => exact nativeCommonSeamPackedDirection_contDiffOn ν hν G A
    | some i => exact nativeOriginalJointSlotPhysicalTraceBank_contDiffOn ν hν G A i
  have hsu (u : I) : ∀ x k, bank A u x k ∈ su2 := by
    cases u with
    | none => exact nativeCommonSeamPackedDirection_mem_su2 ν G A
    | some i => exact nativeOriginalJointSlotPhysicalTraceBank_mem_su2 ν G A i
  choose Y hY htest using fun u : I => hformula u (bank A u) (hsmooth u) (hsu u)
  let Fs := Y none
  let Fi (i : Fin G.arity) := Y (some i)
  let F : SmoothConnection K := affineConnection Fs Fi (fun _ => 1)
  refine ⟨F,?_,?_⟩
  · intro p k
    let v := patchedConeFrame K (ν : ℝ) 1 p k
    have hval : F.val p v = Fs.val p v + ∑ i, (Fi i).val p v := by
      change affineTangentForm (𝓡 3) Fs.val (fun i => (Fi i).val) (fun _ => 1) p v = _
      simp only [affineTangentForm_apply,one_smul]
    calc
      _ = ∑ u : I, (Y u).val p v := by
        rw [Fintype.sum_option]
        exact hval
      _ = _ := Finset.sum_congr rfl (fun u _ => hY u p k)
  let μ := patchedConeMeasure K (ν : ℝ)
  have hPairS (B : SmoothConnection K) :
      Integrable (actualLocalizedSignedSeamRow G A B δ ζ false) volume ∧
      Integrable (tracePairingDensity ν Fs B) μ ∧
      (∫ x, actualLocalizedSignedSeamRow G A B δ ζ false x) =
        ∫ p, tracePairingDensity ν Fs B p ∂μ := by
    let j : Fin G.arity := ⟨0,G.arity_pos⟩
    let q := nativeSlot G.tori j
    let c : ℝ × ℂ → ℝ := fun x => ζ x.1 * G.disk_density.density x.2
    let Bk := fun x => c x • nativeCommonSeamPackedDirection ν G A x
    have hRow0 : (fun x => actualPhysicalRowTest ν B (q.q 0 x) (Bk x)) =
        actualLocalizedSignedSeamRow G A B δ ζ false := by
      funext x
      change actualPhysicalRowTest ν B (q.q 0 x) (c x • nativeCommonSeamPackedDirection ν G A x) = _
      rw [map_smul,smul_eq_mul,nativeCommonSeamPackedDirection_reads_original_test ν hν G A B x]
      unfold actualLocalizedSignedSeamRow
      by_cases hz : ‖x.2‖ ≤ 1
      · rw [dite_eq_left hz]
        by_cases ht : |x.1| < δ
        · have he : nativeJointScalarRead G A B x.2 hz δ x.1 =
              nativeCommonPhysicalScalarDifferential G A x (physicalCoefficient G.tori B j x.2 x.1) :=
            actual_native_common_physical_scalar_reads_the_same_seam G A B x.2 hz δ hδ hη hSmall x.1 ht
          simpa only [Bool.false_eq_true,ite_false,c] using
            congrArg (fun y : ℝ => c x * y) he.symm
        · have hm : x.1 ∉ tsupport ζ := fun hh =>
            ht (abs_lt.mpr (hζSupp hh))
          simp [c,image_eq_zero_of_notMem_tsupport hm]
      · rw [dite_eq_right hz]
        have hNil : G.disk_density.density x.2 = 0 := hρGlobal _ (by
          linarith [lt_of_not_ge hz,hR1])
        simp [c,hNil]
    rw [← hRow0]
    exact htest none B
  have hPairI (i : Fin G.arity) (B : SmoothConnection K) :
      Integrable (actualInteriorClockOriginalOrderedSlotRow G A B i δ χ) volume ∧
      Integrable (tracePairingDensity ν (Fi i) B) μ ∧
      (∫ x, actualInteriorClockOriginalOrderedSlotRow G A B i δ χ x) =
        ∫ p, tracePairingDensity ν (Fi i) B p ∂μ := by
    let q := nativeSlot G.tori i
    let c : ℝ × ℂ → ℝ := fun x => χ x.1 * G.disk_density.density x.2
    let F0 := fun x => c x • nativeOriginalJointSlotPhysicalTraceBank ν G A i x
    have hSource : (fun x => actualPhysicalRowTest ν B (q.q 0 x) (F0 x)) =
        actualInteriorClockOriginalOrderedSlotRow G A B i δ χ := by
      funext x
      change actualPhysicalRowTest ν B (q.q 0 x)
        (c x • nativeOriginalJointSlotPhysicalTraceBank ν G A i x) = _
      rw [map_smul,smul_eq_mul]
      unfold actualInteriorClockOriginalOrderedSlotRow
      by_cases hz : ‖x.2‖ ≤ 1
      · rw [dite_eq_left hz]
        by_cases ht : x.1 ∈ Icc (0 : ℝ) 1
        · rw [ite_eq_left ht]
          exact congrArg (fun d : ℝ => c x * d)
            (nativeOriginalJointSlotPhysicalTraceBank_reads_its_original_ordered_row ν hν G A B i x.2 hz δ x.1 hδUnit ht)
        · rw [ite_eq_right ht]
          have hc0 : χ x.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => ht (hχUnit h))
          simp only [c,hc0,zero_mul]
      · rw [dite_eq_right hz]
        have hρ0 : G.disk_density.density x.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
          have h0 := hρSupp h
          rw [Metric.mem_closedBall,dist_zero_right] at h0
          exact hz (h0.trans hR1.le))
        simp only [c,hρ0,mul_zero,zero_mul]
    rw [← hSource]
    exact htest (some i) B
  intro B
  let fχ : (ℝ × ℂ) → ℝ := fun x => ∑ i : Fin G.arity, actualInteriorClockOriginalOrderedSlotRow G A B i δ χ x
  let fζ := actualLocalizedSignedSeamRow G A B δ ζ false
  let pχ : (Complement K) → ℝ := fun p => ∑ i : Fin G.arity, tracePairingDensity ν (Fi i) B p
  let pζ := tracePairingDensity ν Fs B
  have hfχ : Integrable fχ volume := integrable_finsetSum _ (fun i _ => (hPairI i B).1)
  have hfζ : Integrable fζ volume := (hPairS B).1
  have hpχ : Integrable pχ μ := integrable_finsetSum _ (fun i _ => (hPairI i B).2.1)
  have hpζ : Integrable pζ μ := (hPairS B).2.1
  have hfEqχ := original_compact_joint_interior_scalar_is_the_sum_of_physical_rows G A B δ χ hχUnit
  have hfEqζ := original_compact_joint_one_summed_seam_has_the_same_density G A B δ ζ
  have hPf : tracePairingDensity ν F B = fun p => pχ p + pζ p :=
    funext fun p => (actualOriginalPairedTrace_affineCollection ν Fs B Fi p).trans (add_comm _ _)
  have hInt : Integrable (tracePairingDensity ν F B) μ := hPf.symm ▸ hpχ.add hpζ
  have hχTransfer : (∫ x, fχ x) = ∫ p, pχ p ∂μ := by
    dsimp only [fχ,pχ]
    rw [integral_finsetSum _ (fun i _ => (hPairI i B).1),
      integral_finsetSum _ (fun i _ => (hPairI i B).2.1)]
    exact Finset.sum_congr rfl (fun i _ => (hPairI i B).2.2)
  have hζTransfer : (∫ x, fζ x) = ∫ p, pζ p ∂μ := (hPairS B).2.2
  have hTransfer : (∫ x, fχ x + fζ x) = ∫ p, tracePairingDensity ν F B p ∂μ := by
    rw [integral_add hfχ hfζ, hχTransfer,hζTransfer,hPf, integral_add hpχ hpζ]

  have hTime (z : ℂ) (hz : G.disk_density.density z ≠ 0) :
      IntervalIntegrable (fun t => actualFullNativeJointSignedRow G A B δ (t,z)) volume 0 1 := by
    have hzlt : ‖z‖ < 1 := (lt_of_not_ge (fun hh => hz (hρGlobal z hh))).trans hR1
    have hCont := original_native_joint_row_on_unit_is_continuous_interior_disk G A B z hzlt δ hδUnit
    let H : Fin G.arity → Matrix2 := fun i => (intrinsicHolonomyTuple G A z hzlt.le i : Matrix2)
    let d := fderiv ℝ (nativeJointProfile G).scalar H
    have hc : ContinuousOn (fun t => actualFullNativeJointSignedRow G A B δ (t,z)) (Icc (0:ℝ) 1) := by
      refine (d.continuous.comp_continuousOn hCont).congr ?_
      intro t _
      simp only [actualFullNativeJointSignedRow,dite_eq_left hzlt.le]
      rfl
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hSeam (z : ℂ) (hz : G.disk_density.density z ≠ 0) (t : ℝ) (ht : t ∈ Ioo (-δ) δ) :
      actualFullNativeJointSignedRow G A B δ (t,z) =
        actualFullNativeJointSignedRow G A B δ (t+1,z) := by
    have hz' : ‖z‖ ≤ 1 := (lt_of_not_ge (fun hh => hz (hρGlobal z hh))).le.trans hR1.le
    simpa only [actualFullNativeJointSignedRow,dite_eq_left hz'] using
      (the_original_joint_class_has_its_actual_summed_signed_overlap
        G A B z hz' δ hδ hη hSmall t (abs_lt.mpr ht)).2.2.2.1
  have hFub := actual_signed_clock_product_integral_recovers_disk_weight
    G.disk_density.density (actualFullNativeJointSignedRow G A B δ) δ hδ hSmall ζ χ hζ hχ
    hζSupp hχSupp hClock hTime hSeam (hfEqχ.symm ▸ hfχ) (hfEqζ.symm ▸ hfζ)
  have hFubTransfer : (∫ x : ℝ × ℂ, fχ x + fζ x) =
      ∫ z : ℂ, G.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow G A B δ (t,z)) := by
    calc
      _ = ∫ x : ℝ × ℂ, (G.disk_density.density x.2 * actualFullNativeJointSignedRow G A B δ x) * χ x.1 +
          (G.disk_density.density x.2 * actualFullNativeJointSignedRow G A B δ x) * ζ x.1 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x =>
          congrArg₂ (· + ·) (congrFun hfEqχ x).symm (congrFun hfEqζ x).symm)
      _ = _ := hFub
  have hRate := actual_integrated_disk_derivative_is_its_full_original_clock
    G A B R hR1 hρGlobal δ hδ hη hSmall
  have hSameCoefficient :
      (∫ z : ℂ, G.disk_density.density z * (∫ t in (0:ℝ)..1,
        actualFullNativeJointSignedRow G A B δ (t,z))) =
        ∫ p, tracePairingDensity ν F B p ∂μ :=
    hFubTransfer.symm.trans hTransfer
  exact ⟨hInt,hSameCoefficient ▸ hRate⟩

end KnotHolonomy.ProofExecution20261113.OriginalTheFixedSheetsGiveTheFullOrderedGradientIncludingTheJointSeam
