import Pro002V004.OriginalCylinderNativeReturnBasis
import Pro002V004.OriginalCylinderNativeEnergyTools
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic
import Pro002Resume.OriginalEndMapDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame
import KnotHolonomy.ContractRevision20261020.PositiveWeights
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherWeightOperators
import KnotHolonomy.ProofExecution20261113.OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain
import Mathlib.Topology.Algebra.InfiniteSum.Module
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import Pro002V004.OriginalActualCutoffLocalSlot


/- Original source unit: Pro002V004.OriginalEndGivenAllRankFrames -/
section
noncomputable section
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators ENNReal InnerProductSpace
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open Pro002Resume.OriginalEndSmoothMap
open Pro002V004.OriginalEndSameFrameL2Reads
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes true

namespace Pro002V004.OriginalEndGivenAllRankFrames
universe u

/-- The actual finite isometry's reverse columns are Borel whenever its
forward columns are Borel. This is a pointwise finite orthonormal expansion. -/
theorem same_finite_isometric_columns_have_their_Borel_inverse
    {P E F : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (R : P → E ≃ₗᵢ[ℝ] F) (hR : ∀ v, Measurable (fun q => R q v))
    (y : F) : Measurable (fun q => (R q).symm y) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hInner (q : P) (i : Fin (Module.finrank ℝ E)) :
      inner ℝ (b i) ((R q).symm y) = inner ℝ (R q (b i)) y := by
    have h := (R q).inner_map_map (b i) ((R q).symm y)
    simpa only [(R q).apply_symm_apply] using h.symm
  have hExpansion (q : P) : (R q).symm y =
      ∑ i, inner ℝ (R q (b i)) y • b i := by
    simpa only [OrthonormalBasis.repr_apply_apply,hInner] using
      (b.sum_repr ((R q).symm y)).symm
  have hCoefficient (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun q => inner ℝ (R q (b i)) y) :=
    (show Continuous (fun z : F × F => inner ℝ z.1 z.2) from continuous_inner).measurable.comp ((hR (b i)).prodMk measurable_const)
  have hSum : Measurable (fun q => ∑ i, inner ℝ (R q (b i)) y • b i) :=
    Finset.univ.measurable_fun_sum (fun i _ => (hCoefficient i).smul measurable_const)
  convert hSum using 1
  funext q
  exact hExpansion q

set_option maxHeartbeats 2000000 in
set_option diagnostics true in
/-- Every tensor rank has the literal original CFC frame on the caller's
same actual end chart, with both Borel directions. The unique literal end
point identifies the chart chosen by the fixed all-rank reader with the
already retained chart; no second geometric end is introduced. -/
theorem same_given_actual_end_chart_has_its_two_way_Borel_tensor_frames
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hGeom : S.GeometryConditions) (hNu : 0 < (nu : ℝ)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let Time := ↥(Ioi (1 : ℝ))
    let B := fun e => KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) e)
    ∀ (endRegion : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (endRegion e)) →
      (∀ e q, q ∈ endRegion e ↔
        ∃ (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉
            Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint S.completion e z hz = q) →
      (∀ (e : Bool) (z : ImmersedCobordism.UnitS3 × ↥Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → readTime e (ASDGeometry.endPoint S.completion e z hz) = z.2.val) →
    ∀ (cyl : ∀ e, B e × Time ≃ₜ ↥(endRegion e)),
      (∀ e p, ((cyl e p).val).val = ASDGeometry.openEndMap (K := K) (d := disk) e
        (p.1.val,⟨p.2.val,lt_trans (show (0 : ℝ) < 1 by norm_num) p.2.property⟩)) →
    ∀ (e : Bool) (anchor : Circle) (r : ℕ),
      let Code := EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension r)
      let EndRead := PiLp 2 (fun _ : Fin r → Fin 4 => SU2HilbertTrace.HilbertSU2)
      let pos := fun t : Time =>
        (⟨t.val,lt_trans (show (0 : ℝ) < 1 by norm_num) t.property⟩ : ↥Completion.PositiveTime)
      let directions := fun p : B e × Time => actualEndMetricFrame S e (p.1.val,pos p.2)
        (actual_boundary_cylinder_is_off_surface S.completion e (p.1,pos p.2)) anchor
      let color := fun q : P =>
        AdjointModelIdentification.modelIdentification.val.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (originalActualAdjointEndCoefficientLinear S.bundle e q)
      ∃ (R : B e × Time → Code ≃ₗᵢ[ℝ] EndRead),
        (∀ (p : B e × Time)
          (a : ContinuousMultilinearMap ℝ (fun _ : Fin r => EuclideanSpace ℝ (Fin 4))
            (ASDAdjoint.Fiber S.bundle (cyl e p).val)),
          R p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
            S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis a) =
              WithLp.toLp 2 (fun alpha => color (cyl e p).val
                (a (fun j => directions p (alpha j))))) ∧
        (∀ v : Code, Measurable (fun p => R p v)) ∧
        (∀ w : EndRead, Measurable (fun p => (R p).symm w)) := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let P := ASDGeometry.Complement S.completion
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro _P Time B endRegion readTime hOpen hRegion hTime cyl hCylinder
    e anchor r Code EndRead pos directions color
  obtain ⟨cyl0,hCylinder0,_hTime0,_hMeasure0,hReads⟩ :=
    actual_source_frames_read_all_same_native_L2_slots_on_the_given_end
      S hFrame hGeom hNu endRegion readTime hOpen hRegion hTime
  have hSame : cyl0 = cyl := by
    funext side
    apply Homeomorph.ext
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact (hCylinder0 side p).trans (hCylinder side p).symm
  subst cyl0
  obtain ⟨R,_read,hR,hBorel,_hRead,_hBound⟩ := hReads e anchor r
  refine ⟨R,?_,hBorel,same_finite_isometric_columns_have_their_Borel_inverse R hBorel⟩
  intro p a
  let T : ASDAdjoint.CovariantTensor S.bundle r :=
    Function.update (fun _ => 0) (cyl e p).val a
  have hT : T (cyl e p).val = a :=
    Function.update_self.{1,u+1}
      (β := fun q : P => ContinuousMultilinearMap ℝ (fun _ : Fin r => Model 4)
        (ASDAdjoint.Fiber S.bundle q)) (cyl e p).val a (fun _ => 0)
  have hRead := hR p T
  have hLeft := congrArg
    (fun b : ContinuousMultilinearMap ℝ (fun _ : Fin r => Model 4)
      (ASDAdjoint.Fiber S.bundle (cyl e p).val) =>
      R p (CFCMetricReadout.originalTensorReadout ASDAdjoint.AdjointModel
        S.metricData.metric (cyl e p).val ASDDomains.coefficientBasis b)) hT
  have hRight := congrArg
    (fun b : ContinuousMultilinearMap ℝ (fun _ : Fin r => Model 4)
      (ASDAdjoint.Fiber S.bundle (cyl e p).val) =>
      (WithLp.toLp 2 (fun alpha => color (cyl e p).val
        (b (fun j => directions p (alpha j)))) : EndRead)) hT
  exact hLeft.symm.trans (hRead.trans hRight)

end Pro002V004.OriginalEndGivenAllRankFrames
end

end -- isolated helper unit

/- Original source unit: Pro002V004.OriginalEndAuxiliaryCutoffRows -/
section
noncomputable section
open Set Function Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalEndAuxiliaryCutoffRows

/-- Smoothness makes the derivative zero also at the endpoint of the
retained closed plateau. The derivative identity is proved from the actual
function, including t = 2. -/
theorem same_smooth_closed_tail_plateau_has_zero_derivative
    (rho : ℝ → ℝ) (hSmooth : ContDiff ℝ ∞ rho)
    (hOne : ∀ t, 2 ≤ t → rho t = 1) :
    ∀ t, 2 ≤ t → deriv rho t = 0 := by
  have hClosed : IsClosed {t : ℝ | deriv rho t = 0} :=
    isClosed_eq (hSmooth.continuous_deriv (by simp)) continuous_const
  have hOpen : Ioi (2 : ℝ) ⊆ {t : ℝ | deriv rho t = 0} := by
    intro t ht
    have hGerm : rho =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact hOne s hs.le
    change deriv rho t = 0
    rw [hGerm.deriv_eq,deriv_const]
  have hAll : closure (Ioi (2 : ℝ)) ⊆ {t : ℝ | deriv rho t = 0} :=
    closure_minimal hOpen hClosed
  intro t ht
  exact hAll (by simpa only [closure_Ioi,Set.mem_Ici] using ht)

/-- One fixed genuine scalar cutoff supplies every value and derivative
identity used by both physical end returns. Its closed tail includes the
whole support of the original retained end cutoffs. -/
theorem one_original_auxiliary_cutoff_supplies_both_end_rows :
    ∃ rho : ℝ → ℝ,
      ContDiff ℝ ∞ rho ∧
      tsupport rho ⊆ Ici (3/2 : ℝ) ∧
      (∀ t, t ≤ 3/2 → rho t = 0) ∧
      (∀ t, 2 ≤ t → rho t = 1) ∧
      (∀ t, 2 ≤ t → deriv rho t = 0) ∧
      (∀ t, ‖rho t‖ ≤ 1) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t, ‖deriv rho t‖ ≤ C := by
  obtain ⟨rho,hSmooth,hUnit,hZero,hOne,hSupport,C,hC,hDeriv⟩ :=
    Pro002V004.OriginalCylinderNativeEnergyTools.one_original_end_cutoff_is_one_on_every_retained_tail
  refine ⟨rho,hSmooth,hSupport,hZero,hOne,
    same_smooth_closed_tail_plateau_has_zero_derivative rho hSmooth hOne,?_,C,hC,hDeriv⟩
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (hUnit t).1]
  exact (hUnit t).2

end Pro002V004.OriginalEndAuxiliaryCutoffRows
end

end -- isolated helper unit

/- Original source unit: Pro002V004.OriginalEndStripAllOrderCutoffs -/
section
noncomputable section
open Set Function Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Pro002V004.OriginalEndStripAllOrderCutoffs

/-- The exact original scalar strip family has one bound at every finite
order. Beyond the first two strips it is literally a translate of the one
fixed compact step difference; the two initial strips are retained as
finite exceptions. The cut and the square are the original formulas. -/
theorem same_original_translated_strip_cutoffs_have_uniform_bounds_at_every_order :
    let cut : ℝ → ℝ := fun t => Real.sin ((Real.pi/2)*Real.smoothTransition (t-2))
    let step : ℝ → ℝ := fun t => Real.smoothTransition (2*(t-3/2))
    let b : ℕ → ℝ → ℝ := fun n t => step (t-(n : ℝ)) - step (t-((n+1 : ℕ) : ℝ))
    let c : Fin 2 → ℕ → ℝ → ℝ := fun power n t => cut t^(power.val+1)*b n t
    (∀ power n, ContDiff ℝ ∞ (c power n) ∧ HasCompactSupport (c power n)) ∧
    (∀ power n, 2 ≤ n → c power n = fun t => b 0 (t-(n : ℝ))) ∧
    ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (j : ℕ), j ≤ k → ∀ (power : Fin 2) (n : ℕ) (t : ℝ),
        ‖iteratedDeriv j (c power n) t‖ ≤ C := by
  classical
  intro cut step b c
  have hCutSmooth : ContDiff ℝ ∞ cut :=
    Real.contDiff_sin.comp
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const)))
  have hStepSmooth : ContDiff ℝ ∞ step :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hStepZero (t : ℝ) (ht : t ≤ 3/2) : step t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hStepOne (t : ℝ) (ht : 2 ≤ t) : step t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have hCutOne (t : ℝ) (ht : 3 ≤ t) : cut t = 1 := by
    change Real.sin ((Real.pi/2)*Real.smoothTransition (t-2)) = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith),mul_one,Real.sin_pi_div_two]
  have hBZero (n : ℕ) (t : ℝ) (ht : t ≤ 3/2+(n : ℝ)) : b n t = 0 := by
    change step (t-(n : ℝ)) - step (t-((n+1 : ℕ) : ℝ)) = 0
    rw [hStepZero _ (by linarith),hStepZero _ (by push_cast; linarith),sub_self]
  have hBOne (n : ℕ) (t : ℝ) (ht : 3+(n : ℝ) ≤ t) : b n t = 0 := by
    change step (t-(n : ℝ)) - step (t-((n+1 : ℕ) : ℝ)) = 0
    rw [hStepOne _ (by linarith),hStepOne _ (by push_cast; linarith),sub_self]
  have hBSmooth (n : ℕ) : ContDiff ℝ ∞ (b n) :=
    (hStepSmooth.comp (contDiff_id.sub contDiff_const)).sub
      (hStepSmooth.comp (contDiff_id.sub contDiff_const))
  have hBSupport (n : ℕ) : tsupport (b n) ⊆ Icc (3/2+(n : ℝ)) (3+(n : ℝ)) := by
    apply closure_minimal ?_ isClosed_Icc
    intro t ht
    by_contra hn
    by_cases hl : t ≤ 3/2+(n : ℝ)
    · exact ht (hBZero n t hl)
    · have hr : 3+(n : ℝ) ≤ t := by
        by_contra hr
        exact hn ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩
      exact ht (hBOne n t hr)
  have hBCompact (n : ℕ) : HasCompactSupport (b n) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport (b n)) (hBSupport n)
  have hCSmooth (power : Fin 2) (n : ℕ) : ContDiff ℝ ∞ (c power n) :=
    (hCutSmooth.pow (power.val+1)).mul (hBSmooth n)
  have hCCompact (power : Fin 2) (n : ℕ) : HasCompactSupport (c power n) :=
    (hBCompact n).mul_left
  have hTranslate (n : ℕ) : b n = fun t => b 0 (t-(n : ℝ)) := by
    funext t
    dsimp [b]
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add,sub_zero,sub_sub]
  have hTail (power : Fin 2) (n : ℕ) (hn : 2 ≤ n) :
      c power n = fun t => b 0 (t-(n : ℝ)) := by
    rw [←hTranslate]
    funext t
    change cut t^(power.val+1)*b n t = b n t
    by_cases ht : 3 ≤ t
    · rw [hCutOne t ht,one_pow,one_mul]
    · have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [hBZero n t (by linarith [lt_of_not_ge ht]),mul_zero]
  refine ⟨fun power n => ⟨hCSmooth power n,hCCompact power n⟩,hTail,?_⟩
  intro k
  let Base := Option (Fin 2 × Fin 2)
  let f : Base → ℝ → ℝ := fun idx => match idx with
    | none => b 0
    | some (power,n) => c power n.val
  have hBaseSmooth (idx : Base) : ContDiff ℝ ∞ (f idx) := by
    cases idx with
    | none => exact hBSmooth 0
    | some pair => exact hCSmooth pair.1 pair.2.val
  have hBaseCompact (idx : Base) : HasCompactSupport (f idx) := by
    cases idx with
    | none => exact hBCompact 0
    | some pair => exact hCCompact pair.1 pair.2.val
  choose bound hBoundNonneg hBound using fun idx : Base =>
    (hBaseCompact idx).exists_bound_iteratedFDeriv (hBaseSmooth idx) k
  have hTotal : 0 ≤ ∑ idx : Base, bound idx :=
    Finset.sum_nonneg (fun idx _ => hBoundNonneg idx)
  refine ⟨(∑ idx : Base, bound idx)+1,by linarith,?_⟩
  have hBase (idx : Base) (j : ℕ) (hj : j ≤ k) (t : ℝ) :
      ‖iteratedDeriv j (f idx) t‖ ≤ (∑ idx : Base, bound idx)+1 := by
    have h := hBound idx j hj t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
    have hb : bound idx ≤ ∑ idx : Base, bound idx :=
      Finset.single_le_sum (fun z _ => hBoundNonneg z) (Finset.mem_univ idx)
    linarith
  intro j hj power n t
  by_cases hn : 2 ≤ n
  · rw [hTail power n hn,iteratedDeriv_comp_sub_const]
    exact hBase none j hj (t-(n : ℝ))
  · exact hBase (some (power,⟨n,by omega⟩)) j hj t

end Pro002V004.OriginalEndStripAllOrderCutoffs
end

end -- isolated helper unit

/- Original source unit: Pro002V004.OriginalEndActualLogWeight -/
section
noncomputable section
open Set Function Filter Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open Pro002Resume.OriginalEndSmoothMap
open Pro002Resume.OriginalEndMapDerivative
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Pro002V004.OriginalEndActualLogWeight
open scoped Classical
universe u

/-- The prescribed regular weight has exactly its prescribed time drift
on the actual original end frame. The proof differentiates its literal
end value through the original smooth end map. -/
theorem same_original_regular_weight_has_its_literal_actual_end_frame_drift
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (isR : Bool → Prop)
    (hRegular : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR)
    (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × ↥Completion.PositiveTime)
    (hFar : 1 < p.2.val) (anchor : Circle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let q := actualEndMap S.completion side p
    let kappa := if isR side then -S.delta side else 0
    let frame := actualEndMetricFrame S side (p.1.val,p.2)
      (actual_boundary_cylinder_is_off_surface S.completion side p) anchor
    ∀ i : Fin 4,
      ((S.weight q)⁻¹ • (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q :
        TangentSpace (𝓡 4) q →L[ℝ] ℝ)) (frame i) =
        if i = 0 then kappa else 0 := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro q kappa frame
  let B := KnotHolonomy.Family.KnotComplement.Complement
    (ASDGeometry.endKnot (K := K) side)
  let point : B × ↥Completion.PositiveTime → ASDGeometry.Complement S.completion :=
    actualEndMap S.completion side
  let time : B × ↥Completion.PositiveTime → ℝ := fun z => z.2.val
  let profile : ℝ → ℝ := fun t => Real.exp (kappa*t)
  have hSmooth : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight := hRegular.1.1
  have hWeight (z : B × ↥Completion.PositiveTime) (hz : 1 < z.2.val) :
      S.weight (point z) = profile (time z) := by
    have h := hRegular.1.2.2.2 side (z.1.val,z.2) hz
      (actual_boundary_cylinder_is_off_surface S.completion side z)
    change S.weight (point z) = if isR side then Real.exp (-S.delta side*z.2.val) else 1 at h
    by_cases hr : isR side
    · simpa only [profile,time,kappa,if_pos hr] using h
    · simpa only [profile,time,kappa,if_neg hr,zero_mul,Real.exp_zero] using h
  have hTimeSmooth : ContMDiff Completion.ambientEndModel 𝓘(ℝ,ℝ) ∞ time :=
    contMDiff_subtype_val.comp contMDiff_snd
  have hTime : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,ℝ) time p :=
    hTimeSmooth.mdifferentiableAt (by simp)
  have hTimeDerivative (v : TangentSpace Completion.ambientEndModel p) :
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) time p :
        TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) v = (v.2 : ℝ) := by
    have hVal : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
        (Subtype.val : ↥Completion.PositiveTime → ℝ) p.2 :=
      (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
        (U := Completion.PositiveTime)).mdifferentiableAt (by simp)
    have h := mfderiv_comp p hVal
      (mdifferentiableAt_snd : MDifferentiableAt Completion.ambientEndModel 𝓘(ℝ,ℝ)
        (Prod.snd : B × ↥Completion.PositiveTime → ↥Completion.PositiveTime) p)
    rw [actual_open_subtype_inclusion_derivative Completion.PositiveTime p.2,mfderiv_snd] at h
    exact congrArg (fun A => A v) h
  have hGerm : S.weight ∘ point =ᶠ[𝓝 p] profile ∘ time := by
    have hNear : ∀ᶠ z in 𝓝 p, 1 < time z :=
      (hTimeSmooth.continuous.continuousAt.eventually (eventually_gt_nhds hFar))
    filter_upwards [hNear] with z hz
    exact hWeight z hz
  have hGermDerivative :
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) (S.weight ∘ point) p :
        TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) =
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) (profile ∘ time) p :
        TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg
      (fun A : TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ => A v)
      (hGerm.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ,ℝ)))
  have hProfile : HasDerivAt profile (Real.exp (kappa*time p)*kappa) (time p) :=
    (hasDerivAt_const_mul kappa).exp
  have hProfileComp :
      (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) (profile ∘ time) p :
        TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (kappa*time p)*kappa)).comp
        (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) time p :
          TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) :=
    (hProfile.hasFDerivAt.hasMFDerivAt.comp p hTime.hasMFDerivAt).mfderiv
  have hChain := mfderiv_comp p (hSmooth.mdifferentiableAt (by simp))
    ((actualEndMap_smooth S.completion side).mdifferentiableAt (by simp))
  have hDirection (v : TangentSpace Completion.ambientEndModel p) :
      (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q : TangentSpace (𝓡 4) q →L[ℝ] ℝ)
          (ASDGeometry.endVector S.completion side (p.1.val,p.2)
            (actual_boundary_cylinder_is_off_surface S.completion side p) v) =
        v.2*(Real.exp (kappa*time p)*kappa) := by
    calc
      _ = (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) (S.weight ∘ point) p :
          TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) v := by
        rw [hChain]
        exact congrArg (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q :
          TangentSpace (𝓡 4) q →L[ℝ] ℝ)
          (actualEndMap_derivative_is_original_endVector S.completion side p v).symm
      _ = (mfderiv Completion.ambientEndModel 𝓘(ℝ,ℝ) (profile ∘ time) p :
          TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ) v :=
        congrArg (fun A => A v) hGermDerivative
      _ = _ := by
        have hEval := congrArg
          (fun A : TangentSpace Completion.ambientEndModel p →L[ℝ] ℝ => A v)
          hProfileComp
        have hAfter := congrArg
          (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (kappa*time p)*kappa))
          (hTimeDerivative v)
        exact hEval.trans hAfter
  have hNormalized (v : TangentSpace Completion.ambientEndModel p) :
      ((S.weight q)⁻¹ • (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q :
        TangentSpace (𝓡 4) q →L[ℝ] ℝ))
        (ASDGeometry.endVector S.completion side (p.1.val,p.2)
          (actual_boundary_cylinder_is_off_surface S.completion side p) v) = kappa*v.2 := by
    have hScale := congrArg (fun t : ℝ => (S.weight q)⁻¹ * t) (hDirection v)
    change
      ((S.weight q)⁻¹ • (mfderiv (𝓡 4) 𝓘(ℝ,ℝ) S.weight q :
        TangentSpace (𝓡 4) q →L[ℝ] ℝ))
        (ASDGeometry.endVector S.completion side (p.1.val,p.2)
          (actual_boundary_cylinder_is_off_surface S.completion side p) v) =
        (S.weight q)⁻¹ * (v.2*(Real.exp (kappa*time p)*kappa)) at hScale
    refine hScale.trans ?_
    rw [hWeight p hFar]
    change (Real.exp (kappa*time p))⁻¹ * (v.2*(Real.exp (kappa*time p)*kappa)) = _
    calc
      _ = ((Real.exp (kappa*time p))⁻¹ * Real.exp (kappa*time p))*(kappa*v.2) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (Real.exp_ne_zero _),one_mul]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [frame,actualEndMetricFrame,Fin.cons_zero,ite_true,mul_one,Prod.snd] using
      hNormalized (0,1)
  · simpa only [frame,actualEndMetricFrame,Fin.cons_succ,Fin.succ_ne_zero,ite_false,mul_zero,Prod.snd] using
      hNormalized (SphereIntegration.patchedConeFrame (ASDGeometry.endKnot (K := K) side)
        (nu : ℝ) anchor (ASDGeometry.endBoundaryPoint S.completion side (p.1.val,p.2)
          (actual_boundary_cylinder_is_off_surface S.completion side p)) j,0)

end Pro002V004.OriginalEndActualLogWeight
end

end -- isolated helper unit

/- Original source unit: Pro002V004.OriginalEndNativeHigherPatchSum -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Pro002V004.OriginalEndNativeHigherPatchSum
universe u

/-- Genuine native returns on translated end strips sum inside the same
original completed Sobolev domain. Their original square partition gives
exactly the retained end cutoff squared on the unchanged solution's zero
slot. The bounded-overlap native closure is the fixed parent theorem. -/
theorem same_countable_native_end_patches_return_the_original_retained_solution
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (k ell : ℕ)
      (old : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 ell)
      (chi : P → ℝ) (theta : ℕ → P → ℝ),
      (∀ q, HasSum (fun n => theta n q ^ 2) (chi q ^ 2)) →
    ∀ (patch : ℕ → Set P), (∀ n, MeasurableSet (patch n)) →
    ∀ (overlap : ℕ),
      (∀ (q : P) (indices : Finset ℕ), (∀ n ∈ indices, q ∈ patch n) →
        indices.card ≤ overlap) →
    ∀ pieces : ℕ → ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
      (∀ (n : ℕ) (j : Fin (k+1)), ∀ᵐ q ∂S.measure, q ∉ patch n →
        (pieces n : ASDDomains.JetSpace S.measure 1 k) j q = 0) →
      (Summable fun n => ‖(pieces n : ASDDomains.JetSpace S.measure 1 k)‖ ^ 2) →
      (∀ n, (fun q => (pieces n : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => theta n q ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q) →
    ∃ high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k,
      ‖(high : ASDDomains.JetSpace S.measure 1 k)‖ ^ 2 ≤ (overlap : ℝ) * ∑' n, ‖(pieces n : ASDDomains.JetSpace S.measure 1 k)‖ ^ 2 ∧
      (fun q => (high : ASDDomains.JetSpace S.measure 1 k) 0 q) =ᵐ[S.measure]
        fun q => chi q ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q := by
  classical
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro P
  letI : MeasurableSpace P := borel P
  intro k ell old chi theta hSquare patch hMeas overlap hOverlap
    pieces hSupport hSummable hZero
  let Z := originalNativeSobolevSubmodule S 1 k
  have hZ : (Z : Set (ASDDomains.JetSpace S.measure 1 k)) =
      ASDDomains.SobolevJetSet S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 k :=
    originalNativeSobolevSubmodule_has_exactly_the_original_carrier S 1 k
  let nativePieces : ℕ → Z := fun n => ⟨(pieces n).val,by
    change (pieces n).val ∈ (Z : Set (ASDDomains.JetSpace S.measure 1 k))
    rw [hZ]
    exact (pieces n).property⟩
  obtain ⟨_hFinite,total,_hSum,hBound,hReads⟩ :=
    OriginalASDLocallyFiniteNativeJetPatchesSumInTheSameClosedDomain.the_actual_bounded_overlap_native_jet_patches_sum_to_the_same_global_completed_tensor
        S hGeom 1 k Z hZ patch hMeas overlap hOverlap nativePieces hSupport hSummable
  let high : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint 1 k := ⟨total.val,by
    have ht : total.val ∈ (Z : Set (ASDDomains.JetSpace S.measure 1 k)) := total.property
    rw [hZ] at ht
    exact ht⟩
  refine ⟨high,hBound,?_⟩
  have hAll : ∀ᵐ q ∂S.measure, ∀ n,
      (pieces n : ASDDomains.JetSpace S.measure 1 k) 0 q =
        theta n q ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q :=
    ae_all_iff.mpr hZero
  filter_upwards [hReads (0 : Fin (k+1)),hAll] with q hRead hAll
  calc
    (high : ASDDomains.JetSpace S.measure 1 k) 0 q =
        ∑' n, (pieces n : ASDDomains.JetSpace S.measure 1 k) 0 q := hRead
    _ = ∑' n, theta n q ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q :=
      tsum_congr hAll
    _ = chi q ^ 2 • (old : ASDDomains.JetSpace S.measure 1 ell) 0 q :=
      ((hSquare q).smul_const ((old : ASDDomains.JetSpace S.measure 1 ell) 0 q)).tsum_eq

end Pro002V004.OriginalEndNativeHigherPatchSum
end

end -- isolated helper unit

/- Original source unit: Pro002V004.OriginalEndCylinderValueRoundtrip -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261113
open Task0606TimeConvolution Task0606GenericRegularity
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndCylinderValueRoundtrip

/-- The original cylinder value determines its weak time derivative and
its original spatial graph output. Thus equality of values is equality
in the same complete three-slot cylinder carrier. -/
theorem same_original_cylinder_value_determines_its_two_graph_slots
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →ₗ.[ℝ] H)
    (Cyl : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hCyl : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ Cyl.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        ∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ T.graph) :
    Function.Injective (fun v : Cyl => v.val.1) := by
  intro u v hValue
  change u.val.1 = v.val.1 at hValue
  have hu := (hCyl u.val).mp u.property
  have hv := (hCyl v.val).mp v.property
  have hTime : u.val.2.1 = v.val.2.1 := by
    have ht := hu.1
    rw [hValue] at ht
    exact weakTime_unique H ht hv.1
  have hSpace : u.val.2.2 = v.val.2.2 := by
    have hs := hu.2
    rw [hValue] at hs
    exact OriginalASDEndHigherGraphAndPhysicalDecay.spatialGraph_output_unique
      H T v.val.1 u.val.2.2 v.val.2.2 hs hv.2
  apply Subtype.ext
  exact Prod.ext hValue (Prod.ext hTime hSpace)

/-- The given bounded temporal multiplier and its given bounded derivative
act on the original cylinder. The exact weak product rule is the pinned
parent theorem, and the spatial row stays in the same T.graph. -/
theorem same_given_temporal_multiplier_has_its_original_cylinder_cutoff
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →ₗ.[ℝ] H)
    (Cyl : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hCyl : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ Cyl.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        ∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ T.graph)
    (sigma shift : ℝ) (Pi : Cyl →L[ℝ] TimeL2 H)
    (hPi : ∀ v, Pi v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1)
    (rho : ℝ → ℝ) (hRho : ContDiff ℝ ∞ rho)
    (W DW : TimeL2 H →L[ℝ] TimeL2 H)
    (hW : ∀ f, (fun t => W f t) =ᵐ[volume] fun t => rho t • f t)
    (hDW : ∀ f, (fun t => DW f t) =ᵐ[volume] fun t => deriv rho t • f t) :
    ∃ C : Cyl →L[ℝ] Cyl,
      (∀ v, (C v).val.1 = W v.val.1) ∧
      (∀ v, (C v).val.2.1 = W v.val.2.1 + DW v.val.1) ∧
      (∀ v, (C v).val.2.2 = W v.val.2.2) ∧
      (∀ v, Pi (C v) = W (Pi v) + sigma • DW v.val.1) := by
  let L := TimeL2 H
  let value : Cyl →L[ℝ] L :=
    (ContinuousLinearMap.fst ℝ L (L × L)).comp Cyl.toSubmodule.subtypeL
  let time : Cyl →L[ℝ] L :=
    (ContinuousLinearMap.fst ℝ L L).comp
      ((ContinuousLinearMap.snd ℝ L (L × L)).comp Cyl.toSubmodule.subtypeL)
  let space : Cyl →L[ℝ] L :=
    (ContinuousLinearMap.snd ℝ L L).comp
      ((ContinuousLinearMap.snd ℝ L (L × L)).comp Cyl.toSubmodule.subtypeL)
  let raw : Cyl →L[ℝ] (L × L × L) :=
    (W.comp value).prod ((W.comp time + DW.comp value).prod (W.comp space))
  have hMem (v : Cyl) : raw v ∈ Cyl.toSubmodule := by
    have hv := (hCyl v.val).mp v.property
    apply (hCyl _).mpr
    constructor
    · apply OriginalASDEndHessianCylinderParametrix.weak_time_cutoff_product
        H rho hRho v.val.1 v.val.2.1 (W v.val.1) (W v.val.2.1 + DW v.val.1)
          hv.1 (hW v.val.1)
      filter_upwards [Lp.coeFn_add (W v.val.2.1) (DW v.val.1),
        hW v.val.2.1,hDW v.val.1] with t ha hw hd
      rw [ha]
      change W v.val.2.1 t + DW v.val.1 t = _
      rw [hw,hd]
    · filter_upwards [hv.2,hW v.val.1,hW v.val.2.2] with t ht h0 h2
      change (W v.val.1 t,W v.val.2.2 t) ∈ T.graph
      rw [h0,h2]
      exact T.graph.smul_mem (rho t) ht
  let C : Cyl →L[ℝ] Cyl := raw.codRestrict Cyl.toSubmodule hMem
  refine ⟨C,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro v
  rw [hPi,hPi]
  change sigma • (W v.val.2.1 + DW v.val.1) + W v.val.2.2 + shift • W v.val.1 =
    W (sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1) + sigma • DW v.val.1
  rw [map_add,map_add,map_smul,map_smul,smul_add]
  abel

/-- The actual native entrance-return value identity already fixes the
whole cylinder roundtrip as the square of the same temporal cutoff. No
additional native first-jet identity for the return is required. -/
theorem same_native_value_roundtrip_is_the_square_of_the_original_cylinder_cutoff
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →ₗ.[ℝ] H)
    (Cyl : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hCyl : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ Cyl.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        ∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ T.graph)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (I : X →L[ℝ] Cyl) (R : Cyl →L[ℝ] X)
    (W : TimeL2 H →L[ℝ] TimeL2 H) (C : Cyl →L[ℝ] Cyl)
    (hC : ∀ v, (C v).val.1 = W v.val.1)
    (hValue : ∀ v, (I (R v)).val.1 = W (W v.val.1)) :
    I.comp R = C.comp C := by
  apply ContinuousLinearMap.ext
  intro v
  apply same_original_cylinder_value_determines_its_two_graph_slots H T Cyl hCyl
  change (I (R v)).val.1 = (C (C v)).val.1
  rw [hValue,hC,hC]

/-- The right reference row follows from the actual native entrance row,
the same native source value roundtrip and the literal target roundtrip.
The retained target cutoff absorbs rho and kills its derivative on both
copies of the cylinder cutoff. -/
theorem same_native_value_roundtrip_supplies_the_retained_right_reference_row
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T0 : H →ₗ.[ℝ] H)
    (Cyl : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hCyl : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ Cyl.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        ∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ T0.graph)
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (PRef : X →L[ℝ] Y) (I : X →L[ℝ] Cyl) (R : Cyl →L[ℝ] X)
    (T : Y →L[ℝ] TimeL2 H) (N : TimeL2 H →L[ℝ] Y) (MY : Y →L[ℝ] Y)
    (sigma shift : ℝ) (Pi : Cyl →L[ℝ] TimeL2 H)
    (hPi : ∀ v, Pi v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1)
    (rho : ℝ → ℝ) (hRho : ContDiff ℝ ∞ rho)
    (W DW : TimeL2 H →L[ℝ] TimeL2 H)
    (hW : ∀ f, (fun t => W f t) =ᵐ[volume] fun t => rho t • f t)
    (hDW : ∀ f, (fun t => DW f t) =ᵐ[volume] fun t => deriv rho t • f t)
    (nativeValue : X →L[ℝ] TimeL2 H)
    (hEntrance : ∀ x, Pi (I x) = W (T (PRef x)) + sigma • DW (nativeValue x))
    (hValue : ∀ v, (I (R v)).val.1 = W (W v.val.1))
    (hTargetRoundtrip : MY.comp (N.comp T) = MY)
    (hAbsorb : MY.comp (N.comp W) = MY.comp N)
    (hZero : MY.comp (N.comp DW) = 0) :
    MY.comp (PRef.comp R) = (MY.comp N).comp Pi := by
  obtain ⟨C,hCValue,_hCTime,_hCSpace,hCPi⟩ :=
    same_given_temporal_multiplier_has_its_original_cylinder_cutoff
      H T0 Cyl hCyl sigma shift Pi hPi rho hRho W DW hW hDW
  have hIR := same_native_value_roundtrip_is_the_square_of_the_original_cylinder_cutoff
    H T0 Cyl hCyl I R W C hCValue hValue
  have hAbsorbAt (f : TimeL2 H) : MY (N (W f)) = MY (N f) :=
    congrArg (fun g => g f) hAbsorb
  have hZeroAt (f : TimeL2 H) : MY (N (DW f)) = 0 :=
    congrArg (fun g => g f) hZero
  have hTargetAt (y : Y) : MY (N (T y)) = MY y :=
    congrArg (fun g => g y) hTargetRoundtrip
  have hProjectedCutoff (v : Cyl) : MY (N (Pi (C v))) = MY (N (Pi v)) := by
    rw [hCPi,map_add,map_smul,map_add,map_smul,
      hAbsorbAt,hZeroAt,smul_zero,add_zero]
  have hProjectedEntrance (x : X) : MY (N (Pi (I x))) = MY (PRef x) := by
    rw [hEntrance,map_add,map_smul,map_add,map_smul,
      hAbsorbAt,hZeroAt,smul_zero,add_zero,hTargetAt]
  apply ContinuousLinearMap.ext
  intro v
  change MY (PRef (R v)) = MY (N (Pi v))
  rw [←hProjectedEntrance]
  have hAt : I (R v) = C (C v) := congrArg (fun g => g v) hIR
  rw [hAt,hProjectedCutoff,hProjectedCutoff]

end Pro002V004.OriginalEndCylinderValueRoundtrip
end

end -- isolated helper unit

/- Original source unit: Pro002V004.OriginalEndCylinderLocalSlot -/
section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open KnotHolonomy.ProofExecution20261021
open Task0606TimeConvolution Task0606GenericRegularity
open Pro002V004.OriginalEndCylinderValueRoundtrip
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

namespace Pro002V004.OriginalEndCylinderLocalSlot

/-- All retained physical rows use the same native return, the same
literal end cylinder and the same supplied sharp commutator. The right
row follows from cylinder graph uniqueness and the native value
roundtrip, so no replacement first-jet carrier or extra return equation
is assumed. -/
theorem same_original_cylinder_and_native_values_supply_the_actual_end_local_slot
    {P F X : Type*} [MeasurableSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (mu : Measure P) (value PRef : X →L[ℝ] Lp F 2 mu)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T0 : H →ₗ.[ℝ] H)
    (Cyl : ClosedSubmodule ℝ (TimeL2 H × TimeL2 H × TimeL2 H))
    (hCyl : ∀ v : TimeL2 H × TimeL2 H × TimeL2 H, v ∈ Cyl.toSubmodule ↔
      WeakTimeDerivative H v.1 v.2.1 ∧
        ∀ᵐ t : ℝ ∂volume, (v.1 t,v.2.2 t) ∈ T0.graph)
    (I : X →L[ℝ] Cyl) (R : Cyl →L[ℝ] X)
    (T : Lp F 2 mu →L[ℝ] TimeL2 H) (N : TimeL2 H →L[ℝ] Lp F 2 mu)
    (sigma shift : ℝ) (Pi : Cyl →L[ℝ] TimeL2 H)
    (hPi : ∀ v, Pi v = sigma • v.val.2.1 + v.val.2.2 + shift • v.val.1)
    (rho : ℝ → ℝ) (hRho : ContDiff ℝ ∞ rho)
    (W DW : TimeL2 H →L[ℝ] TimeL2 H)
    (hW : ∀ f, (fun t => W f t) =ᵐ[volume] fun t => rho t • f t)
    (hDW : ∀ f, (fun t => DW f t) =ᵐ[volume] fun t => deriv rho t • f t)
    (nativeValue : X →L[ℝ] TimeL2 H)
    (hEntrance : ∀ x, Pi (I x) = W (T (PRef x)) + sigma • DW (nativeValue x))
    (hValue : ∀ v, (I (R v)).val.1 = W (W v.val.1))
    (chi : P → ℝ) (K : Set P)
    (M : X →L[ℝ] X) (MY : Lp F 2 mu →L[ℝ] Lp F 2 mu)
    (D : Lp F 2 mu →L[ℝ] Lp F 2 mu) (J : X →L[ℝ] Lp F 2 mu)
    (hM : ∀ x, (fun p => value (M x) p) =ᵐ[mu] fun p => chi p • value x p)
    (hMY : ∀ f, (fun p => MY f p) =ᵐ[mu] fun p => chi p • f p)
    (hRIM : R.comp (I.comp M) = M)
    (hNTMY : N.comp (T.comp MY) = MY)
    (hMYNT : MY.comp (N.comp T) = MY)
    (hComm : PRef.comp M = MY.comp PRef + D.comp J)
    (hEntranceAbsorb : ∀ x, W (T (PRef (M x))) = T (PRef (M x)))
    (hEntranceZero : ∀ x, DW (nativeValue (M x)) = 0)
    (hReturnAbsorb : MY.comp (N.comp W) = MY.comp N)
    (hReturnZero : MY.comp (N.comp DW) = 0)
    (hJ : IsCompactOperator J)
    (hJRead : ∀ x, (fun p => J x p) =ᵐ[mu] K.indicator (fun p => value x p)) :
    OriginalActualCutoffLocalSlot.LocalRows mu value PRef chi K Pi
      (I.comp M) (M.comp R) (T.comp MY) (MY.comp N)
      (value.comp R) N J (J.comp R) (T.comp D) D := by
  have hProjected := same_native_value_roundtrip_supplies_the_retained_right_reference_row
    H T0 Cyl hCyl PRef I R T N MY sigma shift Pi hPi rho hRho W DW hW hDW
      nativeValue hEntrance hValue hMYNT hReturnAbsorb hReturnZero
  have hProjectedAt (v : Cyl) : MY (PRef (R v)) = MY (N (Pi v)) :=
    congrArg (fun A => A v) hProjected
  have hCommAt (x : X) : PRef (M x) = MY (PRef x) + D (J x) :=
    congrArg (fun A => A x) hComm
  have hLeft : (T.comp MY).comp PRef = Pi.comp (I.comp M) - (T.comp D).comp J := by
    apply ContinuousLinearMap.ext
    intro x
    change T (MY (PRef x)) = Pi (I (M x)) - T (D (J x))
    rw [hEntrance,hEntranceAbsorb,hEntranceZero,smul_zero,add_zero,
      hCommAt,map_add,add_sub_cancel_right]
  have hRight : PRef.comp (M.comp R) = (MY.comp N).comp Pi + D.comp (J.comp R) := by
    apply ContinuousLinearMap.ext
    intro v
    change PRef (M (R v)) = MY (N (Pi v)) + D (J (R v))
    rw [hCommAt,hProjectedAt]
  exact OriginalActualCutoffLocalSlot.actual_return_and_same_cutoff_rows_make_the_local_slot
    mu value PRef chi K M MY (I.comp M) R T N Pi J D hM hMY hRIM hNTMY
      hLeft hRight hJ hJRead

end Pro002V004.OriginalEndCylinderLocalSlot
end

end -- isolated helper unit
