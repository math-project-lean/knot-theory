import KnotHolonomy.ProofExecution20261113.OriginalPerturbationLiftConvergesInItsActualGlobalL2
import KnotHolonomy.ProofExecution20261113.OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndFiberRead
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002JetMeasurabilityAndDensity
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationNativeEndHilbertRead
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace
open OriginalASDDataToCoulombQuotient
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
universe u
open private read_isometry_on_region read_apply_const_measurable_indicator exists_constant_val_model_vector
  from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
open private mem_nativeEndRegion
  from KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

/-- Actual same rank-zero metric coefficient is carried to the original
end Hilbert coefficient by the calibrated original pointwise isometry.
This is the previously checked end Borel bridge, applied to the same actual
end rather than deriving any measurability of the nonlinear time slices. -/
theorem same_uncut_end_cfc_rank_zero_has_its_measurable_native_hilbert_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hF : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (e : Bool) (hU : IsOpen (nativeEndRegion S.completion e)) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let R := nativeEndRegion G e
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0
    let H := SU2HilbertTrace.HilbertSU2
    let I := AdjointModelIdentification.modelIdentification.val
    letI : MeasurableSpace H := borel H
    ∃ (Read : P → Z →L[ℝ] H),
      (∀ q ∈ R, ∀ v : ASDAdjoint.CovariantTensor E 0,
        Read q (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
          ad g q b (v q)) = I (originalActualAdjointEndCoefficient E e q (v q 0))) ∧
      (∀ q ∈ R, Isometry (Read q)) ∧
      (∀ x, Measurable (R.indicator (fun q => Read q x))) := by
  classical
  intro G E J P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  intro R ad g b Z H I
  letI : MeasurableSpace H := borel H
  let kdim := ASDDomains.coefficientDimension
  let Y := EuclideanSpace ℝ (Fin kdim)
  let key (i : Fin kdim) : CovariantSobolev.JetIndex (n := 4) (r := kdim) 0 0 :=
    (Fin.elim0,i)
  let drop : Z →ₗ[ℝ] Y :=
    { toFun := fun z => WithLp.toLp 2 (fun i => z (key i))
      map_add' := by intro a b; ext i; rfl
      map_smul' := by intro r a; ext i; rfl }
  let fib (q : P) := CFCMetricReadout.originalFiberIsometry
    (V := ASDAdjoint.Fiber E) ad q b
  have hDrop (q : P) (a : ContinuousMultilinearMap ℝ
      (fun _ : Fin 0 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)) :
      drop (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q b a) =
        fib q (a 0) := by
    apply PiLp.ext
    intro i
    change CovariantSobolev.metricFiberCoefficient ad b q
      (a (fun j => CovariantSobolev.metricFrame g q ((key i).1 j))) i =
      CovariantSobolev.metricFiberCoefficient ad b q (a 0) i
    congr 2
    exact Subsingleton.elim _ _
  have hSurj (q : P) : Function.Surjective (fib q) := by
    intro y
    let z : Z := WithLp.toLp 2 (fun i => y i.2)
    obtain ⟨x,hx⟩ := exists_constant_val_model_vector E J g z
    let v : ASDAdjoint.CovariantTensor E 0 := fun p =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
        ((trivializationAt ad (ASDAdjoint.Fiber E) p).symmL ℝ p x)
    refine ⟨v q 0,?_⟩
    rw [← hDrop q (v q),hx q]
    apply PiLp.ext
    intro i
    rfl
  let inv (q : P) : Y →L[ℝ] ASDAdjoint.Fiber E q :=
    (LinearEquiv.ofBijective (fib q).toLinearMap ⟨(fib q).injective,hSurj q⟩).symm.toContinuousLinearMap
  have hInv (q : P) (v : ASDAdjoint.Fiber E q) : inv q (fib q v) = v :=
    (LinearEquiv.ofBijective (fib q).toLinearMap ⟨(fib q).injective,hSurj q⟩).symm_apply_apply v
  let Read (q : P) : Z →L[ℝ] H := I.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((originalActualAdjointEndCoefficientLinear E e q).comp ((inv q).comp drop.toContinuousLinearMap))
  have hRead (q : P) (_ : q ∈ R) (v : ASDAdjoint.CovariantTensor E 0) :
      Read q (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q b (v q)) =
        I (originalActualAdjointEndCoefficient E e q (v q 0)) := by
    change I (originalActualAdjointEndCoefficientLinear E e q
      (inv q (drop (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0)
        ad g q b (v q))))) = _
    rw [hDrop,hInv,original_actual_adjoint_end_coefficient_linear_full_value]
  have hRegion (q : P) := mem_nativeEndRegion G e q
  have h fixed := (hF fixed).2.1
  refine ⟨Read,hRead,?_,?_⟩
  · exact read_isometry_on_region E J g e R hRegion Read hRead
  · exact read_apply_const_measurable_indicator E J h g e R hU hRegion Read hRead

open Lean in
run_cmd do
  let env ← getEnv
  let std := #[``Classical.choice, ``Quot.sound, ``propext]
  let decls := env.constants.map₂.toList.map (·.2)
  for ci in decls do
    let axs ← collectAxioms ci.name
    unless (env.getModuleIdxFor? ci.name).isNone && !ci.isUnsafe && !ci.isPartial && !ci.isAxiom &&
        !ci.type.hasSorry && !ci.type.hasMVar &&
        !(ci.value? (allowOpaque := true)).any (fun v => v.hasSorry || v.hasMVar) &&
        axs.all std.contains do
      throwError "Nonstandard B2777 declaration {ci.name}: {axs}"
  unless !(← getOptions).getBool `debug.skipKernelTC false do
    throwError "Real kernel must be enabled for B2777 actual rank-zero native transport"
  let child := ``same_uncut_end_cfc_rank_zero_has_its_measurable_native_hilbert_read
  let some c := env.find? child | throwError "Missing actual native end Hilbert read"
  let some v := c.value? (allowOpaque := true) | throwError "Missing actual native end Hilbert proof"
  for parent in #[``read_isometry_on_region, ``read_apply_const_measurable_indicator, ``exists_constant_val_model_vector] do
    let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceWeakPairMovesToTheSameEndChart
    let origin := (env.getModuleIdxFor? parent).map (fun idx => env.header.moduleNames[idx]!)
    unless origin == some mod && c.isTheorem && v.getUsedConstants.contains parent do
      throwError "Missing actual fixed original rank 0 parent {parent} in {child} (origin {origin})"
    let info ← IO.mkRef (#[] : Array Nat)
    let scan : BaseIO Unit := v.forEach fun e => do
      if e.isApp && e.getAppFn.isConstOf parent then info.modify (·.push e.getAppNumArgs')
    liftM scan
    let counts ← info.get
    let maxArity := counts.foldl max 0
    let n := (counts.filter (· == maxArity)).size
    unless maxArity > 0 && n > 0 do throwError "Missing actual application to exact original parent {parent}"
    logInfo m!"B2777_ACTUAL_FIXED_RANK_ZERO_APPLICATION {parent} origin={mod} argc={maxArity} count={n}"
  logInfo m!"B2777_MODULAR_RECURSIVE_DECLARATIONS {decls.length}"
  logInfo "B2777_MODULAR_EXACT_STD3"

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationNativeEndHilbertRead

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientBochnerBridge
universe u v w

open private memLp_spatial_slices from
  KnotHolonomy.ProofExecution20261113.OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices

private theorem measurable_of_ball_dist {A B : Type*} [MeasurableSpace A]
    [PseudoMetricSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (F : A → B) (h : ∀ b, Measurable (fun x => dist (F x) b)) : Measurable F := by
  have hh : @Measurable A B ‹MeasurableSpace A› (borel B) F := by
    let Balls : Set (Set B) := {s | ∃ b r, s = Metric.ball b r}
    have isBasis : TopologicalSpace.IsTopologicalBasis Balls := by
      apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      · rintro _ ⟨b,r,rfl⟩
        exact Metric.isOpen_ball
      · intro b s hb hs
        obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hs b hb
        exact ⟨Metric.ball b r,⟨b,r,rfl⟩,Metric.mem_ball_self hr,hsub⟩
    rw [isBasis.borel_eq_generateFrom]
    apply measurable_generateFrom
    intro s hs
    obtain ⟨b,r,rfl⟩ := hs
    exact measurableSet_lt (h b) measurable_const
  exact (BorelSpace.measurable_eq (α := B)).symm ▸ hh

theorem square_product_read_has_measurable_spatial_l2_slices
    {A : Type u} {B : Type v} {E : Type w}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace.CountablyGenerated B]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {m : Measure A} {n : Measure B} [SFinite m] [SFinite n]
    {f : A × B → E} (hf : MemLp f 2 (m.prod n)) :
    ∃ g : A → Lp E 2 n, StronglyMeasurable g ∧
      (∀ᵐ t ∂m, (fun y => g t y) =ᵐ[n] fun y => f (t,y)) ∧
      MemLp g 2 m ∧ eLpNorm g 2 m = eLpNorm f 2 (m.prod n) := by
  classical
  let hsm := hf.aestronglyMeasurable
  let f₀ := hsm.mk f
  have hf0 : StronglyMeasurable f₀ := hsm.stronglyMeasurable_mk
  have hfEq : f =ᵐ[m.prod n] f₀ := hsm.ae_eq_mk
  have hf0Lp : MemLp f₀ 2 (m.prod n) := (memLp_congr_ae hfEq).mp hf
  have hf0Local (x : A) : StronglyMeasurable (fun y : B => f₀ (x,y)) :=
    hf0.comp_measurable (measurable_const.prodMk measurable_id)
  have squareFormula (h : B → E) (hh : AEStronglyMeasurable h n) :
      eLpNorm h 2 n = (∫⁻ y, ‖h y‖ₑ ^ (2 : ℕ) ∂n) ^ (1 / 2 : ℝ) := by
    have two : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hh]
    simp only [two, ENNReal.rpow_two]
  let radius := fun x : A => ((∫⁻ y, ‖f₀ (x,y)‖ₑ ^ (2 : ℕ) ∂n) ^ (1/2 : ℝ))
  have hRadius : Measurable radius :=
    (Measurable.lintegral_prod_right'
      (hf0.measurable.enorm.pow_const (2 : ℕ))).pow_const (1/2 : ℝ)
  have hGoodSet : MeasurableSet {x | radius x < ⊤} :=
    measurableSet_lt hRadius measurable_const
  have hSq : Integrable (fun p => ‖f₀ p‖ ^ (2 : ℕ)) (m.prod n) :=
    (memLp_two_iff_integrable_sq_norm hf0Lp.aestronglyMeasurable).mp hf0Lp
  have hGood : ∀ᵐ x ∂m, radius x < ⊤ := by
    filter_upwards [hSq.prod_right_ae] with x hx
    have hX : MemLp (fun y : B => f₀ (x,y)) 2 n :=
      (memLp_two_iff_integrable_sq_norm (hf0Local x).aestronglyMeasurable).mpr hx
    change ((∫⁻ y, ‖f₀ (x,y)‖ₑ ^ (2 : ℕ) ∂n) ^ (1/2 : ℝ)) < ⊤
    rw [← squareFormula _ (hf0Local x).aestronglyMeasurable]
    exact hX.eLpNorm_lt_top
  have hf0LocalLp (x : A) (hx : radius x < ⊤) : MemLp (fun y : B => f₀ (x,y)) 2 n := by
    rw [memLp_iff]
    rw [squareFormula _ (hf0Local x).aestronglyMeasurable]
    exact hx
  let g (x : A) : Lp E 2 n :=
    if hx : radius x < ⊤ then (hf0LocalLp x hx).toLp _ else 0
  have hRep0 : ∀ᵐ x ∂m, (fun y => g x y) =ᵐ[n] fun y => f₀ (x,y) := by
    filter_upwards [hGood] with x hx
    simpa only [g,dite_eq_left hx] using (hf0LocalLp x hx).coeFn_toLp
  have hRep : ∀ᵐ x ∂m, (fun y => g x y) =ᵐ[n] fun y => f (x,y) := by
    filter_upwards [hRep0, Measure.ae_ae_eq_curry_of_prod hfEq.symm] with x hx hx'
    exact hx.trans hx'
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  haveI : SecondCountableTopology (Lp E 2 n) := inferInstance
  letI : MeasurableSpace (Lp E 2 n) := borel _
  letI : BorelSpace (Lp E 2 n) := ⟨rfl⟩
  have hg : StronglyMeasurable g := by
    apply stronglyMeasurable_iff_measurable.mpr
    apply measurable_of_ball_dist
    intro b
    let db := fun x : A =>
      (((∫⁻ y, ‖f₀ (x,y) - b y‖ₑ ^ (2 : ℕ) ∂n) ^ (1/2 : ℝ)) : ℝ≥0∞).toReal
    have hb : StronglyMeasurable (fun y : B => b y) := Lp.stronglyMeasurable b
    have hDb : Measurable db :=
      ((Measurable.lintegral_prod_right'
        ((hf0.measurable.sub (hb.measurable.comp measurable_snd)).enorm.pow_const (2 : ℕ))).pow_const
        (1/2 : ℝ)).ennreal_toReal
    have hI : Measurable (fun x : A => if radius x < ⊤ then db x else dist 0 b) :=
      Measurable.ite hGoodSet hDb measurable_const
    convert hI using 1
    funext x
    by_cases hx : radius x < ⊤
    · let hxLp := hf0LocalLp x hx
      have hbLp := Lp.memLp b
      have hgx : g x = hxLp.toLp _ := by simp only [g,dite_eq_left hx]
      have hed : edist (g x) b =
          ((∫⁻ y, ‖f₀ (x,y) - b y‖ₑ ^ (2 : ℕ) ∂n) ^ (1/2 : ℝ)) := by
        calc
          _ = edist (hxLp.toLp _) (hbLp.toLp _) :=
            congrArg₂ edist hgx (Lp.toLp_coeFn b hbLp).symm
          _ = eLpNorm (fun y => f₀ (x,y)-b y) 2 n :=
            Lp.edist_toLp_toLp _ _ hxLp hbLp
          _ = _ := squareFormula _ (hxLp.sub hbLp).aestronglyMeasurable
      simp only [ite_eq_left hx, Lp.dist_edist, hed,db]
    · simp [g,hx]
  obtain ⟨hLp,hNorm⟩ := memLp_spatial_slices hf hg.aestronglyMeasurable hRep
  exact ⟨g,hg,hRep,hLp,hNorm⟩

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientBochnerBridge


noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationLimitSignedNativeRows
universe u

open private oriented_orthonormal_hodge from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

theorem same_temporal_reconstruction_gives_its_actual_signed_cylinder_row
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)) :
    let G := S.completion
    let E := S.bundle
    let I := S.metricData.metric
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    let Kb := ASDGeometry.endKnot (K := K) side
    let b := ASDGeometry.endBoundaryPoint G side p hp
    let cone := patchedConeFrame Kb (ν : ℝ) 1 b
    let eTime := ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)
    let eSpace := fun j : Fin 3 =>
      ASDGeometry.endVector G side p hp
        (mfderiv (𝓡 3) (𝓡 3)
          (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement Kb → UnitS3) b (cone j), 0)
    ∀ (F W : ASDClosedGraph.TwoForm E),
    let plus := ASDClosedGraph.selfDualPart E I F
    (∀ v w : TangentSpace (𝓡 4) q,
      W q ![v,w] = (-2 : ℝ) •
        ((I.tensor q eTime v) • plus q ![eTime,w] -
          (I.tensor q eTime w) • plus q ![eTime,v])) →
    ∀ (j : Fin 3),
      F q ![eTime,eSpace j] +
        (F q ![eSpace (coneHodgeFirst j),eSpace (coneHodgeSecond j)] + W q ![eTime,eSpace j]) = 0 := by
  intro G E I
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q Kb b cone eTime eSpace F W plus hW
  obtain ⟨e,hFrame,hGram,hOrientation⟩ :=
    OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
      S hS side p ht hp
  let axis (i : Fin 4) := e (EuclideanSpace.single i 1)
  have hFrameTime : axis 0 = eTime := hFrame 0
  have hFrameSpatial (j : Fin 3) : axis j.succ = eSpace j := hFrame j.succ
  have hUnit : I.tensor q eTime eTime = 1 := by
    have he := hGram 0 0
    change I.tensor q (axis 0) (axis 0) = _ at he
    rw [hFrameTime] at he
    simpa using he
  intro j
  have hCross : I.tensor q eTime (eSpace j) = 0 := by
    have he := hGram 0 j.succ
    change I.tensor q (axis 0) (axis j.succ) = _ at he
    rw [hFrameTime,hFrameSpatial] at he
    simpa [Fin.succ_ne_zero j,Ne.symm (Fin.succ_ne_zero j)] using he
  have hStar (k : Fin 3) :
      ASDGeometry.hodgeAt G I q (F q) ![axis 0,axis k.succ] =
        F q ![axis (coneHodgeFirst k).succ,axis (coneHodgeSecond k).succ] := by
    fin_cases k
    · exact oriented_orthonormal_hodge E I F q e hGram hOrientation 0
    · exact oriented_orthonormal_hodge E I F q e hGram hOrientation 1
    · exact oriented_orthonormal_hodge E I F q e hGram hOrientation 2
  have hCycle :
      F q ![eTime,eSpace j] +
        F q ![eSpace (coneHodgeFirst j),eSpace (coneHodgeSecond j)] =
          (2 : ℝ) • plus q ![eTime,eSpace j] := by
    have hEval : plus q ![axis 0,axis j.succ] = (1 / 2 : ℝ) •
        (F q ![axis 0,axis j.succ] +
          ASDGeometry.hodgeAt G I q (F q) ![axis 0,axis j.succ]) := rfl
    rw [hStar j,hFrameTime,hFrameSpatial,hFrameSpatial,hFrameSpatial] at hEval
    rw [hEval,smul_smul]
    norm_num
  have hRead := hW eTime (eSpace j)
  rw [hUnit,hCross,one_smul,zero_smul,sub_zero] at hRead
  rw [← add_assoc,hCycle,hRead,← add_smul]
  norm_num

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationLimitSignedNativeRows


noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationUncutGradientMeasure
open Filter MeasureTheory
open scoped ENNReal
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
universe u
open private original_b2238_regions_supply_their_actual_uncut_b2481_reads
  from KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

theorem actual_uncut_gradient_coordinates_preserve_the_same_native_measure
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel P
    ∃ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e)),
      (∀ e, IsOpen (nativeEndRegion G e)) ∧
      (∀ e, ActualUncutEndRead S e (c e)) ∧
      ∀ e, MeasurePreserving
        (fun x : ℝ × EndBase K e => (c e (endTimeCylinder K e x)).val)
        (uncutRealTimeProduct K ν e) (S.measure.restrict (nativeEndRegion G e)) := by
  intro G P
  letI : MeasurableSpace P := borel P
  obtain ⟨hOpen,_,c,hc⟩ := original_b2238_regions_supply_their_actual_uncut_b2481_reads S hGeom
  refine ⟨c,hOpen,hc,?_⟩
  intro e
  obtain ⟨_,ht,hj,hTmap,hJmap⟩ := hc e
  let u (r : ℝ) : ℝ := if 1 < r then r else 2
  have hu : Measurable u :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_id measurable_const
  have huone (r : ℝ) : 1 < u r := by
    by_cases hr : 1 < r
    · simp [u,hr]
    · simp [u,hr]
  let t (r : ℝ) : NativeEndTime := ⟨u r,huone r⟩
  have htMeas : Measurable t := hu.subtype_mk
  have hInvEq (x : ℝ × EndBase K e) : endTimeCylinder K e x = (x.2,t x.1) := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    by_cases hr : 1 < x.1 <;> simp [endTimeCylinder,t,u,hr]
  have hInvM : Measurable (endTimeCylinder K e) := by
    rw [show endTimeCylinder K e = (fun x => (x.2,t x.1)) from funext hInvEq]
    exact measurable_snd.prodMk (htMeas.comp measurable_fst)
  have hInvMP : MeasurePreserving (endTimeCylinder K e)
      (uncutRealTimeProduct K ν e) (nativeEndCylinderVolume K ν e) := by
    refine ⟨hInvM,?_⟩
    rw [← hTmap, Measure.map_map hInvM ht.measurable]
    have hr : (endTimeCylinder K e) ∘ endTimeProduct K e = id := funext fun x =>
      endTimeCylinder_endTimeProduct x
    rw [hr,Measure.map_id]
  have hjMP : MeasurePreserving (fun x : NativeEndCylinder K e => (c e x).val)
      (nativeEndCylinderVolume K ν e) (S.measure.restrict (nativeEndRegion G e)) :=
    ⟨hj.measurable,hJmap⟩
  exact hjMP.comp hInvMP

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationUncutGradientMeasure

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientBochnerBridge
open private memLp_spatial_slices from
  KnotHolonomy.ProofExecution20261113.OriginalASDRawEndSpeedHasItsActualContinuousPhysicalSlices

theorem same_measured_spatial_slice_rows_preserve_their_product_l2_distance
    {A B H : Type*} [MeasurableSpace A] [MeasurableSpace B] [NormedAddCommGroup H]
    {m : Measure A} {n : Measure B} [SFinite n]
    {f g : A × B → H} (hf : MemLp f 2 (m.prod n)) (hg : MemLp g 2 (m.prod n))
    (a b : Lp (Lp H 2 n) 2 m)
    (ha : ∀ᵐ t ∂m, (fun y => a t y) =ᵐ[n] fun y => f (t,y))
    (hb : ∀ᵐ t ∂m, (fun y => b t y) =ᵐ[n] fun y => g (t,y)) :
    ‖a - b‖ₑ = eLpNorm (fun v => f v - g v) 2 (m.prod n) := by
  have h : ∀ᵐ t ∂m, (fun y => (a - b) t y) =ᵐ[n] fun y => f (t,y) - g (t,y) := by
    filter_upwards [Lp.coeFn_sub a b,ha,hb] with t ht ha' hb'
    have ht' : (a - b) t = a t - b t := ht
    rw [ht']
    filter_upwards [Lp.coeFn_sub (a t) (b t),ha',hb'] with y hy hfa hgb
    rw [show (a t-b t) y = a t y-b t y from hy,hfa,hgb]
  rw [Lp.enorm_def]
  exact (memLp_spatial_slices (hf.sub hg) (Lp.aestronglyMeasurable (a-b)) h).2

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientBochnerBridge

open Set Filter MeasureTheory Manifold Bundle
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationSignedTimeContractionRead
open Filter MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace
set_option linter.unusedVariables false
universe u
open scoped MatrixOrder Matrix.Norms.L2Operator
open private measuredTimeContraction contraction_two_slots
  from KnotHolonomy.ProofExecution20261113.OriginalASDRawCurvatureSuppliesItsActualRestrictedTimeContraction

/-- The actual CFC zeroth row of every measured native two-form is read by
the exact original B2507 operator, restricted to the same physical side.
No closed covariant-jet or artificial replacement for the native rank-two form
is required for the rank-zero time contraction. -/
theorem physical_original_signed_time_contraction_has_its_exact_restricted_zero_slot
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let r := ASDDomains.coefficientDimension
    let ad := ASDAdjoint.AdjointModel
    let g := S.metricData.metric
    let b := ASDDomains.coefficientBasis
    let μ := S.measure
    let Z := EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r)
    let W := EuclideanSpace ℝ (Fin 3 × Fin r)
    let T2 := ASDClosedGraph.TwoForm E
    let read : T2 → P → Z := fun F => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1)
      (fun q => (F q).toContinuousMultilinearMap)
    ∀ (U : Set P) (tc : P → Fin 4 → ℝ) (sc : P → Fin 3 → Fin 4 → ℝ),
      (∀ i, Measurable (fun q => tc q i)) → (∀ j k, Measurable (fun q => sc q j k)) →
      (∀ q i, |tc q i| ≤ 1) → (∀ q j k, |sc q j k| ≤ 1) →
      let time := fun q => ∑ i : Fin 4, tc q i • CovariantSobolev.metricFrame g q i
      let space := fun q (j : Fin 3) => ∑ k : Fin 4, sc q j k • CovariantSobolev.metricFrame g q k
      ∃ L : Lp Z 2 μ →L[ℝ] Lp W 2 (μ.restrict U),
        ‖L‖ ≤ (48 : ℝ) * r ∧
        ∀ F (hF : MemLp (read F) 2 μ),
          ∀ᵐ q ∂μ.restrict U, ∀ j : Fin 3, ∀ a : Fin r,
            L (hF.toLp (read F)) q (j,a) = CovariantSobolev.metricFiberCoefficient ad b q
              (F q ![time q,space q j]) a := by
  intro G E P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  intro r ad g b μ Z W T2 read U tc sc htc hsc ht hs time space
  obtain ⟨L,hL,hRead⟩ := measuredTimeContraction μ U r tc sc htc hsc ht hs
  refine ⟨L,hL,?_⟩
  intro F hF
  let z : Lp Z 2 μ := hF.toLp (read F)
  filter_upwards [hRead z,ae_restrict_of_ae (s := U) hF.coeFn_toLp] with q hReadq hPhysq
  intro j a
  let coeffLin : ASDAdjoint.Fiber E q →ₗ[ℝ] ℝ :=
    ∑ l : Fin r, CFC.sqrt (CovariantSobolev.fiberGram ad (V := ASDAdjoint.Fiber E) b q) a l •
      (b.coord l).comp (CovariantSobolev.fiberCoordinates ad (V := ASDAdjoint.Fiber E) q).toLinearMap
  have hCoeff (v : ASDAdjoint.Fiber E q) :
      coeffLin v = CovariantSobolev.metricFiberCoefficient ad b q v a := by
    unfold coeffLin CovariantSobolev.metricFiberCoefficient
    rw [LinearMap.sum_apply]
    rfl
  have hSlot (i k : Fin 4) : z q (![i,k],a) =
      CovariantSobolev.metricFiberCoefficient ad b q
        (F q ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q k]) a := by
    have hi := congrArg (fun w : Z => w (![i,k],a)) hPhysq
    change z q (![i,k],a) = read F q (![i,k],a) at hi
    rw [hi]
    change 1 * CovariantSobolev.metricFiberCoefficient ad b q
      (F q (fun l => CovariantSobolev.metricFrame g q ((![i,k] : Fin 2 → Fin 4) l))) a = _
    rw [one_mul]
    apply congrArg (fun v : Fin 2 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.metricFiberCoefficient ad b q (F q v) a)
    funext l
    fin_cases l <;> rfl
  change L z q (j,a) = _
  calc
    L z q (j,a) = ∑ i : Fin 4, ∑ k : Fin 4, tc q i * sc q j k *
        coeffLin (F q ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q k]) := by
      rw [hReadq j a]
      simp_rw [hSlot, ← hCoeff]
    _ = coeffLin (F q ![time q,space q j]) :=
      (contraction_two_slots (F q).toContinuousMultilinearMap.toMultilinearMap coeffLin
        (CovariantSobolev.metricFrame g q) (tc q) (sc q j)).symm
    _ = _ := hCoeff _

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationSignedTimeContractionRead

noncomputable section
open Set Bundle Manifold
open scoped ContDiff Manifold _root_.Topology
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option linter.style.haveILetI false
set_option debug.skipKernelTC false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationPhysicalCoefficientCLM
open MeasureTheory Filter
open scoped ENNReal BigOperators

theorem exact_finite_native_fibre_read_acts_on_its_restricted_l2
    {P H ι : Type*} [MeasurableSpace P] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    {μ : Measure P} {U : Set P} (hU : MeasurableSet U)
    (read : P → EuclideanSpace ℝ ι →L[ℝ] H)
    (hRd : ∀ q ∈ U, Isometry (read q))
    (hM : ∀ z, Measurable (U.indicator (fun q => read q z))) :
    ∃ L : Lp (EuclideanSpace ℝ ι) 2 (μ.restrict U) →L[ℝ] Lp H 2 (μ.restrict U),
      ∀ f, (fun q => L f q) =ᵐ[μ.restrict U] fun q => read q (f q) := by
  classical
  let Z := EuclideanSpace ℝ ι
  let m := μ.restrict U
  let b (i : ι) : Z := EuclideanSpace.basisFun ι ℝ i
  let proj (i : ι) : Z →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  let vf (i : ι) : P → H := U.indicator (fun q => read q (b i))
  let F (q : P) : Z →L[ℝ] H :=
    ∑ i, (ContinuousLinearMap.smulRightL ℝ Z H (proj i)) (vf i q)
  have hFMeas : AEStronglyMeasurable F m := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ Z H (proj i)).continuous.comp_aestronglyMeasurable
      (hM (b i)).aestronglyMeasurable)
  have hSum (z : Z) : (∑ i, z i • b i) = z := by
    simpa only [b,EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun ι ℝ).sum_repr z)
  have hF (q : P) (z : Z) : F q z = if q ∈ U then read q z else 0 := by
    rw [show F q z = ∑ i, z i • vf i q by
      simp only [F,sum_apply,ContinuousLinearMap.smulRightL_apply_apply,proj];
      rfl]
    by_cases hq : q ∈ U
    · rw [ite_eq_left hq]
      calc
        _ = ∑ i, z i • read q (b i) := by simp [vf,hq]
        _ = read q (∑ i, z i • b i) := by simp only [map_sum,map_smul]
        _ = _ := congrArg (read q) (hSum z)
    · simp [vf,hq]
  have hNorm (q : P) : ‖F q‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [hF,one_mul]
    by_cases hq : q ∈ U
    · rw [ite_eq_left hq]
      have h := (hRd q hq).dist_eq z 0
      simpa only [map_zero,dist_zero_right] using h.le
    · rw [ite_eq_right hq,norm_zero]
      exact norm_nonneg z
  have hLp : MemLp F ∞ m := memLp_top_of_bound hFMeas 1 (ae_of_all _ hNorm)
  let eval : (Z →L[ℝ] H) →L[ℝ] Z →L[ℝ] H := ContinuousLinearMap.id ℝ (Z →L[ℝ] H)
  let L : Lp Z 2 m →L[ℝ] Lp H 2 m := (eval.holderL m ∞ 2 2) (hLp.toLp F)
  refine ⟨L,?_⟩
  intro f
  filter_upwards [eval.coeFn_holder (r := 2) (hLp.toLp F) f, hLp.coeFn_toLp, ae_restrict_mem hU] with q h₁ h₂ hq
  have hs : L f q = F q (f q) := h₁.trans (congrArg (fun T : Z →L[ℝ] H => T (f q)) h₂)
  rw [hs,hF,ite_eq_left hq]

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationPhysicalCoefficientCLM

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationPhysicalUncutGradientTransport
open Filter MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators
open OriginalASDDataToCoulombQuotient
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalPerturbationNativeEndHilbertRead
open OriginalPerturbationPhysicalCoefficientCLM
open OriginalPerturbationSignedTimeContractionRead
universe u

theorem same_actual_end_frames_transport_their_original_physical_mixed_curvature_l2_read
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (hFrame : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (e : Bool) (hOpen : IsOpen (nativeEndRegion S.completion e))
    (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace P := borel P
    let g := S.metricData.metric
    let μ := S.measure
    let U := nativeEndRegion G e
    let X := ℝ × EndBase K e
    let N := uncutRealTimeProduct K ν e
    let z := fun (x : X) => c (endTimeCylinder K e x)
    MeasurePreserving (fun x => (z x).val) N (μ.restrict U) →
    ∀ (frame : ∀ q : U, Fin 4 → TangentSpace (𝓡 4) q.val),
      (∀ i, Continuous (fun q : U => (⟨q.val,frame q i⟩ : TangentBundle (𝓡 4) P))) →
      (∀ (q : U) i, g.tensor q.val (frame q i) (frame q i) ≤ 1) →
      let r := ASDDomains.coefficientDimension
      let ad := ASDAdjoint.AdjointModel
      let b := ASDDomains.coefficientBasis
      let Z := EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r)
      let H := SU2HilbertTrace.HilbertSU2
      let I := AdjointModelIdentification.modelIdentification.val
      let T2 := ASDClosedGraph.TwoForm E
      let read : T2 → P → Z := fun F => CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1)
        (fun q => (F q).toContinuousMultilinearMap)
      ∃ D : Fin 3 → Lp Z 2 μ → Lp H 2 N,
        (∀ j, Continuous (D j)) ∧
        ∀ F (hF : MemLp (read F) 2 μ) j,
          (fun x => D j (hF.toLp (read F)) x) =ᵐ[N] fun x =>
            I (originalActualAdjointEndCoefficientLinear E e (z x).val
              (F (z x).val ![frame (z x) 0,frame (z x) j.succ])) := by
  classical
  intro G E J P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ U X N z hMp frame hCont hUnit r ad b Z H I T2 read
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let Uo : TopologicalSpace.Opens P := ⟨U,hOpen⟩
  obtain ⟨k,hKm,_,_,hKv,_,hKbound⟩ :=
    OriginalASDPhysicalTangentFieldsHaveTheirActualMeasurableMetricCoordinates.the_same_original_physical_tangent_fields_have_their_actual_measurable_metric_coordinates
      S hFrame Uo 4 (fun i q => frame q i) hCont
  let tc (q : P) (i : Fin 4) := k q 0 i
  let sc (q : P) (j : Fin 3) (i : Fin 4) := k q j.succ i
  have hb (q : P) (i j : Fin 4) : |k q i j| ≤ 1 := hKbound hUnit q i j
  obtain ⟨L,_,hLp⟩ :=
    physical_original_signed_time_contraction_has_its_exact_restricted_zero_slot S U tc sc
      (fun i => hKm 0 i) (fun j a => hKm j.succ a) (fun q i => hb q 0 i) (fun q j a => hb q j.succ a)
  obtain ⟨G0,hG0,hI0,hM0⟩ :=
    same_uncut_end_cfc_rank_zero_has_its_measurable_native_hilbert_read S hFrame e hOpen
  obtain ⟨P0,hP0⟩ := exact_finite_native_fibre_read_acts_on_its_restricted_l2 hOpen.measurableSet G0 hI0 hM0
  let W := EuclideanSpace ℝ (Fin 3 × Fin r)
  let C0 := CovariantSobolev.JetValue (n := 4) (r := r) 0 0
  let p (j : Fin 3) : W →L[ℝ] C0 :=
    (show W →ₗ[ℝ] C0 from
      { toFun := fun w => WithLp.toLp 2 (fun idx => w (j,idx.2))
        map_add' := by intro a b; ext idx; rfl
        map_smul' := by intro a w; ext idx; rfl }).toContinuousLinearMap
  let A (j : Fin 3) (f : Lp Z 2 μ) : Lp H 2 (μ.restrict U) :=
    P0 ((p j).compLp (L f))
  let hpull : Lp H 2 (μ.restrict U) →ₗᵢ[ℝ] Lp H 2 N :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun x => (z x).val) hMp
  let D (j : Fin 3) (f : Lp Z 2 μ) : Lp H 2 N := hpull (A j f)
  refine ⟨D,?_,?_⟩
  · intro j
    exact hpull.continuous.comp (P0.continuous.comp
      (((p j).lipschitzWith.continuous_compLp (map_zero (p j))).comp L.continuous))
  intro F hF j
  let f : Lp Z 2 μ := hF.toLp (read F)
  have hPhys : (fun q => A j f q) =ᵐ[μ.restrict U] fun q =>
      if hq : q ∈ U then
        I (originalActualAdjointEndCoefficientLinear E e q
          (F q ![frame ⟨q,hq⟩ 0,frame ⟨q,hq⟩ j.succ]))
      else 0 := by
    filter_upwards [hP0 ((p j).compLp (L f)),ContinuousLinearMap.coeFn_compLp' (p j) (L f),
      hLp F hF, ae_restrict_mem hOpen.measurableSet] with q hEnd hProj hL hq
    rw [dite_eq_left hq]
    have hread := hEnd.trans (congrArg (G0 q) hProj)
    rw [hread]
    let v : ASDAdjoint.CovariantTensor E 0 := fun x =>
      if hx : x ∈ U then
        ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) x)
          (F x ![frame ⟨x,hx⟩ 0,frame ⟨x,hx⟩ j.succ])
      else 0
    have hEq : p j (L f q) =
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 0) ad g q b (v q) := by
      apply PiLp.ext
      intro idx
      have x := hL j idx.2
      change _ = CovariantSobolev.metricFiberCoefficient ad b q (F q ![
        ∑ i : Fin 4, k q 0 i • CovariantSobolev.metricFrame g q i,
        ∑ i : Fin 4, k q j.succ i • CovariantSobolev.metricFrame g q i]) idx.2 at x
      rw [← hKv ⟨q,hq⟩ 0,← hKv ⟨q,hq⟩ j.succ] at x
      change L f q (j,idx.2) = _
      rw [x]
      simp only [CFCMetricReadout.originalTensorReadout_full_value,v,dite_eq_left hq,
        ContinuousMultilinearMap.constOfIsEmpty_apply,PiLp.toLp_apply]
    rw [hEq,hG0 q hq v]
    rw [original_actual_adjoint_end_coefficient_linear_full_value]
    simp only [v,dite_eq_left hq]
    rfl
  have hD := Lp.coeFn_compMeasurePreserving (A j f) hMp
  have hPhysP := hMp.quasiMeasurePreserving.ae_eq_comp hPhys
  filter_upwards [hD,hPhysP] with x hx hxx
  change Lp.compMeasurePreserving (fun x => (z x).val) hMp (A j f) x = _
  rw [hx,hxx,Function.comp_apply,dite_eq_left (z x).property]

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationPhysicalUncutGradientTransport

namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientBochnerBridge

/-- A finite collection of strong product L² limits, on their own
distinct native end measures, has one common increasing subsequence. -/
theorem same_finite_native_limits_have_a_common_measure_subsequence
    {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {H : Type*} [NormedAddCommGroup H]
    (m : ∀ i, Measure (X i))
    (f : ℕ → ∀ i, X i → H) (g : ∀ i, X i → H)
    (h : ∀ i, TendstoInMeasure (m i) (fun n => f n i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, ∀ᵐ x ∂(m i), Tendsto (fun n => f (φ n) i x) atTop (𝓝 (g i x)) := by
  classical
  have hFinite (s : Finset ι) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
        ∀ᵐ x ∂(m i), Tendsto (fun n => f (φ n) i x) atTop (𝓝 (g i x)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,by simp⟩
    | insert j s _ ih =>
      obtain ⟨φ,hφ,hOld⟩ := ih
      obtain ⟨ψ,hψ,hNew⟩ := ((h j).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨φ ∘ ψ, hφ.comp hψ,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hNew
      · exact (hOld i hi).mono fun _ hh => hh.comp hψ.tendsto_atTop
  obtain ⟨φ,hφ,hh⟩ := hFinite Finset.univ
  exact ⟨φ,hφ,fun i => hh i (Finset.mem_univ i)⟩

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientBochnerBridge
namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationNativeGradientMatrices
open scoped Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open OriginalASDDataToCoulombQuotient
universe u
set_option linter.style.haveILetI false in
theorem original_smooth_lift_mixed_row_is_its_actual_normalized_gradient_matrix
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (Pert : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (Pert.family side)) (hGeom : S.GeometryConditions) :
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    ∀ (A : E.NativeConnection) (R : CobordismPerturbations.EndRestrictionOutput S A)
      (Z : ASDClosedGraph.TwoForm E), CobordismPerturbations.LiftRepresents S Pert V A R Z →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ Set.range (Completion.surfaceMap disk)) (j : Fin 3),
        let q := ASDGeometry.endPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let v := patchedConeFrame Kb (ν : ℝ) 1 b j
        let T := ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)
        let Y := ASDGeometry.endVector G side p hp
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b v,0)
        SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E side q (Z q ![T,Y]))) =
          Pert.normalizedGradient ν V side p.2.val (R.connection side p.2 ht) b v := by
  intro G E P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) := fun q => FramedSU2Bundle.normedFiber E q
  letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) := fun q => FramedSU2Bundle.hermitianFiber E q
  letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) := fun q => FramedSU2Bundle.realNormedFiber E q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) := fun q => FramedSU2Bundle.scalarTower E q
  letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional E q
  letI : ∀ q : P, CompleteSpace (E.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace E q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  intro A R Z hLift side p ht hp j q Kb b v T Y
  have hMixed :=
    (OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows.the_original_perturbed_end_self_dual_residual_reads_its_actual_signed_rows
      S Pert V hGeom A R (0 : ASDClosedGraph.TwoForm E) Z hLift side p ht hp).1 j
  have hbase : q.val ∈ (if side then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases side
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  obtain ⟨U,hU⟩ := original_actual_end_framing_is_unitary E side p hp
  let C := Z q ![T,Y]
  let M := Pert.normalizedGradient ν V side p.2.val (R.connection side p.2 ht) b v
  let L := originalActualAdjointEndCoefficientLinear E side q
  let act := OriginalAdjointUnitaryConjugation.adjointConjugation E q U
  have hVal : ASDAdjoint.AdjointFiber.toEnd SU2Model (act C) =
      originalActualEndomorphismCoefficient E side q C := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := U.surjective x
    change U.toLinearEquiv.toEquiv (ASDAdjoint.AdjointFiber.toEnd _ C
      (U.toLinearEquiv.toEquiv.symm (U.toLinearEquiv.toEquiv y))) = _
    rw [Equiv.symm_apply_apply]
    calc
      _ = ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ C y) := hU _
      _ = originalActualEndomorphismCoefficient E side q C (ASDReference.endCoefficient E side q y) := by
        rw [original_actual_endomorphism_coefficient_full_value E side q hbase C,
          original_actual_end_framing_inverse_value E side q hbase y]
      _ = _ := congrArg (fun x => originalActualEndomorphismCoefficient E side q C x) (hU y).symm
  have hEnd : L C = act C := by
    rw [show L C = originalActualAdjointEndCoefficient E side q C from
      original_actual_adjoint_end_coefficient_linear_full_value E side q C]
    unfold originalActualAdjointEndCoefficient
    rw [← hVal]
    exact original_model_adjoint_coefficient_retraction_full_value _
  change SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val (L C)) = M
  rw [AdjointModelIdentification.modelIdentification.property,hEnd]
  ext i k
  let ek : SU2Model := EuclideanSpace.basisFun (Fin 2) ℂ k
  let z : E.Fiber q := U.symm ek
  have hUz : U z = ek := U.apply_symm_apply ek
  have hCoeff : ASDReference.endCoefficient E side q z = ek := (hU z).symm.trans hUz
  have hh := congrArg (fun x : SU2Model => x i) (hMixed z)
  change ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ C z) i =
    ∑ l : Fin 2, M i l * ASDReference.endCoefficient E side q z l at hh
  have hAction : ASDAdjoint.AdjointFiber.toEnd SU2Model (act C) ek =
      ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ C z) := by
    rw [hVal,← hCoeff,original_actual_endomorphism_coefficient_full_value E side q hbase C,
      original_actual_end_framing_inverse_value E side q hbase z]
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (act C) ek i = M i k
  rw [hAction,hh,hCoeff]
  simp [ek,EuclideanSpace.basisFun_apply,PiLp.single_apply]

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationNativeGradientMatrices

open Set Filter MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold ENNReal BigOperators InnerProductSpace
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent
open OriginalASDDataToCoulombQuotient
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 950000
namespace KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientsConvergeOnTheirActualTwoEnds
universe u
set_option linter.unusedVariables false in
def ExpectedWholeB2777 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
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
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let μ := S.measure
  let ad := ASDAdjoint.AdjointModel
  let TForm := ASDClosedGraph.TwoForm E
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ad) 2 0
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap)
  let density := fun F q => ‖read F q‖ ^ 2 / (2 : ℝ)
  let plus := ASDClosedGraph.selfDualPart E g
  let κDensity := ASDClosedGraph.curvatureKappaDensity E g
  let normalConvention : Prop :=
    let D := S.metricData;
    letI := G.surfaceCharts;
    letI := G.surfaceManifold;
    let chartNormalFrame := fun (C : ASDGeometry.AdaptedNormalChart G)
        (p : Completion.Surface disk) (i : Fin 2) =>
      mfderiv 𝓘(ℝ, Model 4) (𝓡 4) C.chart
        (C.chart.symm (Completion.surfaceMap disk p))
        (EuclideanSpace.basisFun (Fin 4) ℝ ⟨i.val + 2, by omega⟩);
    let axisCoordinates := fun x : Model 2 =>
      x 0 • EuclideanSpace.basisFun (Fin 4) ℝ 0 +
        x 1 • EuclideanSpace.basisFun (Fin 4) ℝ 1;
    let quarterTurn := fun v : Model 2 =>
      -(v 1) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 1;
    let normalTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.normalProjection.comp
        ((fderiv ℝ (fun z => C'.chart.symm (C.chart z)) (axisCoordinates x)).comp
          ASDGeometry.normalInclusion);
    let baseTransition := fun (C C' : ASDGeometry.AdaptedNormalChart G) (x : Model 2) =>
      ASDGeometry.baseCoordinates (C'.chart.symm (C.chart (axisCoordinates x)));
    let positiveOrthogonal := fun A : Model 2 →L[ℝ] Model 2 =>
      (∀ v w, inner ℝ (A v) (A w) = inner ℝ v w) ∧
      let e := EuclideanSpace.basisFun (Fin 2) ℝ;
      (A (e 0)) 0 * (A (e 1)) 1 - (A (e 0)) 1 * (A (e 1)) 0 = 1;
    (∀ s : Completion.Surface disk,
      let C := D.normalCharts s;
      ∀ p : Completion.Surface disk, Completion.surfaceMap disk p ∈ C.chart.target →
      ∀ v : Fin 2 → TangentSpace (𝓡 2) p,
        0 < G.surfaceOrientation.topForm p v →
        0 < G.ambientOrientation.topForm (Completion.surfaceMap disk p)
          ![mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 0),
            mfderiv (𝓡 2) (𝓡 4) (Completion.surfaceMap disk) p (v 1),
            chartNormalFrame C p 0, chartNormalFrame C p 1]) ∧
    (∀ s t : Completion.Surface disk, ∀ x : Model 2,
      axisCoordinates x ∈ (D.normalCharts s).chart.source →
      (D.normalCharts s).chart (axisCoordinates x) ∈ (D.normalCharts t).chart.target →
      let A := normalTransition (D.normalCharts s) (D.normalCharts t);
      let b := baseTransition (D.normalCharts s) (D.normalCharts t);
      positiveOrthogonal (A x) ∧ ∀ v w : Model 2,
        (fderiv ℝ A x v) w +
          (D.normalConnections t (b x) (fderiv ℝ b x v)) • quarterTurn (A x w) =
        (D.normalConnections s x v) • A x (quarterTurn w));
  0 < ν → S.GeometryConditions → normalConvention →
  S.BoundaryIsFlat → OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S →
  ∀ (Pert : CobordismPerturbations.Data K)
    (V : ∀ side, CobordismPerturbations.SmoothGradientOutput ν (Pert.family side)),
    ∀ a : CobordismPerturbations.Solution S Pert V,
      let C := OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds.nativeCore G
      let Approx := fun (y : CobordismPerturbations.EquationSpace S)
        (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
        (ac : ℕ → CobordismPerturbations.ConnectionCore S)
        (bc : ℕ → CobordismPerturbations.EquationCore S)
        (U Z : ℕ → TForm)
        (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
          (CobordismPerturbations.coreConnection S (ac n))) =>
        Tendsto pseq atTop (𝓝 (a.val,y)) ∧
        (∀ n, pseq n ∈ CobordismPerturbations.CoreGraph S Pert V) ∧
        ∀ n,
          (pseq n).1.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 1 (S.order-1) (ac n) ∧
          (pseq n).2.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 2 (S.order-2) (bc n) ∧
          ASDClosedGraph.CurvatureRepresents E (CobordismPerturbations.coreConnection S (ac n)) (U n) ∧
          CobordismPerturbations.LiftRepresents S Pert V
            (CobordismPerturbations.coreConnection S (ac n)) (R n) (Z n) ∧
          ∀ q, (bc n).val.val q = (plus (U n + Z n) q).toContinuousMultilinearMap
      let parameter := fun (e : Bool) (x : NativeEndCylinder K e) =>
        ((x.1.val : UnitS3), (⟨x.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) x.2.property⟩ :
          Completion.PositiveTime))
      let m := (volume : Measure ℝ).restrict (Set.Ioi (1 : ℝ))
      let N := fun e : Bool => uncutRealTimeProduct K ν e
      let H := SU2HilbertTrace.HilbertSU2
      let HilbertRows := fun e : Bool => Lp (Lp H 2 (endBaseVolume K ν e)) 2 m
      let represents := fun (e : Bool) (f : ℝ × EndBase K e → H) (u : HilbertRows e) =>
        ∀ᵐ t ∂m, (fun y => u t y) =ᵐ[endBaseVolume K ν e] fun y => f (t,y)
      let rowResult := fun (f : ∀ e : Bool, Fin 3 → ℝ × EndBase K e → H)
          (u : ∀ e : Bool, Fin 3 → HilbertRows e) =>
        ∀ e j, MemLp (f e j) 2 (N e) ∧ represents e (f e j) (u e j) ∧
          ‖u e j‖ₑ = eLpNorm (f e j) 2 (N e)
      ∃ (F W : TForm),
        ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order a.val F ∧
        MemLp (read F) 2 μ ∧ MemLp (read W) 2 μ ∧
        (∀ᵐ q ∂μ, plus W q = -plus F q) ∧
        ∃ (c : ∀ e : Bool, NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion G e))
          (offAxis : ∀ (e : Bool) (x : NativeEndCylinder K e),
            ASDGeometry.openEndMap (d := disk) e (parameter e x) ∉ Set.range (Completion.surfaceMap disk)),
          (∀ e, ActualUncutEndRead S e (c e)) ∧
          (∀ e x, ASDGeometry.endPoint G e (parameter e x) (offAxis e x) = (c e x).val) ∧
          let q := fun (e : Bool) (x : ℝ × EndBase K e) =>
            ASDGeometry.endPoint G e (parameter e (endTimeCylinder K e x)) (offAxis e (endTimeCylinder K e x))
          let base := fun (e : Bool) (x : ℝ × EndBase K e) =>
            ASDGeometry.endBoundaryPoint G e (parameter e (endTimeCylinder K e x))
              (offAxis e (endTimeCylinder K e x))
          let cone := fun (e : Bool) (x : ℝ × EndBase K e) =>
            patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 (base e x)
          let T := fun (e : Bool) (x : ℝ × EndBase K e) =>
            ASDGeometry.endVector G e (parameter e (endTimeCylinder K e x))
              (offAxis e (endTimeCylinder K e x)) (0, ASDGeometry.endTimeSign e)
          let Y := fun (e : Bool) (x : ℝ × EndBase K e) (j : Fin 3) =>
            ASDGeometry.endVector G e (parameter e (endTimeCylinder K e x))
              (offAxis e (endTimeCylinder K e x))
              (mfderiv (𝓡 3) (𝓡 3)
                (Subtype.val : EndBase K e → UnitS3) (base e x) (cone e x j), 0)
          let row := fun (e : Bool) (x : ℝ × EndBase K e) (Z : TForm)
              (v w : TangentSpace (𝓡 4) (q e x)) =>
            AdjointModelIdentification.modelIdentification.val
              (originalActualAdjointEndCoefficientLinear E e (q e x) (Z (q e x) ![v,w]))
          let mixed := fun (Z : TForm) (e : Bool) (j : Fin 3) (x : ℝ × EndBase K e) =>
            row e x Z (T e x) (Y e x j)
          let target := mixed W
          (∀ e, ∀ᵐ x ∂N e, ∀ j : Fin 3,
            mixed F e j x + (row e x F (Y e x (coneHodgeFirst j)) (Y e x (coneHodgeSecond j)) +
              target e j x) = 0) ∧
          ∃ (ξ : ∀ e : Bool, Fin 3 → HilbertRows e),
            rowResult target ξ ∧
            ((∀ (y : CobordismPerturbations.EquationSpace S), y.val = 0 →
              ∀ (pseq : ℕ → S.Configuration × CobordismPerturbations.EquationSpace S)
                (ac : ℕ → CobordismPerturbations.ConnectionCore S)
                (bc : ℕ → CobordismPerturbations.EquationCore S)
                (U Z : ℕ → TForm)
                (R : ∀ n, CobordismPerturbations.EndRestrictionOutput S
                  (CobordismPerturbations.coreConnection S (ac n))),
              Approx y pseq ac bc U Z R →
              let grad := fun (n : ℕ) (e : Bool) (j : Fin 3) (x : ℝ × EndBase K e) =>
                let t := (endTimeCylinder K e x).2
                Pert.normalizedGradient ν V e t.val
                  (R n |>.connection e (parameter e (endTimeCylinder K e x)).2 t.property)
                  (base e x) (cone e x j)
              ∃ (ξn : ℕ → ∀ e : Bool, Fin 3 → HilbertRows e) (φ : ℕ → ℕ),
                StrictMono φ ∧
                (∀ n e j x, SU2HilbertTrace.toMatrix (mixed (Z n) e j x) = grad n e j x) ∧
                (∀ n, rowResult (mixed (Z n)) (ξn n)) ∧
                (∀ e j, Tendsto (fun n => eLpNorm (fun x => mixed (Z n) e j x - target e j x)
                  2 (N e)) atTop (𝓝 0)) ∧
                (∀ e j, Tendsto (fun n => ξn n e j) atTop (𝓝 (ξ e j))) ∧
                (∀ e, ∀ᵐ x ∂N e, ∀ j, Tendsto (fun n => mixed (Z (φ n)) e j x) atTop
                  (𝓝 (target e j x)))) ∧
              (∃ y pseq ac bc U Z R, y.val = 0 ∧
                (a.val,y) ∈ CobordismPerturbations.NonlinearGraph S Pert V ∧ Approx y pseq ac bc U Z R))


open OriginalPerturbationNativeGradientMatrices
open OriginalPerturbationGradientBochnerBridge
open OriginalPerturbationPhysicalUncutGradientTransport
open OriginalPerturbationUncutGradientMeasure
open OriginalPerturbationLimitSignedNativeRows
open private mem_nativeEndRegion
  from KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem the_same_original_perturbation_gradients_converge_on_their_actual_two_ends :
    ExpectedWholeB2777.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => FramedSU2Bundle.scalarTower S.bundle q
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
  intro E J g Aref Dref μ ad TForm VRead read density plus κDensity normalConvention hν hGeom hNormal hFlat
    hFrames Pert V a C Approx parameter m N H HilbertRows represents rowResult
  obtain ⟨F,W,hF,hFm,_hFP,hWM,_hWP,_hCore,hEnd,hCancel,hAny,hExists⟩ :=
    OriginalPerturbationLiftConvergesInItsActualGlobalL2.the_same_original_perturbation_lift_converges_in_its_actual_global_l2
      S hν hGeom hNormal hFlat hFrames Pert V a
  obtain ⟨c,hOpen,hRead,hMap⟩ := actual_uncut_gradient_coordinates_preserve_the_same_native_measure S hGeom
  obtain ⟨_,Ends,timeRead,_,_,_,hOpen',_,hSet,hTime,_⟩ :=
    OriginalASDHasItsActualSignedPhysicalEndCoordinates.the_original_asd_has_its_actual_signed_physical_end_coordinates S
  have hSets : Ends = nativeEndRegion G := by
    funext e
    ext q
    exact (hSet e q).trans (mem_nativeEndRegion G e q).symm
  subst Ends
  obtain ⟨c',_hCyl,_hCylTime,_hCylMap,_hCut,_hBands,_hTail,
    offAxis,ef,hPoint,hFrameAt,hContinuous,hGram,_hOriented⟩ :=
    OriginalASDEndProductHasItsActualContinuousSignedTangentSections.the_same_original_end_product_has_its_actual_continuous_signed_tangent_sections.{u,0}
      S hGeom (nativeEndRegion G) timeRead hOpen' hSet hTime
  have hc (e : Bool) (z : NativeEndCylinder K e) : c e z = c' e z := by
    apply Subtype.ext
    apply Subtype.ext
    exact ((hRead e).1 z).trans (_hCyl e z).symm
  have hPoint' (e : Bool) (z : NativeEndCylinder K e) :
      ASDGeometry.endPoint G e (parameter e z) (offAxis e z) = (c e z).val := by
    rw [hc]
    exact hPoint e z
  refine ⟨F,W,hF,hFm,hWM,hCancel,c,offAxis,hRead,hPoint',?_⟩
  intro q base cone T Y row mixed target
  have hWeak : ∀ e, ∀ᵐ x ∂N e, ∀ j : Fin 3,
    mixed F e j x + (row e x F (Y e x (coneHodgeFirst j)) (Y e x (coneHodgeSecond j)) +
      target e j x) = 0 := by
    intro e
    filter_upwards [] with x
    intro j
    let z := endTimeCylinder K e x
    have hx := same_temporal_reconstruction_gives_its_actual_signed_cylinder_row
      S hGeom e (parameter e z) z.2.property (offAxis e z) F W
      (hEnd e (parameter e z) z.2.property (offAxis e z)) j
    let L := originalActualAdjointEndCoefficientLinear E e (q e x)
    let I := AdjointModelIdentification.modelIdentification.val
    have hs : F (q e x) ![T e x,Y e x j] +
        (F (q e x) ![Y e x (coneHodgeFirst j),Y e x (coneHodgeSecond j)] +
          W (q e x) ![T e x,Y e x j]) = 0 := hx
    have hh := congrArg (fun w => L w) hs
    simp only [map_add,map_zero] at hh
    have hI := congrArg (fun w => I w) hh
    simpa only [map_add,map_zero,mixed,row,target,I,L] using hI
  have hUnit (e : Bool) (v : nativeEndRegion G e) (i : Fin 4) :
      g.tensor v.val (ef e v i) (ef e v i) ≤ 1 := by
    rw [hGram e v i i,ite_eq_left rfl]
  have hTransport (e : Bool) :=
    same_actual_end_frames_transport_their_original_physical_mixed_curvature_l2_read
      S hFrames e (hOpen e) (c e) (hMap e) (ef e) (hContinuous e) (hUnit e)
  choose D hD hDEq using hTransport
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hRowEq (A : TForm) (hA : MemLp (read A) 2 μ) (e : Bool) (j : Fin 3) :
      (fun x => D e j (hA.toLp (read A)) x) =ᵐ[N e] mixed A e j := by
    filter_upwards [hDEq e A hA j] with x hx
    let z := endTimeCylinder K e x
    have hq : q e x = (c e z).val := hPoint' e z
    have hte : HEq (ef e (c e z) 0) (T e x) := by
      rw [hc]
      exact hFrameAt e z 0
    have hye : HEq (ef e (c e z) j.succ) (Y e x j) := by
      rw [hc]
      exact hFrameAt e z j.succ
    have hSubst {p' p : P} (hP : p' = p)
        {T' Y' : TangentSpace (𝓡 4) p'} {Tv Yv : TangentSpace (𝓡 4) p}
        (ht : HEq T' Tv) (hy : HEq Y' Yv) :
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E e p' (A p' ![T',Y'])) =
        AdjointModelIdentification.modelIdentification.val
          (originalActualAdjointEndCoefficientLinear E e p (A p ![Tv,Yv])) := by
      subst p
      rw [eq_of_heq ht,eq_of_heq hy]
    exact hx.trans (hSubst hq.symm hte hye)
  have hRowMem (A : TForm) (hA : MemLp (read A) 2 μ) (e : Bool) (j : Fin 3) :
      MemLp (mixed A e j) 2 (N e) :=
    (memLp_congr_ae (hRowEq A hA e j)).mp (Lp.memLp (D e j (hA.toLp (read A))))
  let make (e : Bool) (f : ℝ × EndBase K e → H) (hf : MemLp f 2 (N e)) :
      ∃ w : HilbertRows e, represents e f w ∧ ‖w‖ₑ = eLpNorm f 2 (N e) := by
    letI : SFinite (endBaseVolume K ν e) := by
      dsimp [endBaseVolume]
      infer_instance
    letI : SFinite m := by dsimp [m]; infer_instance
    obtain ⟨s,_hs,hr,hs,hn⟩ := square_product_read_has_measurable_spatial_l2_slices hf
    let w : HilbertRows e := hs.toLp s
    refine ⟨w,?_,?_⟩
    · filter_upwards [hs.coeFn_toLp,hr] with t ht htr
      change w t = s t at ht
      change (fun y => w t y) =ᵐ[endBaseVolume K ν e] _
      rw [ht]
      exact htr
    · rw [Lp.enorm_def]
      exact (eLpNorm_congr_ae hs.coeFn_toLp).trans hn
  have hRowsExist (A : TForm) (hA : MemLp (read A) 2 μ) :
      ∃ s : ∀ e : Bool, Fin 3 → HilbertRows e, rowResult (mixed A) s := by
    have hh (e : Bool) (j : Fin 3) := make e (mixed A e j) (hRowMem A hA e j)
    choose s hRe hNorm using hh
    exact ⟨s,fun e j => ⟨hRowMem A hA e j,hRe e j,hNorm e j⟩⟩
  obtain ⟨ξ,hξ⟩ := hRowsExist W hWM
  refine ⟨hWeak,ξ,hξ,?_ ,?_⟩
  · intro y hy pseq ac bc U Z R hApprox grad
    obtain ⟨hMem,_,_,hLimit⟩ := hAny y hy pseq ac bc U Z R hApprox
    have hZ (n : ℕ) : MemLp (read (Z n)) 2 μ := (hMem n).2.1
    let z (n : ℕ) : Lp VRead 2 μ := (hZ n).toLp (read (Z n))
    let w : Lp VRead 2 μ := hWM.toLp (read W)
    have hStrong : Tendsto z atTop (𝓝 w) := by
      rw [tendsto_iff_edist_tendsto_0]
      simpa only [z,w,Lp.edist_toLp_toLp,Pi.sub_def] using hLimit
    have hMemZ (n : ℕ) (e : Bool) (j : Fin 3) := hRowMem (Z n) (hZ n) e j
    have hLimitRow (e : Bool) (j : Fin 3) : Tendsto
        (fun n => eLpNorm (fun x => mixed (Z n) e j x - target e j x) 2 (N e))
          atTop (𝓝 0) := by
      have hcStrong := (hD e j).continuousAt.tendsto.comp hStrong
      have hh : Tendsto (fun n => edist (D e j (z n)) (D e j w)) atTop (𝓝 0) :=
        tendsto_iff_edist_tendsto_0.mp hcStrong
      have hdist (n : ℕ) : edist (D e j (z n)) (D e j w) =
          eLpNorm (fun x => mixed (Z n) e j x - target e j x) 2 (N e) := by
        rw [Lp.edist_def]
        exact eLpNorm_congr_ae ((hRowEq (Z n) (hZ n) e j).sub (hRowEq W hWM e j))
      simpa only [hdist] using hh
    choose ξn hξn using fun n => hRowsExist (Z n) (hZ n)
    have hBoch (e : Bool) (j : Fin 3) : Tendsto (fun n => ξn n e j) atTop (𝓝 (ξ e j)) := by
      letI : SFinite (endBaseVolume K ν e) := by dsimp [endBaseVolume]; infer_instance
      rw [tendsto_iff_edist_tendsto_0]
      have hdist (n : ℕ) : edist (ξn n e j) (ξ e j) =
          eLpNorm (fun x => mixed (Z n) e j x - target e j x) 2 (N e) := by
        rw [edist_eq_enorm_sub]
        exact same_measured_spatial_slice_rows_preserve_their_product_l2_distance
          (hMemZ n e j) (hξ e j).1 _ _ (hξn n e j).2.1 (hξ e j).2.1
      simpa only [hdist] using hLimitRow e j
    have hMeas (i : Bool × Fin 3) : TendstoInMeasure (N i.1)
         (fun n => mixed (Z n) i.1 i.2) atTop (target i.1 i.2) :=
      tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (hLimitRow i.1 i.2)
    obtain ⟨φ,hφ,hAE⟩ := same_finite_native_limits_have_a_common_measure_subsequence
      (fun i : Bool × Fin 3 => N i.1) (fun n i => mixed (Z n) i.1 i.2)
      (fun i => target i.1 i.2) hMeas
    refine ⟨ξn,φ,hφ,?_,hξn,hLimitRow,hBoch,?_⟩
    · intro n e j x
      let p := endTimeCylinder K e x
      exact original_smooth_lift_mixed_row_is_its_actual_normalized_gradient_matrix S Pert V hGeom
        (CobordismPerturbations.coreConnection S (ac n)) (R n) (Z n)
        (hApprox.2.2 n).2.2.2.1 e (parameter e p) p.2.property (offAxis e p) j
    · intro e
      exact ae_all_iff.mpr (fun j => hAE (e,j))
  · obtain ⟨y,pseq,ac,bc,U,Z,R,hy,hGraph,ha,_⟩ := hExists
    exact ⟨y,pseq,ac,bc,U,Z,R,hy,hGraph,ha⟩

end KnotHolonomy.ProofExecution20261113.OriginalPerturbationGradientsConvergeOnTheirActualTwoEnds
