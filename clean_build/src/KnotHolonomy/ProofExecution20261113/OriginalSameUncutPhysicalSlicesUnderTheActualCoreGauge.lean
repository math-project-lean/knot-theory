import Lean
import KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndLiftsIntertwineTheirActualCoreGauge
import KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 110000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalNativeWeakGaugeOrbitHasItsExactSmoothGraphClosureTest
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows
open KnotHolonomy.Family.KnotComplement
open GaugeGeometry FlatCorrespondence
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act act_apply Gauge)
open scoped Matrix Matrix.Norms.Elementwise
attribute [local instance] LieRing.ofAssociativeRing
open scoped ComplexConjugate
open OriginalBothTimedEndLiftsIntertwineTheirActualCoreGauge
namespace KnotHolonomy.ProofExecution20261113.OriginalSameUncutPhysicalSlicesUnderTheActualCoreGauge
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
open private whole_gradient_intertwines from
  KnotHolonomy.ProofExecution20261113.OriginalBothTimedEndLiftsIntertwineTheirActualCoreGauge
open private matrixAdjoint matrixAdjoint_apply matrixAdjoint_trace_product inverse_matrix_mul from
  KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientHasItsActualGaugeCovariance
open private physical_fiber_end rowAction_iff from
  KnotHolonomy.ProofExecution20261113.OriginalSharpInteriorBodyTableCommutesWithItsNativeGaugeArrows

private def unpackRow (x : Triples) (i : Fin 3) : Matrix2 :=
  fun j k => x (i,j,k)

private def turn (A B : Matrix2) (x : Triples) : Triples :=
  WithLp.toLp 2 (fun i => (A * unpackRow x i.1 * B) i.2.1 i.2.2)

private def rotate (g : SU2) : Triples → Triples :=
  turn (g : Matrix2) ((g⁻¹ : SU2) : Matrix2)

private theorem entry_sum (X : Matrix2) :
    ∑ i, ∑ j, ‖X i j‖^2 = (Matrix.trace (X * Xᴴ)).re := by
  have h (i j : Fin 2) : (X i j * star (X i j)).re = ‖X i j‖^2 := by
    change (X i j * conj (X i j)).re = _
    rw [Complex.mul_conj']
    norm_cast
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum,h]

private theorem unitary_entry_sum (g : SU2) (X : Matrix2) :
    ∑ i, ∑ j, ‖matrixAdjoint g X i j‖^2 = ∑ i, ∑ j, ‖X i j‖^2 := by
  have hi : ((g⁻¹ : SU2) : Matrix2) = (g : Matrix2)ᴴ := rfl
  have hadj : (matrixAdjoint g X)ᴴ = matrixAdjoint g Xᴴ := by
    simp only [matrixAdjoint_apply,hi,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,mul_assoc]
  rw [entry_sum,entry_sum,hadj,matrixAdjoint_trace_product]

private theorem rotate_norm (g : SU2) (x : Triples) :
    ‖rotate g x‖ = ‖x‖ := by
  have h : ‖rotate g x‖^2 = ‖x‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact unitary_entry_sum g (unpackRow x i)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem rotate_sub (g : SU2) (x y : Triples) :
    rotate g (x-y) = rotate g x - rotate g y := by
  have hu (i) : unpackRow (x-y) i = unpackRow x i - unpackRow y i := rfl
  apply PiLp.ext
  intro i
  change ((g : Matrix2) * unpackRow (x-y) i.1 * ((g⁻¹ : SU2) : Matrix2)) i.2.1 i.2.2 =
    ((g : Matrix2) * unpackRow x i.1 * ((g⁻¹ : SU2) : Matrix2)) i.2.1 i.2.2 -
    ((g : Matrix2) * unpackRow y i.1 * ((g⁻¹ : SU2) : Matrix2)) i.2.1 i.2.2
  rw [hu,mul_sub,sub_mul]
  rfl

private theorem rotate_zero (g : SU2) : rotate g 0 = 0 := by
  exact norm_eq_zero.mp ((rotate_norm g 0).trans norm_zero)

private theorem turn_continuous :
    Continuous (fun z : (Matrix2 × Matrix2) × Triples => turn z.1.1 z.1.2 z.2) := by
  unfold turn
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 2 × Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mul_apply,unpackRow]
  fun_prop

private theorem rotate_lp (g : SmoothGauge K) (μ : Measure (Complement K))
    (x : Lp Triples 2 μ) :
    ∃ x' : Lp Triples 2 μ,
      (∀ᵐ y ∂μ, x' y = rotate (g.val y) (x y)) ∧
      (∀ᵐ y ∂μ, ‖x' y‖ = ‖x y‖) ∧ ‖x'‖ = ‖x‖ := by
  let f := fun y => rotate (g.val y) (x y)
  have hg : Continuous (fun y : Complement K => (g.val y : Matrix2)) :=
    g.property.continuous
  have hi : Continuous (fun y : Complement K => (((g.val y)⁻¹ : SU2) : Matrix2)) :=
    (Gauge.inv g).property.continuous
  have hu := (hg.aestronglyMeasurable (μ := μ)).prodMk
    (hi.aestronglyMeasurable (μ := μ))
  have hv := hu.prodMk (Lp.aestronglyMeasurable x)
  have ht := turn_continuous.comp_aestronglyMeasurable hv
  have hm : AEStronglyMeasurable f μ := by
    apply ht.congr
    exact Filter.Eventually.of_forall fun _ => rfl
  have hf : MemLp f 2 μ := (Lp.memLp x).mono hm
    (Filter.Eventually.of_forall fun y => (rotate_norm (g.val y) (x y)).le)
  let x' := hf.toLp f
  have hr : ∀ᵐ y ∂μ, x' y = rotate (g.val y) (x y) := hf.coeFn_toLp
  have hn : ∀ᵐ y ∂μ, ‖x' y‖ = ‖x y‖ := by
    filter_upwards [hr] with y hy
    rw [hy,rotate_norm]
  exact ⟨x',hr,hn,le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))⟩

private theorem rotate_lp_sub_norm (g : SmoothGauge K) (μ : Measure (Complement K))
    (x x' y y' : Lp Triples 2 μ)
    (hx : ∀ᵐ t ∂μ, x' t = rotate (g.val t) (x t))
    (hy : ∀ᵐ t ∂μ, y' t = rotate (g.val t) (y t)) :
    ‖x'-y'‖ = ‖x-y‖ := by
  have hn : ∀ᵐ t ∂μ, ‖(x'-y') t‖ = ‖(x-y) t‖ := by
    filter_upwards [Lp.coeFn_sub x' y',Lp.coeFn_sub x y,hx,hy] with t h₁ h₂ hx' hy'
    change (x'-y') t = x' t - y' t at h₁
    change (x-y) t = x t - y t at h₂
    rw [h₁,h₂,hx',hy',← rotate_sub,rotate_norm]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (hn.mono fun _ h => h.ge))

private theorem rotate_trace (g : SU2) (A : Fin 3 → Matrix2) :
    rotate g (traceRows A) = traceRows (fun i => matrixAdjoint g (A i)) := by
  have h (i) : unpackRow (traceRows A) i = (Real.sqrt 2)⁻¹ • A i := rfl
  apply PiLp.ext
  intro i
  change matrixAdjoint g (unpackRow (traceRows A) i.1) i.2.1 i.2.2 = _
  rw [h,map_smul]
  rfl

private theorem spatialRows_act (n : ℕ) (g : SmoothGauge K) (A : SmoothConnection K)
    (y : Complement K) :
    spatialRows n (act g A) y = rotate (g.val y) (spatialRows n A y) := by
  unfold spatialRows
  dsimp only
  rw [rotate_trace]
  apply congrArg traceRows
  funext i
  exact complementCurvature_manifoldGaugeTransform K A.val A.property.1 A.property.2
    g.val g.property y _ _

private theorem gradientRows_act {P : WeightedFamily K} (hn : 0 < ν)
    (V : SmoothGradientOutput ν P) (π₀ : Perturbation) (g : SmoothGauge K)
    (A : SmoothConnection K) (y : Complement K) :
    formRows ν (V.gradient π₀ (act g A)) y =
      rotate (g.val y) (formRows ν (V.gradient π₀ A) y) := by
  unfold formRows
  rw [rotate_trace]
  apply congrArg traceRows
  funext i
  exact whole_gradient_intertwines (by exact_mod_cast hn.ne') V π₀ g A y _

private theorem act_diff (g : SmoothGauge K) (A A₀ : SmoothConnection K) (y : Complement K)
    (v : TangentSpace (𝓡 3) y) :
    (act g A).val y v - (act g A₀).val y v =
      matrixAdjoint (g.val y) (A.val y v - A₀.val y v) := by
  rw [act_apply,act_apply,sub_sub_sub_cancel_right,map_sub]
  rfl

private theorem trace_diff (A B : Fin 3 → Matrix2) :
    traceRows A - traceRows B = traceRows (fun i => A i - B i) := by
  apply PiLp.ext
  intro i
  exact (smul_sub (Real.sqrt 2)⁻¹ (A i.1 i.2.1 i.2.2) (B i.1 i.2.1 i.2.2)).symm

private theorem formDiff_act (n : ℕ) (g : SmoothGauge K) (A A₀ : SmoothConnection K)
    (y : Complement K) :
    formRows n (act g A) y - formRows n (act g A₀) y =
      rotate (g.val y) (formRows n A y - formRows n A₀ y) := by
  unfold formRows
  rw [trace_diff,trace_diff,rotate_trace]
  apply congrArg traceRows
  funext i
  exact act_diff g A A₀ y _

private theorem matrixAdjoint_mul (g : SU2) (X Y : Matrix2) :
    matrixAdjoint g X * matrixAdjoint g Y = matrixAdjoint g (X * Y) := by
  simp only [matrixAdjoint_apply,mul_assoc]
  rw [← mul_assoc ((g⁻¹ : SU2) : Matrix2) (g : Matrix2),inverse_matrix_mul,one_mul]

private theorem quadraticRows_act (n : ℕ) (g : SmoothGauge K) (A A₀ : SmoothConnection K)
    (y : Complement K) :
    quadraticRows n (act g A) (act g A₀) y =
      rotate (g.val y) (quadraticRows n A A₀ y) := by
  unfold quadraticRows
  dsimp only
  rw [rotate_trace]
  apply congrArg traceRows
  funext i
  simp only [act_diff,matrixAdjoint_mul]
  rw [map_sub]

def ExpectedActualSliceAnalyticTransportB3034 : Prop :=
  ∀ {K : Representative} {ν : ℕ} {P₀ : WeightedFamily K},
    0 < ν →
    ∀ (V : SmoothGradientOutput ν P₀) (π₀ : Perturbation) (g : SmoothGauge K)
      (A : SmoothConnection K) (ε C M L B : ℝ)
      (U G : Lp Triples 2 (patchedConeMeasure K (ν : ℝ))),
      sliceAnalyticInputs V π₀ A ε C M L B U G →
      ∃ U' G' : Lp Triples 2 (patchedConeMeasure K (ν : ℝ)),
        sliceAnalyticInputs V π₀ (act g A) ε C M L B U' G' ∧
        ‖U'‖ = ‖U‖ ∧ ‖G'‖ = ‖G‖ ∧
        ∀ᵐ y ∂(patchedConeMeasure K (ν : ℝ)), ‖U' y‖ = ‖U y‖ ∧ ‖G' y‖ = ‖G y‖

theorem the_original_slice_analytic_inputs_are_preserved_by_the_same_actual_gauge :
    ExpectedActualSliceAnalyticTransportB3034 := by
  intro K ν P₀ hν V π₀ g A ε C M L B U G hs
  rcases hs with ⟨hU,hG,hB,hsmall⟩
  let μ := patchedConeMeasure K (ν : ℝ)
  obtain ⟨U',hU',hu',hu⟩ := rotate_lp g μ U
  obtain ⟨G',hG',hg',hg⟩ := rotate_lp g μ G
  refine ⟨U',G',?_,hu,hg,hu'.and hg'⟩
  refine ⟨?_,?_,hg.trans_le hB,?_⟩
  · filter_upwards [hU',hU] with y hy hy'
    rw [hy,hy',spatialRows_act]
  · filter_upwards [hG',hG] with y hy hy'
    rw [hy,hy',gradientRows_act hν]
  intro h
  obtain ⟨A₀,H,a,q,hflat,hzero,ha,hq,h₁,h₂,h₃,h₄,h₅⟩ := hsmall (hu.symm.trans_lt h)
  obtain ⟨a',ha',_,hna⟩ := rotate_lp g μ a
  obtain ⟨q',hq',_,hnq⟩ := rotate_lp g μ q
  have hd := rotate_lp_sub_norm g μ U U' q q' hU' hq'
  refine ⟨act g A₀,H,a',q',?_,?_,?_,?_,hna.trans_le h₁,?_,hnq.trans_le h₃,h₄,?_⟩
  · intro y
    rw [spatialRows_act,hflat,rotate_zero]
  · intro y
    rw [gradientRows_act hν,hzero,rotate_zero]
  · filter_upwards [ha',ha] with y hy hy'
    rw [hy,hy',formDiff_act]
  · filter_upwards [hq',hq] with y hy hy'
    rw [hy,hy',quadraticRows_act]
  · rw [hd]
    exact h₂
  · rw [hg,hna]
    exact h₅

private theorem original_curvature_row (S : ASDSetup.Raw.{u} disk ν omega) (u : ArrowCore S)
    (F F' : ASDClosedGraph.TwoForm S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (F' q v) (u.val.map q s) =
        u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (F q v) s)) →
    ∀ q, readOriginalFullCurvature S F' q =
      rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S F q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro he q
  apply (rowAction_iff S (arrowRead S u).1 F F' q).mpr
  intro v
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd _ (F' q v) =
    ASDAdjoint.AdjointFiber.toEnd _ (physicalFiberAction S (arrowRead S u).1 q q (F q v))
  rw [physical_fiber_end]
  apply ContinuousLinearMap.ext
  intro s
  have hs₀ := he q v ((u.val.map q).symm s)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hs₀
  exact hs₀

def ExpectedSameActualUncutEndTransportB3034 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (NativeP S) := borel _
    0 < ν → S.GeometryConditions →
    ∀ (u : ArrowCore S) (a a' : ConnCore S), coreArrow S u a a' →
    ∀ (R : EndRestrictionOutput S (coreConnection S a)) («Π₀» : FamilyAt K)
      (V : ∀ e, SmoothGradientOutput ν («Π₀» e)) (path : Bool → ℝ → Perturbation)
      (γ : ℝ) (ε C M L B : Bool → ℝ) (F F' W : ASDClosedGraph.TwoForm S.bundle),
      actualTimedLift S «Π₀» V path (coreConnection S a) R W →
      sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a R F W →
      (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (F' q v) (u.val.map q s) =
          u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (F q v) s)) →
      ∃ (R' : EndRestrictionOutput S (coreConnection S a')) (W' : ASDClosedGraph.TwoForm S.bundle),
        actualTimedLift S «Π₀» V path (coreConnection S a') R' W' ∧
        (∀ q (v : Fin 2 → TangentSpace (𝓡 4) q) (s : S.bundle.Fiber q),
          ASDAdjoint.AdjointFiber.toEnd _ (W' q v) (u.val.map q s) =
            u.val.map q (ASDAdjoint.AdjointFiber.toEnd _ (W q v) s)) ∧
        (∀ q, readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W') q =
          rowAction S (arrowRead S u).1 q (readOriginalFullCurvature S
            (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W) q)) ∧
        sameUncutPhysicalSlices S «Π₀» V path γ ε C M L B a' R' F' W'

theorem the_same_core_arrow_transports_both_original_uncut_slices_on_its_actual_timed_lift :
    ExpectedSameActualUncutEndTransportB3034.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (NativeP S) := borel _
  intro hν hGeom u a a' hu R «Π₀» V path γ ε C M L B F F' W hw hslices hF
  obtain ⟨R',W',hw',hc,hr⟩ :=
    the_same_core_gauge_transports_the_actual_timed_end_lift_and_its_native_positive_read S
      hν hGeom u a a' hu R «Π₀» V path W hw
  obtain ⟨R₁,hR⟩ :=
    the_actual_core_gauge_conjugates_both_original_end_restrictions_and_their_whole_gradients S
      hν hGeom u a a' hu R
  have hrow := original_curvature_row S u F F' hF
  refine ⟨R',W',hw',hc,hr,?_⟩
  intro e c hread
  filter_upwards [hslices e c hread] with t ht₀
  intro ht A' μ
  let r : Completion.PositiveTime := ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩
  let A := R.connection e r ht
  obtain ⟨g,_,hact,_⟩ := hR e r ht
  have he : R'.connection e r ht = R₁.connection e r ht :=
    R₁.unique e r ht _ (R'.equation e r ht)
  have ha : A' = act g A := he.trans hact
  obtain ⟨U,G,hs,hval⟩ := ht₀ ht
  obtain ⟨U',G',hs',_,_,hn⟩ :=
    the_original_slice_analytic_inputs_are_preserved_by_the_same_actual_gauge
      hν (V e) (path e t) g A (ε e) (C e) (M e) (L e) (B e) U G hs
  refine ⟨U',G',?_,?_⟩
  · rw [ha]
    exact hs'
  filter_upwards [hval,hn] with y hy hy'
  let q := (c (endTimeCylinder K e (t,y))).val
  obtain ⟨hW,⟨T,hT⟩⟩ := hy
  refine ⟨?_,T,?_⟩
  · rw [hr,LinearIsometry.norm_map,hy'.2]
    exact hW
  · rw [hrow,LinearIsometry.norm_map,hy'.1]
    exact hT

#print axioms the_original_slice_analytic_inputs_are_preserved_by_the_same_actual_gauge
#print axioms the_same_core_arrow_transports_both_original_uncut_slices_on_its_actual_timed_lift

end KnotHolonomy.ProofExecution20261113.OriginalSameUncutPhysicalSlicesUnderTheActualCoreGauge
