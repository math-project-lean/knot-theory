import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualCartanCurvatureAndSignedLift
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesSplitOverTheirActualUncutEnds
import KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip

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
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1400000
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
open OriginalFullPerturbedBodyHasItsActualEnergyControl

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.FlatCorrespondence
open PhysicalTangentMetric PhysicalTangent
open scoped Matrix Matrix.Norms.Elementwise
open private smooth_test_through coordinateConnection coordinateCurvature coordinate_cartan_of_germs
  curvature_unique globalize_section_germ from
  KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth originalConnection_contMDiffOn_of_global from
  KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private smooth_open_immersion_inverse openEndEmbedding openEndImmersion from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private modelAction modelAction_apply modelAction_mul spatialPoint spatialPoint_contMDiffAt
  endOffAxis_iff endOffAxis_open endPointExt endPointExt_eq endPointExt_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedReferenceHasItsActualSpatialEndCurvature
open private sliceParameter slice_off_axis endSlice end_slice_derivative slice_parameter_smooth
  end_slice_smooth endMatrix endUnitary endUnitary_apply endMatrix_entry from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private end_boundary_inclusion_has_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualEquationReadsItsActualSignedRows
open private double_pair_sum frobenius_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

def timePath {K : Representative} (P : CobordismPerturbations.Data K) (e : Bool) (t : ℝ) : Perturbation :=
  P.cutoff e t • P.fixed e + P.bump e t • P.transition e

def temporalRows (S : ASDSetup.Raw.{u} disk ν omega)
    (F : ASDClosedGraph.TwoForm S.bundle) (e : Bool) (r : Completion.PositiveTime)
    (y : EndBase K e) : Triples := by
  let G := S.completion
  letI := G.ambientCharts
  letI := G.ambientManifold
  let p := sliceParameter e r y
  let hp := slice_off_axis G e r y
  let j := (Subtype.val : EndBase K e → UnitS3)
  let v := ASDGeometry.endVector G e p hp (0, ASDGeometry.endTimeSign e)
  let w := fun i : Fin 3 =>
    ASDGeometry.endVector G e p hp
      (mfderiv (𝓡 3) (𝓡 3) j y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y i), 0)
  exact traceRows fun i => endMatrix S.bundle e p hp
    (F (ASDGeometry.endPoint G e p hp) ![v, w i])

def exactForcedFrameRows (S : ASDSetup.Raw.{u} disk ν omega)
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
    (F W : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∀ (e : Bool) (c : NativeEndCylinder K e ≃ₜ ↥(nativeEndRegion S.completion e)),
    ActualUncutEndRead S e c →
    ∀ (t : ℝ) (ht : 1 < t) (y : EndBase K e),
      let A := R.connection e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ ht
      let q := (c (endTimeCylinder K e (t,y))).val
      ‖readOriginalFullCurvature S
          (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric W) q‖^2 =
        (2 * Real.pi^2)^2 * ‖formRows ν ((V e).gradient (timePath P e t) A) y‖^2 ∧
      ‖readOriginalFullCurvature S F q‖^2 / 2 =
        ‖spatialRows ν A y‖^2 +
          ‖temporalRows S F e ⟨t, lt_trans (zero_lt_one : (0 : ℝ) < 1) ht⟩ y‖^2

private abbrev XPlane := Model 3 × ℝ

/-- Extend the desired coordinate directions, not just the vectors at a
point.  Restriction tests are available only in time-zero directions.
The two smooth tests commute at the selected point since their pullbacks
are locally constant. -/
private theorem commutingChartFields {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
    (φ : XPlane → M) (ψ : M → XPlane) (x : XPlane)
    (hφ : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, XPlane) (𝓡 4) ∞ φ y)
    (hψ : ∀ᶠ q in 𝓝 (φ x), ContMDiffAt (𝓡 4) 𝓘(ℝ, XPlane) ∞ ψ q)
    (hl : ψ ∘ φ =ᶠ[𝓝 x] id) (hr : φ ∘ ψ =ᶠ[𝓝 (φ x)] id)
    (u v : XPlane) :
    ∃ X Y : ∀ q : M, TangentSpace (𝓡 4) q,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) M)) ∧
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) M)) ∧
      (∀ᶠ y in 𝓝 x, X (φ y) = mfderiv 𝓘(ℝ, XPlane) (𝓡 4) φ y u) ∧
      (∀ᶠ y in 𝓝 x, Y (φ y) = mfderiv 𝓘(ℝ, XPlane) (𝓡 4) φ y v) ∧
      _root_.VectorField.mlieBracket (𝓡 4) X Y (φ x) = 0 := by
  let I := 𝓘(ℝ, XPlane)
  let J := 𝓡 4
  have hcx := hφ.self_of_nhds.continuousAt
  have hcq : Tendsto ψ (𝓝 (φ x)) (𝓝 x) := by
    have hx : ψ (φ x) = x := hl.self_of_nhds
    simpa only [hx] using hψ.self_of_nhds.continuousAt.tendsto
  have hinv : ∀ᶠ q in 𝓝 (φ x),
      ContMDiffAt J I ∞ ψ q ∧ (mfderiv J I ψ q).IsInvertible := by
    filter_upwards [hψ, hcq.eventually hφ, hcq.eventually (eventually_eventually_nhds.mpr hl),
      eventually_eventually_nhds.mpr hr] with q hq hq' hl' hr'
    refine ⟨hq,?_⟩
    let d := mfderiv J I ψ q
    let D := mfderiv I J φ (ψ q)
    have h1 : (φ ∘ ψ) =ᶠ[𝓝 q] id := hr'
    have h2 : (ψ ∘ φ) =ᶠ[𝓝 (ψ q)] id := hl'
    have hR : φ (ψ q) = q := h1.self_of_nhds
    have hD : D.comp d = ContinuousLinearMap.id ℝ _ := by
      have h := mfderiv_comp q (hq'.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))
      rw [h1.mfderiv_eq, mfderiv_id] at h
      apply ContinuousLinearMap.ext
      intro z
      exact (DFunLike.congr_fun h z).symm
    have hd : d.comp D = ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext
      intro z
      have h := mfderiv_comp_apply_of_eq (x := ψ q) (y := q) (hq.mdifferentiableAt (by simp))
        (hq'.mdifferentiableAt (by simp)) hR z
      rw [h2.mfderiv_eq, mfderiv_id] at h
      exact h.symm
    exact ContinuousLinearMap.IsInvertible.of_inverse hd hD
  obtain ⟨U,hU,hOpen,hq⟩ := eventually_nhds_iff.mp hinv
  have hlocal : ∀ᶠ y in 𝓝 x,
      (mfderiv I J φ y).IsInvertible ∧
      ∀ t : XPlane, (mfderiv J I ψ (φ y)).inverse t = mfderiv I J φ y t := by
    filter_upwards [hφ,hcx.tendsto.eventually hinv, eventually_eventually_nhds.mpr hl] with y hy hi he
    have h1 : ψ ∘ φ =ᶠ[𝓝 y] id := he
    have h := mfderiv_comp y (hi.1.mdifferentiableAt (by simp)) (hy.mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq, mfderiv_id] at h
    have hv (t : XPlane) : (mfderiv J I ψ (φ y)).inverse t = mfderiv I J φ y t := by
      apply hi.2.inverse_apply_eq.mpr
      exact DFunLike.congr_fun h t
    have hd : mfderiv I J φ y = (mfderiv J I ψ (φ y)).inverse :=
      ContinuousLinearMap.ext (fun t => (hv t).symm)
    refine ⟨?_,hv⟩
    rw [hd]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (ContinuousLinearMap.ext (fun z => hi.2.inverse_apply_self z))
      (ContinuousLinearMap.ext (fun z => hi.2.self_apply_inverse z))
  let pull := _root_.VectorField.mpullback I J φ
  have extend (w : XPlane) :
      ∃ X : ∀ q : M, TangentSpace J q,
        ContMDiff J J.tangent ∞ (fun q => (⟨q,X q⟩ : TangentBundle J M)) ∧
        (∀ᶠ y in 𝓝 x, X (φ y) = mfderiv I J φ y w) ∧
        (fun y => (show XPlane from pull X y)) =ᶠ[𝓝 x] fun _ => w := by
    let Z := fun y : XPlane => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm w
    let Y := _root_.VectorField.mpullback J I ψ Z
    have hY : ContMDiffOn J J.tangent ∞ (fun q => (⟨q,Y q⟩ : TangentBundle J M)) U := by
      intro q hq'
      have hz : ContMDiffAt I I.tangent ∞
          (fun y : XPlane => (⟨y,Z y⟩ : TangentBundle I XPlane)) (ψ q) :=
        contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
      exact (hz.mpullback_vectorField_preimage (hU q hq').1 (hU q hq').2
        (m := ∞) (by simp)).contMDiffWithinAt
    obtain ⟨X,hX,hXY⟩ := globalize_section_germ (F := Model 4) (E := TangentSpace J)
      U hOpen Y hY (φ x) hq
    have hx : ∀ᶠ y in 𝓝 x, X (φ y) = mfderiv I J φ y w := by
      filter_upwards [hcx.tendsto.eventually hXY,hlocal] with y h1 h2
      exact h1.trans (h2.2 w)
    refine ⟨X,hX,hx,?_⟩
    filter_upwards [hx,hlocal] with y h1 h2
    change (mfderiv I J φ y).inverse (X (φ y)) = _
    rw [h1]
    exact h2.1.inverse_apply_self _
  obtain ⟨X,hX,hxu,hX'⟩ := extend u
  obtain ⟨Y,hY,hyv,hY'⟩ := extend v
  refine ⟨X,Y,hX,hY,hxu,hyv,?_⟩
  letI : IsManifold J (minSmoothness ℝ 2) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let br := _root_.VectorField.mlieBracket J X Y
  have hB : pull br x = _root_.VectorField.lieBracket ℝ (pull X) (pull Y) x := by
    have h := _root_.VectorField.mpullback_mlieBracket (I := I) (I' := J)
      ((hX (φ x)).mdifferentiableAt (by simp)) ((hY (φ x)).mdifferentiableAt (by simp))
      hφ.self_of_nhds (by simp : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω))
    convert h using 1
    change _ = _root_.VectorField.mlieBracketWithin I (pull X) (pull Y) univ x
    rw [_root_.VectorField.mlieBracketWithin_eq_lieBracketWithin, _root_.VectorField.lieBracketWithin_univ]
  have hz : _root_.VectorField.lieBracket ℝ (pull X) (pull Y) x = 0 := by
    unfold _root_.VectorField.lieBracket
    rw [hX'.fderiv_eq, hY'.fderiv_eq]
    simp
  have hf := (hlocal.self_of_nhds.1.inverse_apply_eq.mp (hB.trans hz))
  exact hf.trans (map_zero _)

private theorem spatialTestFields
    (G : Completion.Geometry disk) (side : Bool) (r : Completion.PositiveTime)
    (a : EndBase K side) (u v : Model 3) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let c := extChartAt (𝓡 3) a
    let φ := endSlice G side r ∘ c.symm
    let x := c a
    ∃ X Y : ASDConfiguration.VectorField (G := G),
      ASDConfiguration.SmoothVectorField X ∧ ASDConfiguration.SmoothVectorField Y ∧
      (∀ᶠ y in 𝓝 x, X (φ y) = mfderiv (𝓡 3) (𝓡 4) φ y u) ∧
      (∀ᶠ y in 𝓝 x, Y (φ y) = mfderiv (𝓡 3) (𝓡 4) φ y v) ∧
      _root_.VectorField.mlieBracket (𝓡 4) X Y (φ x) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro c φ x
  classical
  let I := 𝓘(ℝ,XPlane)
  let J := 𝓘(ℝ,ℝ)
  let ct := extChartAt J r
  let b : XPlane := (x,ct r)
  let k := ASDGeometry.endKnot (K := K) side
  let η : XPlane → UnitS3 × Completion.PositiveTime :=
    fun z => ((c.symm z.1).val, ct.symm z.2)
  let q := endSlice G side r a
  let f := ASDGeometry.openEndMap (d := disk) side
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  let F := endPointExt G side q ∘ η
  let p := sliceParameter side r a
  have hca : c.symm x = a := c.left_inv (mem_extChartAt_source a)
  have htr : ct.symm (ct r) = r := ct.left_inv (mem_extChartAt_source r)
  have hb : η b = p := by
    change ((c.symm x).val, ct.symm (ct r)) = (a.val,r)
    rw [hca,htr]
  have hη (z : XPlane) : f (η z) ∉ range (Completion.surfaceMap disk) :=
    slice_off_axis G side (ct.symm z.2) (c.symm z.1)
  have hF (z : XPlane) : F z = endSlice G side (ct.symm z.2) (c.symm z.1) :=
    endPointExt_eq G side q (η z) (hη z)
  have hFb : F b = q := by
    change endPointExt G side q (η b) = q
    rw [hb,endPointExt_eq G side q p (slice_off_axis G side r a)]
    rfl
  have hTarget : ∀ᶠ z in 𝓝 b, z.1 ∈ c.target ∧ z.2 ∈ ct.target :=
    (continuous_fst.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))).and
    (continuous_snd.continuousAt.tendsto.eventually
      ((isOpen_extChartAt_target r).mem_nhds (mem_extChartAt_target r)))
  have hηsm : ∀ᶠ z in 𝓝 b, ContMDiffAt I Completion.ambientEndModel ∞ η z := by
    filter_upwards [hTarget] with z hz
    have hc := complementChartInverse_contMDiffAt k a hz.1
    have ht := ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) r) z.2 hz.2).contMDiffAt
      ((isOpen_extChartAt_target r).mem_nhds hz.2)
    have hl : ContMDiffAt I (𝓡 3) ∞ (fun z : XPlane => c.symm z.1) z :=
      hc.comp z (contDiff_fst.contMDiff.contMDiffAt)
    have hr : ContMDiffAt I J ∞ (fun z : XPlane => ct.symm z.2) z :=
      ht.comp z (contDiff_snd.contMDiff.contMDiffAt)
    exact (((contMDiff_subtype_val (I := 𝓡 3) (U := KnotHolonomy.Family.KnotComplement.complementOpen k)
      (n := ∞)) _).comp z hl).prodMk hr
  have hFsm : ∀ᶠ z in 𝓝 b, ContMDiffAt I (𝓡 4) ∞ F z := by
    filter_upwards [hηsm] with z hz
    exact (endPointExt_smooth G side q (η z) (hη z)).comp z hz
  letI : Nonempty (UnitS3 × Completion.PositiveTime) := ⟨p⟩
  let j := Function.invFun f
  have hj (w : UnitS3 × Completion.PositiveTime) : j (f w) = w :=
    Function.leftInverse_invFun (openEndEmbedding G side).injective w
  have hjSm (w : UnitS3 × Completion.PositiveTime) :
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ j (f w) := by
    obtain ⟨g,hg,-,hg'⟩ := smooth_open_immersion_inverse f (openEndEmbedding G side) w
      ((openEndImmersion G side).isImmersionAt w)
    apply hg.congr_of_eventuallyEq
    filter_upwards [hg'] with z hz
    exact (congrArg j hz.symm).trans (hj (g z))
  let L := j ∘ inc
  let U := spatialPoint side a
  let H : ASDGeometry.Complement G → XPlane := fun z => (c (U (L z)),ct (L z).2)
  have hq : L q = p := hj p
  have hU (w : UnitS3 × Completion.PositiveTime) (hw : w.1 ∉ range k) :
      (U w).val = w.1 := by
    unfold U spatialPoint
    rw [dite_eq_left hw]
  have hUa : U (L q) = a := by
    rw [hq]
    exact Subtype.ext (hU p a.property)
  have hL : ∀ᶠ z in 𝓝 q, f (L z) = inc z ∧
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ L z := by
    have hi := contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen) (n := ∞)
    have hOp := (openEndEmbedding G side).isOpen_range
    filter_upwards [(hi q).continuousAt.preimage_mem_nhds
      (hOp.mem_nhds (show inc q ∈ range f from ⟨p,rfl⟩))] with z hz
    obtain ⟨w,hw⟩ := hz
    have he : L z = w := (congrArg j hw.symm).trans (hj w)
    refine ⟨(congrArg f he).trans hw,?_⟩
    exact (hjSm w).comp_of_eq (hi z) hw.symm
  have hData : ∀ᶠ z in 𝓝 q, f (L z) = inc z ∧
      (L z).1 ∉ range k ∧ U (L z) ∈ c.source ∧ (L z).2 ∈ ct.source ∧
      ContMDiffAt (𝓡 4) Completion.ambientEndModel ∞ L z := by
    have huv : (L q).1 ∉ range k := by rw [hq]; exact a.property
    have hu := (spatialPoint_contMDiffAt side a (L q) huv).comp q hL.self_of_nhds.2
    have hc : U (L q) ∈ c.source := by rw [hUa]; exact mem_extChartAt_source a
    have ht : (L q).2 ∈ ct.source := by rw [hq]; exact mem_extChartAt_source r
    filter_upwards [hL,hu.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds' hc),
      hL.self_of_nhds.2.continuousAt.snd.preimage_mem_nhds (extChartAt_source_mem_nhds' ht)]
      with z hz hz' hz''
    have hh : f (L z) ∉ range (Completion.surfaceMap disk) := by
      rw [hz.1]
      exact z.property
    exact ⟨hz.1,(endOffAxis_iff G side (L z)).mp hh,hz',hz'',hz.2⟩
  have hHsm : ∀ᶠ z in 𝓝 (F b), ContMDiffAt (𝓡 4) I ∞ H z := by
    rw [hFb]
    filter_upwards [hData] with z hz
    obtain ⟨-,hz,hzc,hzt,hzL⟩ := hz
    have hc : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (U ∘ L) z :=
      (spatialPoint_contMDiffAt side a (L z) hz).comp z hzL
    have h1 : ContMDiffAt (𝓡 4) (𝓡 3) ∞ (c ∘ (U ∘ L)) z :=
      (contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞)
        (by have hh := hzc
            dsimp only [c] at hh
            rw [extChartAt_source] at hh
            exact hh)).comp z hc
    have h2 : ContMDiffAt (𝓡 4) J ∞ (fun z => ct (L z).2) z :=
      (contMDiffAt_extChartAt' (I := J) (n := ∞)
        (by simpa only [ct,extChartAt_source] using hzt)).comp z hzL.snd
    exact h1.prodMk_space h2
  have hl : H ∘ F =ᶠ[𝓝 b] id := by
    filter_upwards [hTarget] with z hz
    have hLF : L (F z) = η z := by
      rw [hF]
      exact hj (η z)
    have hu : U (η z) = c.symm z.1 :=
      Subtype.ext (hU (η z) (c.symm z.1).property)
    change (c (U (L (F z))),ct (L (F z)).2) = z
    rw [hLF,hu,c.right_inv hz.1]
    exact Prod.ext rfl (ct.right_inv hz.2)
  have hr : F ∘ H =ᶠ[𝓝 (F b)] id := by
    rw [hFb]
    filter_upwards [hData] with z hz
    have he : η (H z) = L z := by
      change ((c.symm (c (U (L z)))).val, ct.symm (ct (L z).2)) = L z
      rw [c.left_inv hz.2.2.1,ct.left_inv hz.2.2.2.1,hU _ hz.2.1]
    apply Subtype.ext
    change (endPointExt G side q (η (H z))).val = inc z
    rw [endPointExt_eq G side q (η (H z)) (hη (H z))]
    exact (congrArg f he).trans hz.1
  obtain ⟨X,Y,hX,hY,hx,hy,hbr⟩ := commutingChartFields F H b hFsm hHsm hl hr (u,0) (v,0)
  let ι : Model 3 → XPlane := fun y => (y,ct r)
  have hι : ContMDiff (𝓡 3) I ∞ ι := contMDiff_id.prodMk_space contMDiff_const
  have hcomp : F ∘ ι = φ := by
    funext y
    rw [Function.comp_apply, hF]
    change endSlice G side (ct.symm (ct r)) (c.symm y) = _
    rw [htr]
    rfl
  have hpush (Z : ASDConfiguration.VectorField (G := G)) (w : Model 3)
      (hZ : ∀ᶠ z in 𝓝 b, Z (F z) = mfderiv I (𝓡 4) F z (w,0)) :
      ∀ᶠ y in 𝓝 x, Z (φ y) = mfderiv (𝓡 3) (𝓡 4) φ y w := by
    filter_upwards [(hι x).continuousAt.tendsto.eventually hZ,
      (hι x).continuousAt.tendsto.eventually hFsm] with y hz hs
    have hd : mfderiv (𝓡 3) I ι y w = (w,0) := by
      have ha : HasFDerivAt ι ((ContinuousLinearMap.id ℝ (Model 3)).prod
          (0 : Model 3 →L[ℝ] ℝ)) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (𝕜 := ℝ) (ct r) y)
      have hm : mfderiv 𝓘(ℝ, Model 3) 𝓘(ℝ, XPlane) ι y =
          (ContinuousLinearMap.id ℝ (Model 3)).prod (0 : Model 3 →L[ℝ] ℝ) := by
        rw [mfderiv_eq_fderiv]
        exact ha.fderiv
      exact DFunLike.congr_fun hm w
    have hm := mfderiv_comp_apply y (hs.mdifferentiableAt (by simp))
      ((hι y).mdifferentiableAt (by simp)) w
    rw [hd] at hm
    rw [← hcomp]
    exact hz.trans hm.symm
  refine ⟨X,Y,hX,hY,hpush X u hx,hpush Y v hy,?_⟩
  rw [← hcomp]
  exact hbr

private def sliceCoefficient (B : (Model 3) →L[ℝ] Matrix2) :
    (Model 3) →L[ℝ] SU2Model →L[ℝ] SU2Model := modelAction.comp B

private theorem sliceCartan (B : (Model 3) → (Model 3) →L[ℝ] Matrix2)
    (x v w : (Model 3)) (hB : DifferentiableAt ℝ B x) :
    coordinateCurvature (fun y => sliceCoefficient (B y)) x v w =
      modelAction (matrixFormCurvature B x v w) := by
  have hConst : DifferentiableAt ℝ (fun _ : (Model 3) => modelAction) x := differentiableAt_const _
  have hD (r t : (Model 3)) :
      fderiv ℝ (fun y => sliceCoefficient (B y)) x r t = modelAction (fderiv ℝ B x r t) := by
    unfold sliceCoefficient
    rw [fderiv_clm_comp hConst hB]
    simp [ContinuousLinearMap.comp_apply]
  unfold coordinateCurvature matrixFormCurvature
  rw [hD v w, hD w v]
  simp only [sliceCoefficient, ContinuousLinearMap.comp_apply, map_sub, map_add, modelAction_mul]
  abel

theorem originalFullSliceCartan (S : ASDSetup.Raw.{u} disk ν omega)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (F : ASDClosedGraph.TwoForm S.bundle)
    (hF : ASDClosedGraph.CurvatureRepresents S.bundle A.val.val F)
    (side : Bool) (r : Completion.PositiveTime) (Z : SmoothConnection (ASDGeometry.endKnot (K := K) side))
    (hZ : EndRestrictionRelation S A.val.val side r Z)
    (a : EndBase K side) (v w : TangentSpace (𝓡 3) a) :
    let G := S.completion
    let E := S.bundle
    letI := G.ambientCharts
    letI := G.ambientManifold
    let p := sliceParameter side r a
    let hp := slice_off_axis G side r a
    let q := endSlice G side r a
    let inc := (Subtype.val : EndBase K side → UnitS3)
    let push := fun t : TangentSpace (𝓡 3) a =>
      ASDGeometry.endVector G side p hp (mfderiv (𝓡 3) (𝓡 3) inc a t,0)
    endMatrix E side p hp (F q ![push v,push w]) =
      complementCurvature (ASDGeometry.endKnot (K := K) side) Z.val a v w := by
  intro G E
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI := E.fiberBundle
  letI := E.realVectorBundle
  letI := originalFiberSmooth E
  classical
  intro p hp q inc push
  let P := ASDGeometry.Complement G
  let k := ASDGeometry.endKnot (K := K) side
  let c := extChartAt (𝓡 3) a
  let x := c a
  let φ := endSlice G side r ∘ c.symm
  let η := sliceParameter side r ∘ c.symm
  let u := chartVelocity k a a v
  let t := chartVelocity k a a w
  let B := complementChartForm k Z.val a
  let Γ := fun y => sliceCoefficient (B y)
  let I := Completion.ambientEndModel
  let read (s : ASDAdjoint.OriginalSection E) := ASDReference.endSection E side s ∘ η
  have hx : x ∈ c.target := mem_extChartAt_target a
  have hc : c.symm x = a := c.left_inv (mem_extChartAt_source a)
  have hηx : η x = p := congrArg (sliceParameter side r) hc
  have hφx : φ x = q := congrArg (endSlice G side r) hc
  have hB : DifferentiableAt ℝ B x :=
    (complementChartForm_contDiffAt k Z.val Z.property.2 a hx).differentiableAt (by simp)
  have hConst : DifferentiableAt ℝ (fun _ : Model 3 => modelAction) x := differentiableAt_const _
  have hΓ : DifferentiableAt ℝ Γ x := hConst.clm_comp hB
  let e := if side then E.outer else E.inner
  let ep := e.pullback (FramedLine.complementInclusion G)
  have hMem : MemTrivializationAtlas e := by dsimp only [e]; split <;> infer_instance
  letI : MemTrivializationAtlas ep := ⟨⟨e, hMem, rfl⟩⟩
  have hLin : e.IsLinear ℂ := by dsimp only [e]; split <;> infer_instance
  letI := hLin
  have hBase (r : (UnitS3 × Completion.PositiveTime)) : ASDGeometry.openEndMap (d := disk) side r ∈ e.baseSet := by
    cases side
    · exact E.inner_end ⟨(r.1, Completion.positiveTimeToEndTime r.2), rfl⟩
    · exact E.outer_end ⟨(r.1, Completion.positiveTimeToEndTime r.2), rfl⟩
  have hCoords (r : P) (t : E.Fiber r) :
      ASDReference.endCoefficient E side r t = (ep ⟨r, t⟩).2 := by
    cases side <;> rfl
  have hReadValue (s : ASDAdjoint.OriginalSection E) (r : (UnitS3 × Completion.PositiveTime))
      (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
      ASDReference.endSection E side s r =
        ASDReference.endCoefficient E side (endPointExt G side q r) (s (endPointExt G side q r)) := by
    unfold ASDReference.endSection
    rw [dite_eq_left hr, endPointExt_eq G side q r hr]
  have hReadSmooth (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (r : (UnitS3 × Completion.PositiveTime))
      (hr : ASDGeometry.openEndMap (d := disk) side r ∉ range (Completion.surfaceMap disk)) :
      ContMDiffAt I 𝓘(ℝ, SU2Model) ∞ (ASDReference.endSection E side s) r := by
    have hBaseR : endPointExt G side q r ∈ ep.baseSet := by
      rw [endPointExt_eq G side q r hr]
      exact hBase r
    have hFrame := (ep.contMDiffAt_section_iff (IB := 𝓡 4) hBaseR).mp (hs (endPointExt G side q r))
    apply (hFrame.comp r (endPointExt_smooth G side q r hr)).congr_of_eventuallyEq
    filter_upwards [(endOffAxis_open G side).mem_nhds hr] with j hj
    exact (hReadValue s j hj).trans (hCoords _ _)
  have hPhysical (s : ASDAdjoint.OriginalSection E) : read s x =
      ASDReference.endCoefficient E side q (s q) := by
    change ASDReference.endSection E side s (η x) = _
    rw [hηx,hReadValue s p hp,endPointExt_eq G side q p hp]
    rfl
  have hι := contMDiff_subtype_val (I := 𝓡 3) (U := KnotHolonomy.Family.KnotComplement.complementOpen k)
    (n := ∞)
  have hsp (b : EndBase K side) (d : TangentSpace (𝓡 3) b) :
      mfderiv (𝓡 3) I (sliceParameter side r) b d =
        (mfderiv (𝓡 3) (𝓡 3) inc b d,0) := by
    unfold sliceParameter
    rw [mfderiv_prodMk ((hι b).mdifferentiableAt (by simp)) (mdifferentiableAt_const (c := r)),
      mfderiv_const]
    rfl
  have hReadConnection (y : Model 3) (hy : y ∈ c.target)
      (s : ASDAdjoint.OriginalSection E) (hs : ASDAdjoint.SmoothOriginalSection E s)
      (X : ASDConfiguration.VectorField (G := G)) (d : Model 3)
      (hX : X (φ y) = mfderiv (𝓡 3) (𝓡 4) φ y d) :
      read (fun q => A.val.val s q (X q)) y = coordinateConnection Γ (fun _ => d) (read s) y := by
    let b := c.symm y
    let h := slice_off_axis G side r b
    let z := mfderiv (𝓡 3) (𝓡 3) c.symm y d
    let l := mfderiv (𝓡 3) I (sliceParameter side r) b z
    have hcy := (complementChartInverse_contMDiffAt k a hy).mdifferentiableAt (by simp)
    have hη := (slice_parameter_smooth (K := K) side r b).mdifferentiableAt (by simp)
    have hD := mfderiv_comp y hη hcy
    have hf := mfderiv_comp y ((end_slice_smooth G side r b).mdifferentiableAt (by simp)) hcy
    have hx' : X (endSlice G side r b) = ASDGeometry.endVector G side (η y) h l := by
      refine hX.trans ?_
      change mfderiv (𝓡 3) (𝓡 4) (endSlice G side r ∘ c.symm) y d = _
      rw [hf]
      exact end_slice_derivative G side r b z
    have hl : l.2 = 0 := by simp only [l,hsp]
    have hd : ASDGeometry.endSpatialVector G side (η y) h l = z := by
      rw [show l = _ from hsp b z]
      exact (end_boundary_inclusion_has_inverse b).inverse_apply_self _
    have he := hZ s hs (η y) rfl h l hl
    have hreadD := mvfderiv_comp_apply y
      ((hReadSmooth s hs (η y) h).mdifferentiableAt (by simp)) (hη.comp y hcy) d
    rw [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply,hD] at hreadD
    change fderiv ℝ (read s) y d =
      mvfderiv I (ASDReference.endSection E side s) (η y) l at hreadD
    change ASDReference.endSection E side (fun q => A.val.val s q (X q)) (η y) = _
    rw [hReadValue _ (η y) h,endPointExt_eq G side q (η y) h,coordinateConnection,hreadD]
    change ASDReference.endCoefficient E side (endSlice G side r b)
      (A.val.val s (endSlice G side r b) (X (endSlice G side r b))) =
      _ + modelAction (B y d) (read s y)
    rw [hx',modelAction_apply]
    rw [hd] at he
    exact he
  obtain ⟨X,Y,hX,hY,hX',hY',hbr⟩ := spatialTestFields G side r a u t
  have hPush (d : TangentSpace (𝓡 3) a) :
      mfderiv (𝓡 3) (𝓡 4) φ x (chartVelocity k a a d) = push d := by
    have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3)
      (mem_extChartAt_source a)
    rw [ModelWithCorners.range_eq_univ,mfderivWithin_univ] at hi
    have h1 : mfderiv (𝓡 3) (𝓡 3) c.symm x (chartVelocity k a a d) = d :=
      DFunLike.congr_fun hi d
    have hf := mfderiv_comp_apply_of_eq (x := x) (y := a)
      ((end_slice_smooth G side r a).mdifferentiableAt (by simp))
      ((complementChartInverse_contMDiffAt k a hx).mdifferentiableAt (by simp))
      hc (chartVelocity k a a d)
    rw [h1,end_slice_derivative G side r a d,hsp] at hf
    exact hf
  have hxq : X q = push v := by
    have h := hX'.self_of_nhds.trans (hPush v)
    change X (φ x) = push v at h
    rwa [hφx] at h
  have hyq : Y q = push w := by
    have h := hY'.self_of_nhds.trans (hPush w)
    change Y (φ x) = push w at h
    rwa [hφx] at h
  let br := _root_.VectorField.mlieBracket (𝓡 4) X Y
  have hbrq : br q = 0 := by
    change br (φ x) = 0 at hbr
    rwa [hφx] at hbr
  have hAction (z : E.Fiber q) :
      ASDReference.endCoefficient E side q
        (ASDAdjoint.AdjointFiber.toEnd _ (F q ![push v,push w]) z) =
      modelAction (complementCurvature k Z.val a v w) (ASDReference.endCoefficient E side q z) := by
    obtain ⟨s,hs,hsq⟩ := smooth_test_through (F := SU2Model) (E := E.Fiber) q z
    let sX : ASDAdjoint.OriginalSection E := fun q => A.val.val s q (X q)
    let sY : ASDAdjoint.OriginalSection E := fun q => A.val.val s q (Y q)
    have hPart (L : ASDConfiguration.VectorField (G := G)) (hL : ASDConfiguration.SmoothVectorField L) :
        ASDAdjoint.SmoothOriginalSection E (fun q => A.val.val s q (L q)) := by
      have hA := originalConnection_contMDiffOn_of_global E A.val.val A.val.property univ isOpen_univ
      have hAs := hA.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
      intro q'
      exact ((hAs q' (mem_univ q')).contMDiffAt univ_mem).clm_bundle_apply (hL q')
    have hReadX : read sX =ᶠ[𝓝 x] coordinateConnection Γ (fun _ => u) (read s) := by
      filter_upwards [hX',(isOpen_extChartAt_target a).mem_nhds hx] with y hy hcy
      exact hReadConnection y hcy s hs X u hy
    have hReadY : read sY =ᶠ[𝓝 x] coordinateConnection Γ (fun _ => t) (read s) := by
      filter_upwards [hY',(isOpen_extChartAt_target a).mem_nhds hx] with y hy hcy
      exact hReadConnection y hcy s hs Y t hy
    have hRead : ContDiffAt ℝ ∞ (read s) x := by
      apply contMDiffAt_iff_contDiffAt.mp
      apply (hReadSmooth s hs (η x) (slice_off_axis G side r (c.symm x))).comp x
      exact (slice_parameter_smooth (K := K) side r (c.symm x)).comp x
        (complementChartInverse_contMDiffAt k a hx)
    have hbr0 : br (φ x) = mfderiv (𝓡 3) (𝓡 4) φ x 0 := by
      rw [map_zero]
      exact hbr
    have hZero : (0 : Model 3) =
        _root_.VectorField.lieBracket ℝ (fun _ : Model 3 => u) (fun _ => t) x := by
      simp [_root_.VectorField.lieBracket]
    have hCa := coordinate_cartan_of_germs Γ (fun _ => u) (fun _ => t) (fun _ => 0)
      (read s) (read sX) (read sY) x hΓ (differentiableAt_const _) (differentiableAt_const _)
      hRead hReadX hReadY hZero
    rw [← hReadConnection x hx sY (hPart Y hY) X u hX'.self_of_nhds,
        ← hReadConnection x hx sX (hPart X hX) Y t hY'.self_of_nhds,
        ← hReadConnection x hx s hs br 0 hbr0] at hCa
    let L := e.continuousLinearEquivAt ℂ q.val (hBase p)
    have hL (t : E.Fiber q) : ASDReference.endCoefficient E side q t = L t := by
      cases side <;> rfl
    have hEnd := congrArg (fun t : E.Fiber q => L t) (hF X Y s hX hY hs q)
    rw [ASDClosedGraph.nativeCurvatureAction,map_sub,map_sub] at hEnd
    simp only [hPhysical,hL] at hCa
    rw [hCa,sliceCartan B x u t hB,hxq,hyq,hsq] at hEnd
    rw [hL,hL,complementCurvature_apply]
    exact hEnd.symm
  apply Matrix.ext
  intro i j
  rw [endMatrix_entry E side]
  have h := congrArg (fun t : SU2Model => t i)
    (hAction ((endUnitary E side p hp).symm (EuclideanSpace.basisFun (Fin 2) ℂ j)))
  have hU : ASDReference.endCoefficient E side q
      ((endUnitary E side p hp).symm (EuclideanSpace.basisFun (Fin 2) ℂ j)) =
      EuclideanSpace.basisFun (Fin 2) ℂ j :=
    (endUnitary_apply E side p hp _).trans (LinearIsometryEquiv.apply_symm_apply _ _)
  rw [hU,modelAction_apply] at h
  simp [EuclideanSpace.basisFun_apply,PiLp.single_apply,mul_ite] at h ⊢
  exact h

private theorem traceSum (M : Fin 3 → Matrix2) :
    2 * ‖traceRows M‖^2 = ∑ l : Fin 3, ∑ i : Fin 2, ∑ j : Fin 2, ‖M l i j‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change 2 * ‖(Real.sqrt 2)⁻¹ • M l i j‖^2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem traceScale (M : Fin 3 → Matrix2) (d : ℝ) :
    ‖traceRows (fun j => d • M j)‖^2 = d^2 * ‖traceRows M‖^2 := by
  have h : traceRows (fun j => d • M j) = d • traceRows M := by
    apply WithLp.ofLp_injective 2
    funext j
    exact smul_comm (Real.sqrt 2)⁻¹ d (M j.1 j.2.1 j.2.2)
  rw [h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

private theorem sixRows (B : Fin 6 → Matrix2) (U V : Fin 3 → Matrix2)
    (h₁ : B 0 = U 0) (h₂ : B 1 = U 1) (h₃ : B 2 = U 2)
    (h₄ : B 3 = V 0) (h₅ : B 4 = V 1) (h₆ : B 5 = V 2) :
    (∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖B l i j‖^2) =
       2 * ‖traceRows U‖^2 + 2 * ‖traceRows V‖^2 := by
  rw [traceSum,traceSum,Fin.sum_univ_six,Fin.sum_univ_three,Fin.sum_univ_three,
    h₁,h₂,h₃,h₄,h₅,h₆]
  ring

theorem signedOrthoRead (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := ASDGeometry.endPoint G side p hp
    let axis := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    ∀ (e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) q),
      (∀ i j, S.metricData.metric.tensor q (e (axis i)) (e (axis j)) =
        if i = j then 1 else 0) →
      ∀ F : ASDClosedGraph.TwoForm S.bundle,
      ‖readOriginalFullCurvature S F q‖ ^ 2 =
        ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2,
          ‖endMatrix S.bundle side p hp (F q ![e (axis (ASDGeometry.pairFirst l)),
            e (axis (ASDGeometry.pairSecond l))]) i j‖ ^ 2 := by
  classical
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro q axis e hGram F
  let E := S.bundle
  let g := S.metricData.metric
  let a := ASDAdjoint.AdjointModel
  let v (i : Fin 4) := e (axis i)
  let t := toNative g q
  let V := fun i => t.symm (v i)
  have hV : Orthonormal ℝ V := by
    rw [orthonormal_iff_ite]
    intro i j
    exact hGram i j
  let b := OrthonormalBasis.mk hV
    ((hV.linearIndependent.span_eq_top_of_card_eq_finrank'
      (PhysicalTensorReadout.physical_finrank g q).symm).ge)
  have hb (i : Fin 4) : t (b i) = v i := by
    have hh := congrFun (OrthonormalBasis.coe_mk hV
      ((hV.linearIndependent.span_eq_top_of_card_eq_finrank'
        (PhysicalTensorReadout.physical_finrank g q).symm).ge)) i
    exact (congrArg t hh).trans (t.apply_symm_apply _)
  let o : OrthonormalBasis (Fin 2) ℂ (E.Fiber q) := ⟨endUnitary E side p hp⟩
  have ho (j : Fin 2) : o j =
      (endUnitary E side p hp).symm (EuclideanSpace.basisFun (Fin 2) ℂ j) := by
    rw [EuclideanSpace.basisFun_apply]
    change o j = o.repr.symm (EuclideanSpace.single j 1)
    rw [← o.repr_self,LinearIsometryEquiv.symm_apply_apply]
  let coeff := ASDDomains.coefficientBasis
  let reader := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E)
    (p := 2) a g q coeff
  have hRead : readOriginalFullCurvature S F q = reader (F q).toContinuousMultilinearMap :=
    unweighted_tensor_readout coeff g (fun z => (F z).toContinuousMultilinearMap) q
  calc
    _ = ∑ d : Fin 2 → Fin 4, ‖F q (v ∘ d)‖ ^ 2 := by
      rw [hRead]
      have h := CFCMetricReadout.originalTensorReadout_norm_sq a g q coeff b
        (F q).toContinuousMultilinearMap
      have hv : v = fun i => toNative g q (b i) := funext fun i => (hb i).symm
      rw [hv]
      exact h
    _ = 2 * ∑ l : Fin 6, ‖F q ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]‖ ^ 2 :=
      double_pair_sum (F q) v
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      let T := F q ![v (ASDGeometry.pairFirst l),v (ASDGeometry.pairSecond l)]
      refine (frobenius_sum o T).symm.trans ?_
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ho,endMatrix_entry E side p hp,endUnitary_apply E side p hp]

theorem actualTimedGradient (P : CobordismPerturbations.Data K)
    (V : ∀ e, SmoothGradientOutput ν (P.family e)) (hν : 0 < ν)
    (hP : ∀ e, SeriesAnalyticGoal (P.family e)) (side : Bool) (r : ℝ)
    (A : SmoothConnection (ASDGeometry.endKnot (K := K) side)) (b : EndBase K side)
    (v : TangentSpace (𝓡 3) b) :
    P.normalizedGradient ν V side r A b v =
      (2 * Real.pi^2) • ((V side).gradient (timePath P side r) A).val b v := by
  have hn : (ν : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hν)
  obtain ⟨-,ha,hs,-⟩ :=
    OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity.{0}
      (P.family side) (hP side) hn (V side) A
  unfold timePath CobordismPerturbations.Data.normalizedGradient
  rw [ha,hs,hs]
  simp only [Pi.add_apply,Pi.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    smul_add]

theorem signedLiftEquivalence (S : ASDSetup.Raw.{u} disk ν omega)
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (hν : 0 < ν) (hP : ∀ e, SeriesAnalyticGoal (P.family e))
    (a : ActualCore S) (R : EndRestrictionOutput S (coreConnection S a))
    (W : ASDClosedGraph.TwoForm S.bundle) :
    LiftRepresents S P V (coreConnection S a) R W ↔
      actualTimedLift S P.family V (timePath P) (coreConnection S a) R W := by
  unfold LiftRepresents actualTimedLift
  simp only [actualTimedGradient P V hν hP]

theorem signedSliceIdentities (S : ASDSetup.Raw.{u} disk ν omega)
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e))
    (hν : 0 < ν) (hS : S.GeometryConditions) (hP : ∀ e, SeriesAnalyticGoal (P.family e))
    (a : ActualCore S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (R : EndRestrictionOutput S (coreConnection S a)) (F W : ASDClosedGraph.TwoForm S.bundle)
    (ha : sameNativeSmoothPrototype S a A F)
    (hw : LiftRepresents S P V (coreConnection S a) R W) :
    exactForcedFrameRows S P V a R F W := by
  let G := S.completion
  let E := S.bundle
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro side c hC t ht b Z q
  let r : Completion.PositiveTime := ⟨t, lt_trans (zero_lt_one : (0:ℝ) < 1) ht⟩
  let p := sliceParameter side r b
  let hp := slice_off_axis G side r b
  let y := endSlice G side r b
  have hq : q = y := by
    apply Subtype.ext
    refine (hC.1 (endTimeCylinder K side (t,b))).trans ?_
    simp only [canonicalEndPoint,endTimeCylinder,dite_eq_left ht]
    rfl
  rw [hq]
  let k := ASDGeometry.endKnot (K := K) side
  let cone := patchedConeFrame k (ν : ℝ) 1 b
  let eTime := ASDGeometry.endVector G side p hp (0, ASDGeometry.endTimeSign side)
  let eSpace := fun j : Fin 3 => ASDGeometry.endVector G side p hp
    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : EndBase K side → UnitS3) b (cone j), 0)
  let grad := fun j : Fin 3 => ((V side).gradient (timePath P side t) Z).val b (cone j)
  let d := 2 * Real.pi ^ 2
  let mat := endMatrix E side p hp
  let TF := fun j : Fin 3 => mat (F y ![eTime,eSpace j])
  let SF := fun j : Fin 3 => complementCurvature k Z.val b
    (cone (coneHodgeFirst j)) (cone (coneHodgeSecond j))
  have hR : EndRestrictionRelation S A.val.val side r Z := by
    rw [ha.1]
    exact R.equation side r ht
  have hF (i j : Fin 3) : mat (F y ![eSpace i,eSpace j]) =
      complementCurvature k Z.val b (cone i) (cone j) :=
    originalFullSliceCartan S A F ha.2.1 side r Z hR b (cone i) (cone j)
  have hr := OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows.the_original_perturbed_end_self_dual_residual_reads_its_actual_signed_rows
    S P V hS (coreConnection S a) R F W hw side p ht hp
  have hWT (j : Fin 3) : mat (W y ![eTime,eSpace j]) = d • grad j := by
    let U := endUnitary E side p hp
    let B := EuclideanSpace.basisFun (Fin 2) ℂ
    apply Matrix.ext
    intro l m
    have he := congrArg (fun z : SU2Model => z l) (hr.1 j (U.symm (B m)))
    change ASDReference.endCoefficient E side y
      (ASDAdjoint.AdjointFiber.toEnd _ (W y ![eTime,eSpace j]) (U.symm (B m))) l =
      ∑ i : Fin 2, P.normalizedGradient ν V side t Z b (cone j) l i *
        ASDReference.endCoefficient E side y (U.symm (B m)) i at he
    change endMatrix E side p hp _ l m = (d • grad j) l m
    rw [endMatrix_entry E side p hp]
    rw [actualTimedGradient P V hν hP] at he
    have hc : ASDReference.endCoefficient E side y (U.symm (B m)) = B m :=
      (endUnitary_apply E side p hp _).trans (U.apply_symm_apply _)
    simp only [hc] at he
    simp [B,grad,d,EuclideanSpace.basisFun_apply,PiLp.single_apply,mul_ite] at he ⊢
    exact he
  have hWS (i j : Fin 3) : mat (W y ![eSpace i,eSpace j]) = 0 := by
    apply Matrix.ext
    intro l m
    change endMatrix E side p hp _ l m = (0 : ℂ)
    rw [endMatrix_entry E side p hp]
    exact congrArg (fun z : SU2Model => z l) (hr.2.1 i j _)
  obtain ⟨e,hFrame,hGram,hOrient⟩ :=
    OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame
      S hS side p ht hp
  let axis (i : Fin 4) := e (EuclideanSpace.single i 1)
  have ht' : axis 0 = eTime := hFrame 0
  have hs' (i : Fin 3) : axis i.succ = eSpace i := hFrame i.succ
  let B := fun (C : ASDClosedGraph.TwoForm E) (l : Fin 6) =>
    mat (C y ![axis (ASDGeometry.pairFirst l),axis (ASDGeometry.pairSecond l)])
  have hNorm (C : ASDClosedGraph.TwoForm E) :
      ‖readOriginalFullCurvature S C y‖^2 = ∑ l : Fin 6, ∑ i : Fin 2, ∑ j : Fin 2, ‖B C l i j‖^2 :=
    signedOrthoRead S side p hp e hGram C
  let plus := ASDClosedGraph.selfDualPart E S.metricData.metric W
  have hHodge :=
    (OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms
      S hν hS W).1 y e hGram hOrient
  have hSelf (l : Fin 6) : B plus l =
      (1/2 : ℝ) • (B W l + B W (ASDGeometry.complementaryPair l)) := by
    let bf (l : Fin 6) := W y ![axis (ASDGeometry.pairFirst l),axis (ASDGeometry.pairSecond l)]
    have h : plus y ![axis (ASDGeometry.pairFirst l),axis (ASDGeometry.pairSecond l)] =
        (1/2 : ℝ) • (bf l + bf (ASDGeometry.complementaryPair l)) := by
      change ((1/2 : ℝ) • (W y + ASDGeometry.hodgeAt G S.metricData.metric y (W y)))
        ![axis (ASDGeometry.pairFirst l),axis (ASDGeometry.pairSecond l)] = _
      simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply]
      exact congrArg (fun z => (1/2 : ℝ) • (bf l + z)) (hHodge l)
    exact (congrArg mat h).trans (by rw [map_smul,map_add])
  have htW (j : Fin 3) : B W (Fin.castAdd 3 j) = d • grad j := by
    have h : B W (Fin.castAdd 3 j) = mat (W y ![axis 0,axis j.succ]) := by fin_cases j <;> rfl
    rw [h, ht', hs', hWT]
  have hsW (j : Fin 3) : B W (Fin.natAdd 3 j) = 0 := by
    have h : B W (Fin.natAdd 3 j) =
        mat (W y ![axis (coneHodgeFirst j).succ,axis (coneHodgeSecond j).succ]) := by fin_cases j <;> rfl
    rw [h,hs',hs',hWS]
  have htF (j : Fin 3) : B F (Fin.castAdd 3 j) = TF j := by
    have h : B F (Fin.castAdd 3 j) = mat (F y ![axis 0,axis j.succ]) := by fin_cases j <;> rfl
    rw [h, ht',hs']
  have hsF (j : Fin 3) : B F (Fin.natAdd 3 j) = SF j := by
    have h : B F (Fin.natAdd 3 j) =
        mat (F y ![axis (coneHodgeFirst j).succ,axis (coneHodgeSecond j).succ]) := by fin_cases j <;> rfl
    rw [h,hs',hs',hF]
  let D := fun j => (d/2) • grad j
  have htP (j : Fin 3) : B plus (Fin.castAdd 3 j) = D j := by
    have he : ASDGeometry.complementaryPair (Fin.castAdd 3 j) = Fin.natAdd 3 j := by fin_cases j <;> rfl
    rw [hSelf,he,htW,hsW,add_zero,smul_smul,show (1/2:ℝ)*d = d/2 by ring]
  have hsP (j : Fin 3) : B plus (Fin.natAdd 3 j) = D j := by
    have he : ASDGeometry.complementaryPair (Fin.natAdd 3 j) = Fin.castAdd 3 j := by fin_cases j <;> rfl
    rw [hSelf,he,htW,hsW,zero_add,smul_smul,show (1/2:ℝ)*d = d/2 by ring]
  constructor
  · change ‖readOriginalFullCurvature S plus y‖^2 = d^2 * ‖traceRows grad‖^2
    rw [hNorm,sixRows (B plus) D D (htP 0) (htP 1) (htP 2) (hsP 0) (hsP 1) (hsP 2)]
    unfold D
    rw [traceScale]
    ring
  · change ‖readOriginalFullCurvature S F y‖^2 / 2 = ‖traceRows SF‖^2 + ‖traceRows TF‖^2
    rw [hNorm,sixRows (B F) TF SF (htF 0) (htF 1) (htF 2) (hsF 0) (hsF 1) (hsF 2)]
    ring

def ActualSignedSliceNormOnTheSameCore : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (P : CobordismPerturbations.Data K) (V : ∀ e, SmoothGradientOutput ν (P.family e)),
    0 < ν → S.GeometryConditions →
    (∀ e, SeriesAnalyticGoal (P.family e)) →
    ∀ a : ActualCore S,
    (∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (R : EndRestrictionOutput S (coreConnection S a))
        (F W : ASDClosedGraph.TwoForm S.bundle),
        sameNativeSmoothPrototype S a A F ∧
        LiftRepresents S P V (coreConnection S a) R W) ∧
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (R : EndRestrictionOutput S (coreConnection S a))
      (F W : ASDClosedGraph.TwoForm S.bundle),
      sameNativeSmoothPrototype S a A F →
      (LiftRepresents S P V (coreConnection S a) R W ↔
        actualTimedLift S P.family V (timePath P) (coreConnection S a) R W) ∧
      (LiftRepresents S P V (coreConnection S a) R W →
        exactForcedFrameRows S P V a R F W)

theorem the_original_signed_slice_norm_reads_the_actual_spatial_and_temporal_rows :
    ActualSignedSliceNormOnTheSameCore.{u} := by
  intro K disk ν omega S P V hν hS hP a
  constructor
  · obtain ⟨A,H,hA⟩ := actual_core_smooth_cartan_reads_the_same_weak_row S a
    obtain ⟨_,_,_,hall⟩ :=
      OriginalASDPerturbedCoreHasItsActualCartanCurvatureAndSignedLift.the_original_perturbed_core_has_its_actual_cartan_curvature_and_signed_lift
        S P V hS
    obtain ⟨R,F,W,hF,hW,-⟩ := hall a
    have hh := hA.2.1
    rw [hA.1] at hh
    have he := curvature_unique S.bundle (coreConnection S a) H F hh hF
    exact ⟨A,R,F,W,he ▸ hA,hW⟩
  · intro A R F W ha
    exact ⟨signedLiftEquivalence S P V hν hP a R W,
      signedSliceIdentities S P V hν hS hP a A R F W ha⟩


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``originalFullSliceCartan
  let some (.thmInfo info) := env.find? decl | throwError "B3019 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``coordinate_cartan_of_germs, 12),
    (``smooth_test_through, 2),
    (``end_slice_derivative, 5),
    (``endMatrix_entry, 5),
    (``spatialTestFields, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3019 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3019_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3019 unexpected axioms {decl} {axs}"
  logInfo m!"B3019_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``signedOrthoRead
  let some (.thmInfo info) := env.find? decl | throwError "B3019 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``double_pair_sum, 2),
    (``frobenius_sum, 2),
    (``unweighted_tensor_readout, 4),
    (``endMatrix_entry, 5)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3019 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3019_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3019 unexpected axioms {decl} {axs}"
  logInfo m!"B3019_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``actualTimedGradient
  let some (.thmInfo info) := env.find? decl | throwError "B3019 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyGradientKeepsItsActualFiniteLinearity.actualGradientKeepsItsActualFiniteLinearity, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3019 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3019_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3019 unexpected axioms {decl} {axs}"
  logInfo m!"B3019_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``signedLiftEquivalence
  let some (.thmInfo info) := env.find? decl | throwError "B3019 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``actualTimedGradient, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3019 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3019_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3019 unexpected axioms {decl} {axs}"
  logInfo m!"B3019_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``signedSliceIdentities
  let some (.thmInfo info) := env.find? decl | throwError "B3019 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``originalFullSliceCartan, 12),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndSelfDualResidualReadsItsActualSignedRows.the_original_perturbed_end_self_dual_residual_reads_its_actual_signed_rows, 15),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndsHaveTheirActualSignedPhysicalFrame.the_original_perturbed_ends_have_their_actual_signed_physical_frame, 8),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms.the_same_original_metric_hodge_respects_its_physical_frames_and_orbifold_two_forms, 7),
    (``signedOrthoRead, 10),
    (``actualTimedGradient, 6)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3019 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3019_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3019 unexpected axioms {decl} {axs}"
  logInfo m!"B3019_STD3 {decl} {axs}"


open Lean in
run_cmd do
  let env ← getEnv
  let decl := ``the_original_signed_slice_norm_reads_the_actual_spatial_and_temporal_rows
  let some (.thmInfo info) := env.find? decl | throwError "B3019 theorem absent {decl}"
  let edges : List (Name × Nat) := [(``KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces.actual_core_smooth_cartan_reads_the_same_weak_row, 6),
    (``KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualCartanCurvatureAndSignedLift.the_original_perturbed_core_has_its_actual_cartan_curvature_and_signed_lift, 8),
    (``curvature_unique, 6),
    (``signedLiftEquivalence, 9),
    (``signedSliceIdentities, 12)]
  for (head, minimum) in edges do
    let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
      throwError "B3019 missing original applied proof head {decl} {head} {minimum}"
    logInfo m!"B3019_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
  let axs ← Lean.collectAxioms decl
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "B3019 unexpected axioms {decl} {axs}"
  logInfo m!"B3019_STD3 {decl} {axs}"

#print axioms the_original_signed_slice_norm_reads_the_actual_spatial_and_temporal_rows
end KnotHolonomy.ProofExecution20261113.OriginalSignedSliceNormReadsTheActualSpatialAndTemporalRows
