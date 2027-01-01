import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import KnotHolonomy.ContractRevision20261020.NativeEndReferenceCalculus
import KnotHolonomy.ContractRevision20261028.EndpointIndexContracts
import Mathlib.Tactic

set_option maxHeartbeats 8000000

/-! GG13 production PREFIX, not the whole actual native-boundary constructor.
The original same S, hS.ends, hAb boundary flatness/Cartan and parallel-reduction
laws are retained. The all-axis limit argument below works on full native E3
and every fixed tangent-slot pair. It is NOT a new SOURCE assumption that an
arbitrary field is the actual native reference curvature. Constructing and
binding that precise native smooth coefficient remains explicit unfinished
work. No solution a, hReduction, rate or global four-dimensional flatness.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open scoped Topology ContDiff Manifold
open Set Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ContractRevision20261020

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- This is the original boundary reference, not a new flatness premise. -/
theorem original_boundary_flat
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool) :
    KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.IsFlat (S.boundary side) :=
  (hAb side).1

/-- The original early end equation is reused without choosing a solution. -/
theorem original_reference_endCondition (hS : S.GeometryConditions) :
    ASDReference.EndReferenceCondition S.bundle S.boundary S.reference := hS.ends

/-- The same original boundary is Cartan-valued in every physical tangent. -/
theorem original_boundary_Cartan
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot side))
    (v : TangentSpace (𝓡 3) p) :
    ∃ t : ℝ, (S.boundary side).val p v = t • BoundaryModel.generator :=
  (hAb side).2 p v

/-- Same reference pullback, ALL tangent pairs, on any actual regular native map.
The later native chart supplies its own actual f,U and matching, not hFlat. -/
theorem original_boundary_pullback_flat
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P → KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot side))
    (U : Set P) (hU : IsOpen U)
    (hf : ContMDiffOn (𝓘(ℝ,P)) (𝓡 3) ∞ f U)
    (z : P) (hz : z ∈ U) (v w : P) :
    matrixFormCurvature (coordinatePullback (𝓡 3) (S.boundary side).val f) z v w = 0 :=
  NativeFlatBoundaryCurvature.originalFlatBoundary_coordinatePullback_curvature
    (S.boundary side) (original_boundary_flat S hAb side) f U hU hf z hz v w

/-- The Cartan line/root splitting is parallel in the ORIGINAL reference law;
this statement does not turn parallel reduction into 4D flatness. -/
theorem original_parallelReduction (hS : S.GeometryConditions) :
    ASDReference.ParallelReduction S.bundle S.normalReduction S.ambientReference :=
  hS.parallelReduction

/-- A fixed unit transverse basis vector in the genuine Euclidean native model. -/
def transverseBasis : NativeE 3 := EuclideanSpace.basisFun (Fin 3) ℝ 0

@[simp] theorem transverseBasis_zero : transverseBasis 0 = 1 := by
  simp [transverseBasis]

def offAxis (x : NativeE 3) : Prop := x 0 ≠ 0 ∨ x 1 ≠ 0

def axisApproach (x : NativeE 3) (n : ℕ) : NativeE 3 :=
  x + (1 / ((n : ℝ) + 1)) • transverseBasis

/-- No native axis point is removed: approach it by actual off-axis points. -/
theorem axisApproach_offAxis (x : NativeE 3) (hx : x 0 = 0) (n : ℕ) :
    offAxis (axisApproach x n) := by
  left
  have hp : 0 < (1 : ℝ) / ((n : ℝ) + 1) := div_pos (by norm_num) (by positivity)
  have he : axisApproach x n 0 = 1 / ((n : ℝ) + 1) := by
    change x 0 + (1 / ((n : ℝ) + 1)) * transverseBasis 0 = _
    rw [hx, transverseBasis_zero]
    ring
  rw [he]
  exact ne_of_gt hp

theorem axisApproach_tendsto (x : NativeE 3) :
    Tendsto (axisApproach x) atTop (𝓝 x) := by
  have hs : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  have ht := hc.add (hs.smul_const transverseBasis)
  change Tendsto (fun n : ℕ => x + (1 / ((n : ℝ) + 1)) • transverseBasis)
    atTop (𝓝 x)
  simpa only [zero_smul, add_zero] using ht

/-- Continuous full-native curvature coefficients cannot acquire an axis term.
This is an internal extension theorem, not a hypothesis added to the SOURCE.
The actual reference coefficient identification/continuity still has its own
uncompleted producer obligation; no completed GG13Data is declared here. -/
theorem continuous_zero_of_offAxis
    {V : Type*} [NormedAddCommGroup V]
    (F : NativeE 3 → V) (hF : Continuous F)
    (hzero : ∀ x, offAxis x → F x = 0) : ∀ x, F x = 0 := by
  intro x
  by_cases hx : x 0 ≠ 0
  · exact hzero x (Or.inl hx)
  · have hx0 : x 0 = 0 := not_ne_iff.mp hx
    have ht := hF.continuousAt.tendsto.comp (axisApproach_tendsto x)
    have he : (fun n : ℕ => F (axisApproach x n)) = fun _ => 0 := by
      funext n
      exact hzero _ (axisApproach_offAxis x hx0 n)
    change Tendsto (fun n : ℕ => F (axisApproach x n)) atTop (𝓝 (F x)) at ht
    rw [he] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

/-- The extension tests EVERY pair independently, not only transverse entries. -/
theorem continuous_curvature_zero_all_slots
    {V : Type*} [NormedAddCommGroup V]
    (C : NativeE 3 → NativeE 3 → NativeE 3 → V)
    (hC : ∀ v w, Continuous (fun x => C x v w))
    (hzero : ∀ x, offAxis x → ∀ v w, C x v w = 0) :
    ∀ x v w, C x v w = 0 := by
  intro x v w
  exact continuous_zero_of_offAxis (fun y => C y v w) (hC v w)
    (fun y hy => hzero y hy v w) x


/-! Exact selected full-native connection prefix.  The coefficient below is
chosen only from the ORIGINAL hS.coverConnection, never from a desired flat
connection premise.  This supplies the actual smooth full-chart operator.
The native Cartan equality proving its strict-tail zero remains unfinished. -/
open ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

abbrev ActualModelEnd := AdjointModel →L[ℝ] AdjointModel
abbrev ActualCoverCoefficients := Model 4 → Model 4 →L[ℝ] ActualModelEnd

-- Pin the canonical nested CLM instances explicitly, rather than repeatedly
-- searching the same deep instance diamond at actual full-operator limits.
local instance actualEndNormedGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualEndNormedSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
local instance actualOneNormedGroup : NormedAddCommGroup (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualOneNormedSpace : NormedSpace ℝ (Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace
local instance actualTwoNormedGroup : NormedAddCommGroup
    (Model 4 →L[ℝ] Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualTwoNormedSpace : NormedSpace ℝ
    (Model 4 →L[ℝ] Model 4 →L[ℝ] ActualModelEnd) :=
  ContinuousLinearMap.toNormedSpace

/-- Immutable choice from the original SAME-S compatibility. -/
def actualReferenceCoverCoefficients (hS : S.GeometryConditions)
    (p : Completion.Surface d) : ActualCoverCoefficients :=
  Classical.choose (hS.coverConnection p)

theorem actualReferenceCoverCoefficients_condition (hS : S.GeometryConditions)
    (p : Completion.Surface d) :
    CoverConnectionCondition S.bundle (S.atlas.charts p) S.adjoint
      S.reference.val.val S.nativeAdjoint (actualReferenceCoverCoefficients S hS p) :=
  Classical.choose_spec (hS.coverConnection p)

theorem actualReferenceCoverCoefficients_smooth (hS : S.GeometryConditions)
    (p : Completion.Surface d) :
    ContDiffOn ℝ ∞ (actualReferenceCoverCoefficients S hS p)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :=
  (actualReferenceCoverCoefficients_condition S hS p).1

theorem actualReferenceCoverCoefficients_skew (hS : S.GeometryConditions)
    (p : Completion.Surface d) (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v : Model 4) (a b : AdjointModel) :
    inner ℝ (actualReferenceCoverCoefficients S hS p z v a) b +
      inner ℝ a (actualReferenceCoverCoefficients S hS p z v b) = 0 :=
  (actualReferenceCoverCoefficients_condition S hS p).2.1 z hz v a b

/-- Literal endomorphism commutator, not a separately supplied tensor. -/
def actualModelCommutator : ActualModelEnd →L[ℝ] ActualModelEnd →L[ℝ] ActualModelEnd :=
  ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel -
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip

def actualCoverCurvatureOperator (B : ActualCoverCoefficients) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] ActualModelEnd :=
  fderiv ℝ B z - (fderiv ℝ B z).flip + actualModelCommutator.bilinearComp (B z) (B z)

theorem actualCoverCurvatureOperator_apply (B : ActualCoverCoefficients)
    (z v w : Model 4) :
    actualCoverCurvatureOperator B z v w = fderiv ℝ B z v w - fderiv ℝ B z w v +
      (B z v).comp (B z w) - (B z w).comp (B z v) := by
  change fderiv ℝ B z v w - fderiv ℝ B z w v +
    ((B z v).comp (B z w) - (B z w).comp (B z v)) = _
  abel

theorem actualCoverCurvatureOperator_self (B : ActualCoverCoefficients)
    (z v : Model 4) : actualCoverCurvatureOperator B z v v = 0 := by
  rw [actualCoverCurvatureOperator_apply]
  abel

private theorem actualFlip_contDiff (P Q R : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup R] [NormedSpace ℝ R] :
    ContDiff ℝ ∞ (fun A : P →L[ℝ] Q →L[ℝ] R => A.flip) := by
  apply IsBoundedLinearMap.contDiff
  refine { map_add := fun A D => ContinuousLinearMap.flip_add A D
           map_smul := fun c A => ContinuousLinearMap.flip_smul c A
           bound := ⟨1, zero_lt_one, ?_⟩ }
  intro A
  simp only [ContinuousLinearMap.opNorm_flip, one_mul, le_refl]

private theorem actualModelCommutator_contDiff :
    ContDiff ℝ ∞ (fun A : Model 4 →L[ℝ] ActualModelEnd =>
      actualModelCommutator.bilinearComp A A) := by
  have h₁ : ContDiff ℝ ∞ (fun A : Model 4 →L[ℝ] ActualModelEnd =>
      actualModelCommutator.comp A) := contDiff_const.clm_comp contDiff_id
  have h₂ := (actualFlip_contDiff (Model 4) ActualModelEnd ActualModelEnd).comp h₁
  have h₃ := h₂.clm_comp contDiff_id
  exact (actualFlip_contDiff (Model 4) (Model 4) ActualModelEnd).comp h₃

/-- Every full-source axis point is included in the smooth actual operator. -/
theorem actualReferenceCoverCurvature_smooth (hS : S.GeometryConditions)
    (p : Completion.Surface d) :
    ContDiffOn ℝ ∞
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p))
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) := by
  let B := actualReferenceCoverCoefficients S hS p
  let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart
  have hU : IsOpen U := (S.atlas.charts p).uniformizing_open
  have hB : ContDiffOn ℝ ∞ B U := actualReferenceCoverCoefficients_smooth S hS p
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) U := hB.fderiv_of_isOpen hU (by simp)
  have hflip := (actualFlip_contDiff (Model 4) (Model 4) ActualModelEnd).comp_contDiffOn hDB
  exact (hDB.sub hflip).add (actualModelCommutator_contDiff.comp_contDiffOn hB)


/-! Actual original four-dimensional normal axis, coordinates 2 and 3.
This is the native geometric source used by GG13, not the prior generic
three-dimensional transverse extension. The original radius-preserving
normal cover is retained exactly. -/
open ASDGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem normalProjection_coordinates (z : Model 4) :
    normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;> simp [normalProjection, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem normalProjection_eq_zero_iff (z : Model 4) :
    normalProjection z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  rw [normalProjection_coordinates]
  constructor
  · intro h
    exact ⟨congrArg (fun v : Model 2 => v 0) h,
      congrArg (fun v : Model 2 => v 1) h⟩
  · rintro ⟨h2,h3⟩
    ext i
    fin_cases i <;> simp [h2,h3]

theorem normalProjection_normalUniformizingCoordinates (ν : ℕ) (z : Model 4) :
    normalProjection (normalUniformizingCoordinates ν z) =
      NormalCone.coverMap ν (normalProjection z) := by
  ext i
  fin_cases i <;> simp [normalProjection, normalUniformizingCoordinates,
    tangentialProjection, normalInclusion, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem actualNormalCover_eq_zero_iff (ν : ℕ) (z : Model 2) :
    NormalCone.coverMap ν z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [← NormalCone.coverMap_norm ν z, h, norm_zero]
  · intro h
    subst z
    simp [NormalCone.coverMap]

theorem normalUniformizingCoordinates_eq_self_of_axis (ν : ℕ) (z : Model 4)
    (hz : normalProjection z = 0) : normalUniformizingCoordinates ν z = z := by
  obtain ⟨h2,h3⟩ := (normalProjection_eq_zero_iff z).mp hz
  ext i
  fin_cases i <;> simp [normalUniformizingCoordinates, tangentialProjection,
    normalInclusion, hz, NormalCone.coverMap, EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply, h2,h3]

/-- The original codimension-two normal axis has dense complement. -/
theorem actualNormalComplement_dense : Dense {z : Model 4 | normalProjection z ≠ 0} := by
  let L : Submodule ℝ (Model 4) := LinearMap.ker normalProjection.toLinearMap
  have hproper : L ≠ ⊤ := by
    intro htop
    have he : normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
      change EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈ L
      rw [htop]
      trivial
    have h0 := congrArg (fun v : Model 2 => v 0) he
    norm_num [normalProjection_coordinates, EuclideanSpace.basisFun_apply] at h0
  have hinterior : interior (L : Set (Model 4)) = ∅ := by
    letI : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
      have hset : {x : ℝ | IsUnit x} = ({0} : Set ℝ)ᶜ := by
        ext x
        simp
      rw [hset]
      exact (inferInstance : NeBot (𝓝[≠] (0 : ℝ)))
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hproper (L.eq_top_of_nonempty_interior' ⟨z,hz⟩)
  exact (interior_eq_empty_iff_dense_compl.mp hinterior)

variable (G : Completion.Geometry d)

theorem actualUniformizingMap_surface_iff (ν : ℕ) (C : AdaptedNormalChart G)
    (z : Model 4) (hz : z ∈ uniformizingSource G ν C) :
    uniformizingMap G ν C z ∈ range (Completion.surfaceMap d) ↔ normalProjection z = 0 := by
  change C.chart (normalUniformizingCoordinates ν z) ∈ range (Completion.surfaceMap d) ↔ _
  rw [C.surface_iff _ hz, ← normalProjection_eq_zero_iff,
    normalProjection_normalUniformizingCoordinates, actualNormalCover_eq_zero_iff]

theorem actualOffAxisSource_eq (ν : ℕ) (C : AdaptedNormalChart G) :
    OffAxisSource (G := G) ν C = uniformizingSource G ν C ∩
      {z : Model 4 | normalProjection z ≠ 0} := by
  ext z
  constructor
  · rintro ⟨hz,hnot⟩
    exact ⟨hz, fun hn => hnot ((actualUniformizingMap_surface_iff G ν C z hz).mpr hn)⟩
  · rintro ⟨hz,hn⟩
    exact ⟨hz, fun hs => hn ((actualUniformizingMap_surface_iff G ν C z hz).mp hs)⟩

theorem actualUniformizingSource_subset_closure_offAxis (ν : ℕ) (C : AdaptedNormalChart G) :
    uniformizingSource G ν C ⊆ closure (OffAxisSource (G := G) ν C) := by
  rw [actualOffAxisSource_eq]
  exact actualNormalComplement_dense.open_subset_closure_inter (uniformizingSource_isOpen G ν C)


/-- The actual selected smooth operator cannot acquire a term on the actual
normal axis. Off-axis flatness is an internal outstanding Cartan obligation,
not a newly added original SOURCE premise and not a completed GG13Data. -/
theorem actualSelectedCurvature_zero_of_offAxis
    (hS : S.GeometryConditions) (p : Completion.Surface d)
    (hzero : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart,
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z.val = 0) :
    Set.EqOn (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p))
      (fun _ => 0)
      (uniformizingSource S.completion nu (S.atlas.charts p).chart) := by
  have heq : Set.EqOn
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p))
      (fun _ => 0)
      (OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :=
    fun z hz => hzero ⟨z,hz⟩
  exact heq.of_subset_closure
    (actualReferenceCoverCurvature_smooth S hS p).continuousOn continuousOn_const
    (fun _ hz => hz.1)
    (actualUniformizingSource_subset_closure_offAxis S.completion nu (S.atlas.charts p).chart)


open PositiveWeightSupply

/-- The ORIGINAL strict tail, not all of the four-dimensional chart. -/
def actualStrictTail (p : Completion.Surface d) : Set (Model 4) :=
  {z | z ∈ uniformizingSource S.completion nu (S.atlas.charts p).chart ∧
    1 < actualAttachedTime d
      (uniformizingMap S.completion nu (S.atlas.charts p).chart z)}

/-- The radius-preserving base cover is only used continuously at the axis. -/
theorem actualStrictTail_open (p : Completion.Surface d) : IsOpen (actualStrictTail S p) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  let C := S.atlas.charts p
  have hzU : normalUniformizingCoordinates nu z ∈ C.chart.chart.source := hz.1
  have hchart : ContinuousAt C.chart.chart (normalUniformizingCoordinates nu z) :=
    C.chart.chart.continuousOn.continuousAt (C.chart.chart.open_source.mem_nhds hzU)
  have hmap : ContinuousAt (uniformizingMap S.completion nu C.chart) z := by
    change ContinuousAt (C.chart.chart ∘ normalUniformizingCoordinates nu) z
    exact ContinuousAt.comp (f := normalUniformizingCoordinates nu) hchart
      (normalUniformizingCoordinates_continuous nu).continuousAt
  have htime := (actualAttachedTime_continuous d).continuousAt.comp hmap
  have ht : {y : Model 4 | 1 < actualAttachedTime d
      (uniformizingMap S.completion nu C.chart y)} ∈ 𝓝 z :=
    htime.eventually (Ioi_mem_nhds hz.2)
  exact inter_mem (C.uniformizing_open.mem_nhds hz.1) ht

/-- Density is restricted to the strict tail before taking a limit. -/
theorem actualStrictTail_subset_closure_offAxis (p : Completion.Surface d) :
    actualStrictTail S p ⊆ closure
      (actualStrictTail S p ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) := by
  have he : actualStrictTail S p ∩
      OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart =
      actualStrictTail S p ∩ {z : Model 4 | normalProjection z ≠ 0} := by
    rw [actualOffAxisSource_eq]
    ext z
    constructor
    · rintro ⟨hz, hu, hn⟩
      exact ⟨hz, hn⟩
    · rintro ⟨hz, hn⟩
      exact ⟨hz, hz.1, hn⟩
  rw [he]
  exact actualNormalComplement_dense.open_subset_closure_inter (actualStrictTail_open S p)

/-- Exact remaining Cartan consumer: only actual off-axis STRICT-TAIL zero
is needed. No global four-dimensional flatness is asserted or assumed.
The supplied hzero is an internal unfinished mathematical obligation, not
an additional original SOURCE input; this theorem alone does not complete GG13. -/
theorem actualSelectedCurvature_strictTail_all_slots
    (hS : S.GeometryConditions) (p : Completion.Surface d)
    (hzero : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart,
      1 < actualAttachedTime d
        (uniformizingMap S.completion nu (S.atlas.charts p).chart z.val) →
      actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z.val = 0)
    (z : Model 4) (hz : z ∈ actualStrictTail S p) (v w : Model 4) :
    actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p) z v w = 0 := by
  have heq : EqOn
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p))
      (fun _ => 0)
      (actualStrictTail S p ∩ OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :=
    fun y hy => hzero ⟨y,hy.2⟩ hy.1.2
  have hall : EqOn
      (actualCoverCurvatureOperator (actualReferenceCoverCoefficients S hS p))
      (fun _ => 0) (actualStrictTail S p) :=
    heq.of_subset_closure
      ((actualReferenceCoverCurvature_smooth S hS p).continuousOn.mono (fun _ hy => hy.1))
      continuousOn_const (fun _ hy => hy.1)
      (actualStrictTail_subset_closure_offAxis S p)
  have h := hall hz
  exact congrArg (fun T : Model 4 →L[ℝ] Model 4 →L[ℝ] ActualModelEnd => T v w) h


/-! Literal original boundary Cartan/root algebra. The real Hilbert colour
model and its normalized trace are unchanged. The +2i root action below
uses the original diag(i,-i), not an orientation convention chosen later
for outgoing Green flux or SOURCE's final numerical +1. -/
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Original boundary matrix with its actual original su(2) proof. -/
def actualBoundaryLieCoefficient (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) : su2 :=
  ⟨(S.boundary side).val p v, (S.boundary side).property.1 p v⟩

theorem original_generator_eq_H : BoundaryModel.generator = H := rfl

/-- The real-plus-complex orthogonal splitting of the SAME trace Hilbert fibre. -/
theorem boundaryColour_decomposition (p : HilbertSU2) :
    p = SU2HilbertTrace.diagonal p.fst + root p.snd := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [SU2HilbertTrace.diagonal, root]

theorem original_boundaryLie_diagonal
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) :
    ∃ t : ℝ, actualBoundaryLieCoefficient S side p v = toActual (SU2HilbertTrace.diagonal t) := by
  obtain ⟨t,ht⟩ := original_boundary_Cartan S hAb side p v
  refine ⟨t, ?_⟩
  apply Subtype.ext
  change (S.boundary side).val p v = toMatrix (SU2HilbertTrace.diagonal t)
  rw [toMatrix_diagonal, ← original_generator_eq_H]
  exact ht

theorem original_diagonal_adjoint_diagonal (t a : ℝ) :
    adjoint (toActual (SU2HilbertTrace.diagonal t)) (SU2HilbertTrace.diagonal a) = 0 := by
  rw [adjoint_eq_bracketCoordinates]
  simp [bracketCoordinates, SU2HilbertTrace.diagonal]

/-- All factors and signs are literal commutator coordinates. -/
theorem original_diagonal_adjoint_root (t : ℝ) (z : ℂ) :
    adjoint (toActual (SU2HilbertTrace.diagonal t)) (root z) =
      root ((2 : ℂ) * Complex.I * (t : ℂ) * z) := by
  rw [adjoint_eq_bracketCoordinates]
  simp [bracketCoordinates, SU2HilbertTrace.diagonal, root, mul_assoc]

/-- The actual original boundary coefficient kills the fixed Cartan line. -/
theorem original_boundary_adjoint_Cartan_zero
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) (a : ℝ) :
    adjoint (actualBoundaryLieCoefficient S side p v) (SU2HilbertTrace.diagonal a) = 0 := by
  obtain ⟨t,ht⟩ := original_boundaryLie_diagonal S hAb side p v
  rw [ht, original_diagonal_adjoint_diagonal]

/-- The SAME coefficient preserves the real root plane with exact +2i action. -/
theorem original_boundary_adjoint_root_action
    (hAb : EndpointIndexContracts.AbelianBoundary S) (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) side))
    (v : TangentSpace (𝓡 3) p) :
    ∃ t : ℝ, actualBoundaryLieCoefficient S side p v = toActual (SU2HilbertTrace.diagonal t) ∧
      ∀ z : ℂ, adjoint (actualBoundaryLieCoefficient S side p v) (root z) =
        root ((2 : ℂ) * Complex.I * (t : ℂ) * z) := by
  obtain ⟨t,ht⟩ := original_boundaryLie_diagonal S hAb side p v
  refine ⟨t,ht,?_⟩
  intro z
  rw [ht, original_diagonal_adjoint_root]

/-- Explicit ordered root basis: (1,i), not its reversed orientation. -/
theorem original_root_basis_rotation :
    adjoint (toActual (SU2HilbertTrace.diagonal 1)) (root 1) = (2 : ℝ) • root Complex.I ∧
      adjoint (toActual (SU2HilbertTrace.diagonal 1)) (root Complex.I) = (-2 : ℝ) • root 1 := by
  constructor
  all_goals
    rw [original_diagonal_adjoint_root]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [root]
    · apply Complex.ext <;> simp [root, Complex.mul_re, Complex.mul_im]

/-- Record the original invariant metric without replacing it by raw trace. -/
theorem original_Cartan_root_metric (a : ℝ) (z : ℂ) :
    inner ℝ (SU2HilbertTrace.diagonal a) (root z) = 0 ∧
      ‖SU2HilbertTrace.diagonal a‖ = ‖a‖ ∧ ‖root z‖ = ‖z‖ :=
  ⟨diagonal_root_orthogonal a z, norm_diagonal a, norm_root z⟩

theorem original_colour_trace_factor (p q : HilbertSU2) :
    inner ℝ p q = -(1 / 2 : ℝ) * (Matrix.trace (toMatrix p * toMatrix q)).re :=
  inner_eq_neg_half_trace p q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.original_boundary_pullback_flat
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.continuous_zero_of_offAxis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.continuous_curvature_zero_all_slots

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualReferenceCoverCoefficients_condition
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualReferenceCoverCurvature_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualNormalComplement_dense
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualUniformizingSource_subset_closure_offAxis
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualSelectedCurvature_zero_of_offAxis

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualStrictTail_open
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.actualSelectedCurvature_strictTail_all_slots

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.original_boundaryLie_diagonal
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.original_boundary_adjoint_root_action
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.original_root_basis_rotation
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13.original_colour_trace_factor
