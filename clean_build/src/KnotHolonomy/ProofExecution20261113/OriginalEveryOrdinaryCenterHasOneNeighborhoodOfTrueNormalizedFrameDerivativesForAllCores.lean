import KnotHolonomy.ProofExecution20261113.OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private complementFrameDomain_cover from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalTheActualNormalizedLoopColumnsReadTheSameReferenceAndEveryCoreIncrement
open OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates
set_option maxHeartbeats 67000000
set_option maxRecDepth 55000
set_option synthInstance.maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryCenterHasOneNeighborhoodOfTrueNormalizedFrameDerivativesForAllCores

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Choose the normalizing frame independently of the ordinary chart.
The inner cutoff is used only to place the center inside the plateau
of the outer one, whose full closed support stays in both domains. -/
private theorem compact_plateau_at_center
    (S : ASDSetup.Raw.{u} disk ν omega) (a : P S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ (b : P S) (ζ : P S → ℝ),
      HasCompactSupport ζ ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ ∧
      tsupport ζ ⊆ (extChartAt (𝓡 4) a).source ∩ complementFrameDomain S.bundle b ∧
      a ∈ interior {q | ζ q = 1} := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp
    (complementFrameDomain_cover S.bundle (Set.mem_univ a))
  let c := extChartAt (𝓡 4) a
  let D : Set (P S) := c.source ∩ complementFrameDomain S.bundle b
  have hD : IsOpen D :=
    (isOpen_extChartAt_source (I := 𝓡 4) a).inter
      (complementFrameDomain_open S.bundle b)
  have ha : a ∈ D := ⟨mem_extChartAt_source a, hb⟩
  have hsub : ({a} : Set (P S)) ⊆ D :=
    Set.singleton_subset_iff.mpr ha
  obtain ⟨ζ, ψ, hcompact, _, hsmooth, _, hζ, hψ, hone⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs
      S.completion {a} D isCompact_singleton hD hsub
  have hψa : ψ a = 1 := hone a (Set.mem_singleton a)
  have hmem : a ∈ Function.support ψ := by
    show ψ a ≠ 0
    rw [hψa]
    exact one_ne_zero
  have hclosed : a ∈ tsupport ψ := subset_closure hmem
  exact ⟨b, ζ, hcompact, hsmooth, hζ, (hψ hclosed).2⟩

/-- Verify the self-duality condition in the actual Hodge convention.
Both raised indices are evaluated on the zero alternating tensor. -/
private theorem zero_form_is_self_dual
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    ∀ q : P S,
      ASDGeometry.hodgeAt S.completion S.metricData.metric q
        ((0 : ASDGeometry.TwoForm S.completion) q) =
        (0 : ASDGeometry.TwoForm S.completion) q := by
  let := S.completion.ambientCharts
  intro q
  apply ContinuousAlternatingMap.ext
  intro v
  simp [ASDGeometry.hodgeAt, ASDGeometry.raisedCoefficient,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smulRight_apply]

/-- The projection is smooth for the single vector-space model used
by the parameter domain. No restriction in time is needed here. -/
private theorem inverse_chart_family
    (S : ASDSetup.Raw.{u} disk ν omega) (a : P S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let c := extChartAt (𝓡 4) a
    ContMDiffOn 𝓘(ℝ, Z × ℝ) (𝓡 4) ∞
      (fun z : Z × ℝ => c.symm z.1) (c.target ×ˢ Set.univ) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro c
  have hfst : ContDiff ℝ ∞ (Prod.fst : Z × ℝ → Z) := contDiff_fst
  have hproj : ContMDiffOn 𝓘(ℝ, Z × ℝ) 𝓘(ℝ, Z) ∞
      (Prod.fst : Z × ℝ → Z) (c.target ×ˢ Set.univ) :=
    hfst.contMDiff.contMDiffOn
  have hmaps : c.target ×ˢ (Set.univ : Set ℝ) ⊆ Prod.fst ⁻¹' c.target := by
    intro z hz
    exact hz.1
  exact (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a).comp hproj hmaps

/-- Construct an auxiliary atom at this center. The one loop returns its
base at every time. Its test and two-form vanish, and its only purpose
is to supply a domain for the frame identities. -/
private theorem local_constant_loop
    (S : ASDSetup.Raw.{u} disk ν omega) (a : P S) :
    ∃ X : Atom S, X.arity = 1 ∧ X.baseChart = a ∧
      a ∈ interior {q | X.ζ q = 1} := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨b, ζ, hcompact, hsmooth, hsub, ha⟩ :=
    compact_plateau_at_center S a
  let c := extChartAt (𝓡 4) a
  let T : Set (Z × ℝ) := c.target ×ˢ Set.univ
  let Q := fun (_ : Fin 1) (z : Z × ℝ) => c.symm z.1
  have hopen : IsOpen c.target := isOpen_extChartAt_target a
  have htime : IsOpen T := hopen.prod isOpen_univ
  have hcover : c.target ×ˢ Icc (0 : ℝ) 1 ⊆ T := by
    intro z hz
    exact ⟨hz.1, Set.mem_univ z.2⟩
  have hzero : ASDAdjoint.modelMatrix (0 : ASDAdjoint.AdjointModel) =
      (0 : Matrix2) := by
    funext i j
    rfl
  have hread : ∀ q ∈ tsupport ζ, q ∈ c.source ∧ c q ∈ c.target := by
    intro q hq
    have hsource : q ∈ c.source := (hsub hq).1
    exact ⟨hsource, c.map_source hsource⟩
  have hbase : ∀ q ∈ tsupport ζ, ∀ i t, Q i (c q, t) = q := by
    intro q hq i t
    exact c.left_inv (hread q hq).1
  have hframe : tsupport ζ ⊆ complementFrameDomain S.bundle b := by
    intro q hq
    exact (hsub hq).2
  let X : Atom S := {
    arity := 1
    baseChart := a
    frameChart := b
    ζ := ζ
    η := 0
    Φ := fun _ => 0
    Φambient := fun _ => 0
    parameterOpen := c.target
    parameterTimeOpen := T
    Q := Q
    parameter_isOpen := hopen
    time_isOpen := htime
    time_covers_core := hcover
    stableΦ := by
      intro z
      rfl
    smoothΦ := contDiff_const
    equivariantΦ := by
      intro g z
      change ASDAdjoint.modelMatrix 0 =
        (g : Matrix2) * ASDAdjoint.modelMatrix 0 * (g⁻¹ : SU2)
      rw [hzero, mul_zero, zero_mul]
    compactζ := hcompact
    smoothζ := hsmooth
    selfDualη := zero_form_is_self_dual S
    smoothη := by
      intro d index
      exact contDiffOn_const
    support_reads := hread
    smoothQ := by
      intro i
      exact inverse_chart_family S a
    smoothSlices := by
      intro i x
      change ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (fun _ : ℝ => c.symm x)
      exact contMDiff_const
    commonBase := by
      intro _chart q hq i
      exact ⟨hbase q hq i 0, hbase q hq i 1⟩
    actualLoopImage_in_normalizing_chart := by
      intro _chart q hq i t ht
      change Q i (c q, t) ∈ complementFrameDomain S.bundle b
      rw [hbase q hq i t]
      exact hframe hq
    actualOutput_in_normalizing_chart := hframe
  }
  exact ⟨X, rfl, rfl, ha⟩

/-- The time-zero endpoint alone witnesses membership for every
point of the plateau, including when the center is arbitrary. -/
private theorem image_neighborhood
    (S : ASDSetup.Raw.{u} disk ν omega) (a : P S) :
    ∃ X : Atom S, a ∈ interior (originalWholeLoopImage S X) := by
  let := S.completion.ambientCharts
  obtain ⟨X, harity, _, ha⟩ := local_constant_loop S a
  let i : Fin X.arity := ⟨0, by rw [harity]; exact Nat.zero_lt_one⟩
  have hplateau : {q | X.ζ q = 1} ⊆ tsupport X.ζ := by
    intro q hq
    change X.ζ q = 1 at hq
    have hne : X.ζ q ≠ 0 := hq.symm ▸ one_ne_zero
    exact subset_closure (show q ∈ Function.support X.ζ from hne)
  have hloop : tsupport X.ζ ⊆ originalWholeLoopImage S X := by
    intro q hq
    unfold originalWholeLoopImage
    apply Set.mem_iUnion.mpr
    refine ⟨i, (q, (0 : ℝ)), ?_, ?_⟩
    · exact ⟨hq, le_rfl, zero_le_one⟩
    · exact (X.commonBase q hq i).1
  exact ⟨X, interior_mono (hplateau.trans hloop) ha⟩


theorem one_smooth_cutoff_and_normalized_frame_read_the_actual_reference_and_all_cores_around_every_center :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (a : P S),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∃ (X : Atom S) (W : Set (P S)) (χ : P S → ℝ),
      let R := restrictedFrame E X.frameChart
      let U := fun q => normalizedActualAdjointFrame E X.frameChart q
      IsOpen W ∧ a ∈ W ∧ W ⊆ complementFrameDomain E X.frameChart ∧
      (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) ∧
      (∀ q ∈ W, χ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      ∀ q ∈ W, ∀ v : TangentSpace (𝓡 4) q, ∃ r : ASDAdjoint.AdjointModel,
        (∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
          let t := fun p => U p (T p)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, ASDAdjoint.AdjointModel) ∞ t q ∧
          mvfderiv (𝓡 4) t q v + bracket r (t q) = U q (S.nativeAdjoint.val T q v)) ∧
        cutColumnMatrix E X.frameChart χ S.reference q v = ASDAdjoint.modelMatrix r ∧
        ∀ (p : ConnectionCore S) (A : ASDConfiguration.SmoothSU2Connection E),
          A.val.val = coreConnection S p →
          cutColumnMatrix E X.frameChart χ A q v =
            ASDAdjoint.modelMatrix (r + AdjointUnitaryConjugation.adjointConjugation E q (R q)
              (p.val.val q ![v])) := by
  intro Knot disk ν omega S a
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  obtain ⟨X, ha⟩ := image_neighborhood S a
  have hcenter : a ∈ originalWholeLoopImage S X := interior_subset ha
  obtain ⟨_, ⟨χ, hcols, hχ⟩, _⟩ :=
    at_every_loop_point_the_original_reference_and_each_actual_core_share_one_cutoff_independent_matrix_reading
      S X a hcenter
  let W := interior (originalWholeLoopImage S X) ∩ interior {q | χ q = 1}
  have hopen : IsOpen W := isOpen_interior.inter isOpen_interior
  have haW : a ∈ W := ⟨ha, mem_interior_iff_mem_nhds.mpr hχ⟩
  have hloop : W ⊆ originalWholeLoopImage S X := by
    intro q hq
    exact interior_subset hq.1
  have hone : ∀ q ∈ W, χ =ᶠ[𝓝 q] (fun _ => 1) := by
    intro q hq
    exact mem_interior_iff_mem_nhds.mp hq.2
  have hread :=
    the_actual_normalized_adjoint_section_differentiates_by_the_very_reference_read_by_all_loop_columns
      S X
  have hframe : W ⊆ complementFrameDomain E X.frameChart := by
    intro q hq
    exact (hread q (hloop hq)).1
  refine ⟨X, W, χ, ?_⟩
  intro R U
  refine ⟨hopen, haW, hframe, hcols, hone, ?_⟩
  intro q hq v
  obtain ⟨r, hderiv, hmatrix⟩ := (hread q (hloop hq)).2 v
  exact ⟨r, hderiv, hmatrix χ ⟨hcols, hone q hq⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryCenterHasOneNeighborhoodOfTrueNormalizedFrameDerivativesForAllCores
