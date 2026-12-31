import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndSpatialTangent
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndMetricFrame

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold
open scoped Topology Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalASDRegularSourcePRO002NativeEndSpatialTangent
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open private liftedEnd liftedEnd_eq endComplement_open liftedEnd_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDOpenEndMetricHasItsActualProductGerm

namespace KnotHolonomy.ProofExecution20261113.OriginalOneConstantEndSectionReadsAllFourPhysicalDirections

universe u

private abbrev Cylinder := UnitS3 × Completion.PositiveTime
private abbrev Color := SU2HilbertTrace.HilbertSU2
private abbrev Adj := ASDAdjoint.AdjointModel

/-- Choose the global section before choosing a tangent vector. The prescribed germ is in
the original linear coefficient on the four-dimensional complement. -/
private theorem constant_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (p : Cylinder)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
      (a : Adj),
      ∃ σ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J σ ∧
        ∀ᶠ q' in 𝓝 (ASDGeometry.endPoint G e p hp),
          originalActualAdjointEndCoefficientLinear E e q' (σ q') = a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p hp a
  obtain ⟨σ, hσ, hgerm⟩ :=
    original_actual_smooth_end_coefficient_has_global_section_germ E J e p hp
      Set.univ isOpen_univ (Set.mem_univ _)
      (fun _ : ASDGeometry.Complement G => a) contMDiffOn_const
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hgerm] with q' hq'
  exact (original_actual_adjoint_end_coefficient_linear_full_value E e q' (σ q')).trans hq'

/-- A germ in the complement pulls back along the actual end map. The lift and the formula
for the Hilbert coefficient are only needed on the off-surface part with time greater than one. -/
private theorem pullback_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (e : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let I := AdjointModelIdentification.modelIdentification.val
    ∀ (p : Cylinder) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
      (σ : ASDAdjoint.Section E) (a : Adj),
      (∀ᶠ q' in 𝓝 (ASDGeometry.endPoint G e p hp),
        originalActualAdjointEndCoefficientLinear E e q' (σ q') = a) →
      ∀ f : Cylinder → Color,
        (∀ (r : Cylinder) (_hr : 1 < r.2.val)
          (ho : ASDGeometry.openEndMap (d := disk) e r ∉ range (Completion.surfaceMap disk)),
          let q' := ASDGeometry.endPoint G e r ho
          f r = I (originalActualAdjointEndCoefficient E e q' (σ q'))) →
        f =ᶠ[𝓝 p] fun _ => I a := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let I := AdjointModelIdentification.modelIdentification.val
  dsimp only
  intro p ht hp σ a hgerm f hf
  let q := ASDGeometry.endPoint G e p hp
  let F := liftedEnd G e q
  have hFp : F p = q := liftedEnd_eq G e q p hp
  have hF : Tendsto F (𝓝 p) (𝓝 q) := by
    have hcont : ContinuousAt F p := (liftedEnd_smooth G e q p hp).continuousAt
    simpa only [hFp] using hcont.tendsto
  have hoff : ∀ᶠ r in 𝓝 p,
      ASDGeometry.openEndMap (d := disk) e r ∉ range (Completion.surfaceMap disk) :=
    (endComplement_open G e).mem_nhds hp
  have htime : ContinuousAt (fun r : Cylinder => r.2.val) p :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hgt : ∀ᶠ r in 𝓝 p, 1 < r.2.val :=
    htime.tendsto.eventually (isOpen_Ioi.mem_nhds ht)
  filter_upwards [hF.eventually hgerm, hoff, hgt] with r hr ho hrt
  let q' := ASDGeometry.endPoint G e r ho
  have hFr : F r = q' := liftedEnd_eq G e q r ho
  change originalActualAdjointEndCoefficientLinear E e (F r) (σ (F r)) = a at hr
  rw [hFr] at hr
  have hread : originalActualAdjointEndCoefficient E e q' (σ q') = a :=
    (original_actual_adjoint_end_coefficient_linear_full_value E e q' (σ q')).symm.trans hr
  exact (hf r hrt ho).trans (congrArg (fun b : Adj => I b) hread)

/-- Take the derivative of the function occurring in the native boundary identity. This
gives zero as a continuous linear map, before evaluating it on any of the four rows. -/
private theorem constant_hilbert_jet
    (p : Cylinder) (f : Cylinder → Color) (c : Color)
    (hgerm : f =ᶠ[𝓝 p] fun _ => c) :
    f p = c ∧ mvfderiv Completion.ambientEndModel f p = 0 := by
  have hderiv : mvfderiv Completion.ambientEndModel f p =
      mvfderiv Completion.ambientEndModel (fun _ : Cylinder => c) p :=
    KnotHolonomy.Dots.Development.FlatCorrespondence.mvfderiv_eq_of_eventuallyEq
      Completion.ambientEndModel hgerm
  have hconst : mvfderiv Completion.ambientEndModel (fun _ : Cylinder => c) p = 0 :=
    mvfderiv_const c
  exact ⟨hgerm.eq_of_nhds, hderiv.trans hconst⟩

/-- At a constant germ the native derivative has only its adjoint connection term.
Keep the original order of multiplication and identify its actual spatial input. -/
private theorem native_commutator
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (_hG : S.GeometryConditions) (e : Bool) (p : Cylinder) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
      (σ : ASDAdjoint.Section E) (a : Adj),
      let q := ASDGeometry.endPoint G e p hp
      let y := ASDGeometry.endBoundaryPoint G e p hp
      let R := originalActualAdjointEndCoefficientLinear E e
      let m := fun b : Adj =>
        SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val b)
      ASDAdjoint.SmoothSection E J σ →
      (∀ᶠ q' in 𝓝 q, R q' (σ q') = a) →
      ∀ w : TangentSpace Completion.ambientEndModel p,
        let B := (S.boundary e).val y w.1
        m (R q (S.nativeAdjoint.val σ q (ASDGeometry.endVector G e p hp w))) =
          B * m a - m a * B := by
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro hG e p ht hp σ a hσ hgerm
  let q := ASDGeometry.endPoint G e p hp
  let y := ASDGeometry.endBoundaryPoint G e p hp
  let I := AdjointModelIdentification.modelIdentification.val
  let A := (S.boundary e).val
  have hA := (S.boundary e).property.1
  let f : Cylinder → Color := fun r =>
    I (originalModelAdjointCoefficientRetraction
      ((originalActualAdjointEndSection E e σ r).restrictScalars ℝ))
  have hnative :=
    the_native_adjoint_reference_derivative_is_the_literal_boundary_hilbert_connection_on_the_same_end
      S hG e σ hσ
  have hfgerm : f =ᶠ[𝓝 p] fun _ => I a :=
    pullback_germ E e p ht hp σ a hgerm f (fun r hr ho => (hnative r hr ho 0).1)
  obtain ⟨hf, hdf⟩ := constant_hilbert_jet p f (I a) hfgerm
  intro w
  let v := ASDGeometry.endSpatialVector G e p hp w
  let d := S.nativeAdjoint.val σ q (ASDGeometry.endVector G e p hp w)
  have hzero : mvfderiv Completion.ambientEndModel f p w = 0 :=
    congrArg (fun D : TangentSpace Completion.ambientEndModel p →L[ℝ] Color => D w) hdf
  have hd : I (originalActualAdjointEndCoefficient E e q d) =
      mvfderiv Completion.ambientEndModel f p w +
        SU2HilbertTrace.adjoint (tangentFormToSU2 (𝓡 3) A hA y v) (f p) :=
    (hnative p ht hp w).2
  rw [hzero, zero_add, hf] at hd
  have hv : v = w.1 :=
    same_original_end_spatial_tangent_is_the_actual_product_projection G e p hp w
  have hlin : I (originalActualAdjointEndCoefficientLinear E e q d) =
      I (originalActualAdjointEndCoefficient E e q d) :=
    congrArg (fun b : Adj => I b)
      (original_actual_adjoint_end_coefficient_linear_full_value E e q d)
  have hmatrix := congrArg SU2HilbertTrace.toMatrix (hlin.trans hd)
  rw [SU2HilbertTrace.toMatrix_adjoint, tangentFormToSU2_coe, hv] at hmatrix
  exact hmatrix

/-- The four rows have simultaneous preimages in the product tangent space. The temporal
slot has spatial input zero, and the other three slots use the specified cone frame. -/
private theorem actual_rows
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (e : Bool) (p : Cylinder)
    (hp : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk)) :
    let G := S.completion
    let y := ASDGeometry.endBoundaryPoint G e p hp
    let B : Fin 4 → Matrix2 := Fin.cons 0 (fun j =>
      (S.boundary e).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y j))
    ∀ k : Fin 4, ∃ w : TangentSpace Completion.ambientEndModel p,
      actualEndMetricFrame S e p hp 1 k = ASDGeometry.endVector G e p hp w ∧
      B k = (S.boundary e).val y w.1 := by
  let G := S.completion
  let y := ASDGeometry.endBoundaryPoint G e p hp
  dsimp only
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · refine ⟨(0, 1), ?_, ?_⟩
    · simp only [actualEndMetricFrame, Fin.cons_zero]
    · simp only [Fin.cons_zero]
      exact (map_zero ((S.boundary e).val y)).symm
  · let u := patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y j
    refine ⟨(u, 0), ?_, ?_⟩
    · rw [actualEndMetricFrame, Fin.cons_succ]
    · rw [Fin.cons_succ]

theorem one_constant_end_section_reads_all_four_physical_directions :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (_hG : S.GeometryConditions) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hp
    let y := ASDGeometry.endBoundaryPoint G e p hp
    let R := originalActualAdjointEndCoefficientLinear E e
    let L := actualEndMetricFrame S e p hp 1
    let B : Fin 4 → Matrix2 := Fin.cons 0 (fun j =>
      (S.boundary e).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y j))
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    ∀ a : ASDAdjoint.AdjointModel, ∃ σ : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E J σ ∧
      (∀ᶠ q' in 𝓝 q, R q' (σ q') = a) ∧
      ∀ k : Fin 4, m (R q (S.nativeAdjoint.val σ q (L k))) = B k * m a - m a * B k := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro hG e p ht hp a
  obtain ⟨σ, hσ, hgerm⟩ := constant_section E J e p hp a
  have hcomm := native_commutator S hG e p ht hp σ a hσ hgerm
  refine ⟨σ, hσ, hgerm, ?_⟩
  intro k
  obtain ⟨w, hL, hB⟩ := actual_rows S e p hp k
  rw [hL, hB]
  exact hcomm w

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (_hG : S.GeometryConditions) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hp
    let y := ASDGeometry.endBoundaryPoint G e p hp
    let R := originalActualAdjointEndCoefficientLinear E e
    let L := actualEndMetricFrame S e p hp 1
    let B : Fin 4 → Matrix2 := Fin.cons 0 (fun j =>
      (S.boundary e).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y j))
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    ∀ a : ASDAdjoint.AdjointModel, ∃ σ : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E J σ ∧
      (∀ᶠ q' in 𝓝 q, R q' (σ q') = a) ∧
      ∀ k : Fin 4, m (R q (S.nativeAdjoint.val σ q (L k))) = B k * m a - m a * B k := one_constant_end_section_reads_all_four_physical_directions.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneConstantEndSectionReadsAllFourPhysicalDirections
