import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Function Filter Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNormalizedPhysicalCell
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAffineMeasure
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeBodyPeriodicRead
open scoped Topology ContDiff Manifold BigOperators Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactCellRefinement
universe u

/-- The exact geometric certificate supplied by the positive normalized cell
constructor. This retains its literal metric, orientation, and original chart. -/
def PositiveNormalizedPhysicalCell
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (δ : ℝ)
    (a : ASDGeometry.Complement S.completion)
    (L : Model 4 ≃L[ℝ] Model 4) (Uhat : Set (Model 4)) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let c := extChartAt (𝓡 4) a
  let coord := fun z : Model 4 => c a + L z
  let qMap := fun z : Model 4 => c.symm (coord z)
  let dir := fun (z : Model 4) (i : Fin 4) =>
    mfderiv (𝓡 4) (𝓡 4) qMap z (EuclideanSpace.single i 1)
  let gram : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    S.metricData.metric.tensor (qMap z) (dir z i) (dir z j)
  let frameMat : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z i j =>
    (ASDGeometry.tangentCoordinates S.completion (qMap z) (dir z j)).ofLp i
  qMap 0 = a ∧ gram 0 = 1 ∧
    IsOpen Uhat ∧ (0 : Model 4) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
    closure Uhat ⊆ coord ⁻¹' AdjointTensorChartReadout.chartDomain S.bundle S.adjoint a ∧
    closure Uhat ⊆ physicalOpenBox ∧ ContDiffOn ℝ ∞ gram Uhat ∧
    ∀ z ∈ closure Uhat,
      (gram z).PosDef ∧ ‖gram z - 1‖ < δ ∧
      ASDGeometry.volumeCoefficient S.completion S.metricData.metric (qMap z) *
        Matrix.det (frameMat z) = Real.sqrt (Matrix.det (gram z))

/-- Shrink an actual affine chart twice. The resulting physical neighborhood
has compact closure in the complement itself, with an explicit compact
coordinate support strictly inside the outer open coordinate domain. -/
theorem same_actual_ordinary_cell_has_a_smaller_compact_physical_neighborhood
    {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) :
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDGeometry.Complement G) (L : Model 4 ≃L[ℝ] Model 4)
      (Uhat : Set (Model 4)),
    let c := extChartAt (𝓡 4) a
    let coord := fun z : Model 4 => c a + L z
    let qMap := fun z : Model 4 => c.symm (coord z)
    IsOpen Uhat → (0 : Model 4) ∈ Uhat →
    (∀ z ∈ Uhat, coord z ∈ c.target) →
    ∃ (O Kc : Set (Model 4)) (V : Set (ASDGeometry.Complement G)),
      IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat ∧
      IsCompact Kc ∧ Kc ⊆ O ∧
      IsOpen V ∧ a ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ qMap '' Kc := by
  classical
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro a L Uhat c coord qMap hUhat hZero hTarget
  obtain ⟨O, hO, hZeroO, hOUhat, hCompactO⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact ({(0 : Model 4)} : Set (Model 4))) hUhat
      (by simpa only [singleton_subset_iff] using hZero)
  obtain ⟨W, hW, hZeroW, hWO, hCompactW⟩ :=
    exists_open_between_and_isCompact_closure
      (isCompact_singleton : IsCompact ({(0 : Model 4)} : Set (Model 4))) hO hZeroO
  let Kc := closure W
  let V := c.source ∩ c ⁻¹' (coord '' W)
  have hCoord : Continuous coord := continuous_const.add L.continuous
  have hKcTarget (z : Model 4) (hz : z ∈ Kc) : coord z ∈ c.target :=
    hTarget z (hOUhat (subset_closure (hWO hz)))
  have hPhysicalCompact : IsCompact (qMap '' Kc) :=
    hCompactW.image_of_continuousOn
      ((continuousOn_extChartAt_symm a).comp hCoord.continuousOn hKcTarget)
  have hVOpen : IsOpen V := by
    have hImage : IsOpen (coord '' W) :=
      (actualAffineCoordinateEquiv (c a) L).isOpenMap W hW
    exact (continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) hImage
  have hAV : a ∈ V := by
    refine ⟨mem_extChartAt_source a, 0, hZeroW (by simp), ?_⟩
    simp only [coord, map_zero, add_zero]
  have hVSupport : V ⊆ qMap '' Kc := by
    intro p hp
    obtain ⟨z, hz, heq⟩ := hp.2
    refine ⟨z, subset_closure hz, ?_⟩
    change c.symm (coord z) = p
    rw [heq, c.left_inv hp.1]
  have hClosure : closure V ⊆ qMap '' Kc :=
    closure_minimal hVSupport hPhysicalCompact.isClosed
  exact ⟨O, Kc, V, hO, hCompactO, hOUhat, hCompactW, hWO,
    hVOpen, hAV, hPhysicalCompact.of_isClosed_subset isClosed_closure hClosure, hClosure⟩

/-- Every compact ordinary subset of the original complement has a concrete
finite cover by the same positive normalized physical cells, and globally
smooth compactly supported scalar cutoffs subordinate to their smaller
coordinate supports. Their sum is one on the given compact set. No original
body cutoff is asserted to have compact support without its actual witness. -/
theorem same_original_compact_ordinary_set_has_finite_normalized_cell_cutoffs
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let P := ASDGeometry.Complement S.completion
    ∀ (δ : ℝ), 0 < δ → ∀ (Kbody : Set P), IsCompact Kbody →
    ∃ (q : ℕ) (anchor : Fin q → P) (L : Fin q → Model 4 ≃L[ℝ] Model 4)
      (Uhat O Kc : Fin q → Set (Model 4)) (V : Fin q → Set P)
      (ρ : Fin q → P → ℝ),
      (∀ j : Fin q,
        PositiveNormalizedPhysicalCell S δ (anchor j) (L j) (Uhat j) ∧
        IsOpen (O j) ∧ IsCompact (closure (O j)) ∧ closure (O j) ⊆ Uhat j ∧
        IsCompact (Kc j) ∧ Kc j ⊆ O j ∧
        IsOpen (V j) ∧ anchor j ∈ V j ∧ IsCompact (closure (V j)) ∧
        closure (V j) ⊆
          (fun z : Model 4 => (extChartAt (𝓡 4) (anchor j)).symm
            ((extChartAt (𝓡 4) (anchor j)) (anchor j) + L j z)) '' Kc j ∧
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (ρ j) ∧ HasCompactSupport (ρ j) ∧
        tsupport (ρ j) ⊆ V j ∧
        tsupport (ρ j) ⊆
          (fun z : Model 4 => (extChartAt (𝓡 4) (anchor j)).symm
            ((extChartAt (𝓡 4) (anchor j)) (anchor j) + L j z)) '' Kc j ∧
        ∀ p : P, 0 ≤ ρ j p ∧ ρ j p ≤ 1) ∧
      Kbody ⊆ ⋃ j : Fin q, V j ∧
      ∀ p ∈ Kbody, ∑ j : Fin q, ρ j p = 1 := by
  classical
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI := S.completion.ambientSecondCountable
  intro P δ hδ Kbody hKbody
  letI : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace (Model 4) P
  have hAll (a : P) :
      ∃ (L : Model 4 ≃L[ℝ] Model 4) (Uhat O Kc : Set (Model 4)) (V : Set P),
        PositiveNormalizedPhysicalCell S δ a L Uhat ∧
        IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat ∧
        IsCompact Kc ∧ Kc ⊆ O ∧
        IsOpen V ∧ a ∈ V ∧ IsCompact (closure V) ∧
        closure V ⊆ (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
          ((extChartAt (𝓡 4) a) a + L z)) '' Kc := by
    obtain ⟨L, hCenter, hGram0, Uhat, hUhat, hZero, hCompact,
        hChart, hBox, hGram, hCell⟩ :=
      same_original_ordinary_point_has_its_positive_normalized_physical_cell
        S hGeom a δ hδ
    obtain ⟨O, Kc, V, hO, hCO, hOU, hKC, hKO, hV, haV, hCV, hVSub⟩ :=
      same_actual_ordinary_cell_has_a_smaller_compact_physical_neighborhood
        S.completion a L Uhat hUhat hZero
        (fun z hz => (hChart (subset_closure hz)).1)
    refine ⟨L, Uhat, O, Kc, V, ?_, hO, hCO, hOU, hKC, hKO, hV, haV, hCV, hVSub⟩
    exact ⟨hCenter, hGram0, hUhat, hZero, hCompact, hChart, hBox, hGram, hCell⟩
  choose L Uhat O Kc V hCell hO hCO hOU hKC hKO hV haV hCV hVSub using hAll
  have hCover : Kbody ⊆ ⋃ a : P, V a :=
    fun p _ => mem_iUnion_of_mem p (haV p)
  obtain ⟨sites, hsites⟩ := hKbody.elim_finite_subcover V hV hCover
  let q := sites.card
  let anchor : Fin q → P := fun j => (sites.equivFin.symm j).1
  have hChosenCover : Kbody ⊆ ⋃ j : Fin q, V (anchor j) := by
    intro p hp
    obtain ⟨a, ha, hpV⟩ := mem_iUnion₂.mp (hsites hp)
    let j : Fin q := sites.equivFin ⟨a, ha⟩
    have he : anchor j = a := by simp [anchor, j]
    exact mem_iUnion_of_mem j (he.symm ▸ hpV)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡 4) hKbody.isClosed (fun j : Fin q => V (anchor j))
    (fun j => hV (anchor j)) hChosenCover
  refine ⟨q, anchor, (fun j => L (anchor j)), (fun j => Uhat (anchor j)),
    (fun j => O (anchor j)), (fun j => Kc (anchor j)),
    (fun j => V (anchor j)), (fun j => ρ j), ?_, hChosenCover, ?_⟩
  · intro j
    have hSupport : HasCompactSupport (fun p : P => ρ j p) :=
      (hCV (anchor j)).of_isClosed_subset isClosed_closure
        ((hρ j).trans subset_closure)
    exact ⟨hCell (anchor j), hO (anchor j), hCO (anchor j), hOU (anchor j),
      hKC (anchor j), hKO (anchor j), hV (anchor j), haV (anchor j),
      hCV (anchor j), hVSub (anchor j), (ρ j).contMDiff, hSupport, hρ j,
      (hρ j).trans (subset_closure.trans (hVSub (anchor j))),
      fun p => ⟨ρ.nonneg j p, ρ.le_one j p⟩⟩
  · intro p hp
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hp

/-- Multiplying an existing compactly supported scalar by the finite local
partition preserves it pointwise. This uses only the actual support witness,
not any support statement deduced from a right inverse. -/
theorem same_supported_scalar_is_the_sum_of_its_subordinate_refinements
    {P : Type*} [TopologicalSpace P] {q : ℕ}
    (Kbody : Set P) (χ : P → ℝ) (ρ : Fin q → P → ℝ)
    (hχ : tsupport χ ⊆ Kbody)
    (hρ : ∀ p ∈ Kbody, ∑ j : Fin q, ρ j p = 1) :
    (fun p => ∑ j : Fin q, χ p * ρ j p) = χ := by
  funext p
  by_cases hp : p ∈ Kbody
  · rw [← Finset.mul_sum, hρ p hp, mul_one]
  · have hZero : χ p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (hχ h))
    simp only [hZero, zero_mul, Finset.sum_const_zero]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactCellRefinement
