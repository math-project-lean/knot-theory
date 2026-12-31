import KnotHolonomy.Geometry.SurfaceCriticalHandleTransport
import KnotHolonomy.Geometry.SurfaceRoundedHandleSeams
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Canonical same-tuple one-step Morse handle assembly

The actual 0/1/2 cell, minimal physical quotient, whole native endpoints,
true attaching geometry and oriented one-step outputs are computed from
one original function and one actual generated transport tuple. Native
source atlases are the actual closed Disk and corner Rect atlases.

`OneStepGeometry` and `FullOrientedOneStep` are proved output certificates;
their raw producers do not assume the desired geometry or orientation.
Whole finite induction, terminal levels, cancellation and genus are later modules.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
universe u v
namespace KnotHolonomy.Geometry.SurfaceMorseHandleAssembly
open SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open SurfaceCriticalHandleModification SurfaceParameterLevelTransport
open SurfaceRoundedHandleSeams SurfaceRegularLevelAtlas SurfaceRegularLevelFlow
local instance intervalFact : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
local instance diskNative : ChartedSpace HalfPlane StandardDiskManifold.Disk :=
  StandardDiskManifold.diskChartedSpace
local instance diskCompact : CompactSpace StandardDiskManifold.Disk := StandardDiskManifold.diskCompactSpace
variable {S : Type u} [TopologicalSpace S] [ChartedSpace HalfPlane S]
  [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S]

abbrev Scalar := SurfaceCriticalHandleModification.Scalar (S := S)

structure OriginalCut (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1) where
  value : ℝ
  lt_one : value < 1
  regular : ∀ q : S, f q = value → ¬IsCritical f q

abbrev OriginalCut.Carrier {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    (A : OriginalCut f hb) := Sublevel (f : S → ℝ) A.value

@[instance_reducible] def OriginalCut.charts {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    (A : OriginalCut f hb) : ChartedSpace HalfPlane A.Carrier :=
  nativeSublevelChartedSpace f hb A.value A.lt_one A.regular

/-- Closed source tags with fixed native smooth maps; source dictionaries are
case definitions, never fields requested from a caller. -/
inductive PhysicalCell (S : Type u) [TopologicalSpace S] [ChartedSpace HalfPlane S]
  | birth (map : C^∞⟮boundaryModel, StandardDiskManifold.Disk; boundaryModel, S⟯)
  | saddle (map : C^∞⟮rectModel, Rect; boundaryModel, S⟯)
  | cap (map : C^∞⟮boundaryModel, StandardDiskManifold.Disk; boundaryModel, S⟯)

@[reducible] def PhysicalCell.Source : PhysicalCell S → Type
  | .birth _ => StandardDiskManifold.Disk
  | .saddle _ => Rect
  | .cap _ => StandardDiskManifold.Disk

instance PhysicalCell.sourceTopologicalSpace (C : PhysicalCell S) :
    TopologicalSpace C.Source := by
  cases C with
  | birth _ => exact inferInstanceAs (TopologicalSpace StandardDiskManifold.Disk)
  | saddle _ => exact inferInstanceAs (TopologicalSpace Rect)
  | cap _ => exact inferInstanceAs (TopologicalSpace StandardDiskManifold.Disk)

instance PhysicalCell.sourceCompactSpace (C : PhysicalCell S) : CompactSpace C.Source := by
  cases C with
  | birth _ => exact inferInstanceAs (CompactSpace StandardDiskManifold.Disk)
  | saddle _ => exact inferInstanceAs (CompactSpace Rect)
  | cap _ => exact inferInstanceAs (CompactSpace StandardDiskManifold.Disk)

def PhysicalCell.index : PhysicalCell S → Fin 3
  | .birth _ => 0
  | .saddle _ => 1
  | .cap _ => 2

def PhysicalCell.eval : (C : PhysicalCell S) → C.Source → S
  | .birth j => j
  | .saddle j => j
  | .cap j => j

set_option backward.isDefEq.respectTransparency false in
def PhysicalCell.nativeRegular {X : Type v} [TopologicalSpace X]
    [ChartedSpace HalfPlane X] : (C : PhysicalCell S) → (C.Source → X) → Prop
  | .birth _, k => ContMDiff boundaryModel boundaryModel ∞ k ∧
      (∀ d, Injective (mfderiv boundaryModel boundaryModel k d)) ∧ Topology.IsEmbedding k
  | .saddle _, k => ContMDiff rectModel boundaryModel ∞ k ∧
      (∀ z, Injective (mfderiv rectModel boundaryModel k z)) ∧ Topology.IsEmbedding k
  | .cap _, k => ContMDiff boundaryModel boundaryModel ∞ k ∧
      (∀ d, Injective (mfderiv boundaryModel boundaryModel k d)) ∧ Topology.IsEmbedding k

/-- Data and proved conclusions of the actual frozen Transport factory.
`exists_criticalTuple` constructs every proof field from original raw inputs.
The actual cell, physical quotient and all attaching outputs are derived defs
and companion theorems rather than arbitrary cell/equivalence fields. -/
structure CriticalTuple (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (Upper : ℝ) where
  index : Fin 3
  chart : OpenPartialHomeomorph (SurfaceInterior S) Plane
  radius : ℝ
  core : SignedChartCore f p index chart radius
  eta : ℝ
  exteriorTime : ℝ
  exteriorOpen : Set (SurfaceInterior S)
  exteriorCompact : Set (SurfaceInterior S)
  exteriorField : (q : SurfaceInterior S) → TangentSpace ordinaryModel q
  exteriorCutoff : Scalar (S := S)
  exteriorOriginalOpen : Set S
  exteriorData : SurfaceCriticalHandleTransport.CoarseExteriorData
    f p chart radius eta exteriorOpen exteriorCompact exteriorField
    exteriorTime exteriorCutoff exteriorOriginalOpen
  epsilon : ℝ
  epsilon_upper : epsilon < Upper
  epsilon_exterior : epsilon < eta / 4 ∧ epsilon < exteriorTime / 4
  signed : SignedChart f p index chart epsilon radius
  modification : Scalar (S := S)
  localTimeMap : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S)
  modificationProof : Modification f p index chart epsilon radius modification localTimeMap
  lower_lt : f (p : S) - epsilon < 1
  upper_lt : f (p : S) + epsilon < 1
  lower_regular : ∀ q : S, f q = f (p : S) - epsilon → ¬IsCritical f q
  upper_regular : ∀ q : S, f q = f (p : S) + epsilon → ¬IsCritical f q
  delta : ℝ
  sigma : ℝ
  innerBuffer : SurfaceCriticalHandleTransport.InnerBufferControl
    f p epsilon delta sigma modification
  plateau : ParamScalar (S := S)
  parameterReciprocal : ParamSection (S := S)
  field : SpatialSection (S := S)
  fieldFormula : field = SurfaceCriticalHandleTransport.actualRelativeSpatialField
    f modification p index chart epsilon delta sigma plateau exteriorCutoff
    parameterReciprocal exteriorField
  spatialCompact : Set (SurfaceInterior S)
  spatialCompact_compact : IsCompact spatialCompact
  zero_off_support : ∀ t : ℝ, ∀ q ∉ spatialCompact, field (t, q) = 0
  smoothField : ContMDiff augModel augModel.tangent ∞
    (fun z => (⟨z, clockField field z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S)))
  localSource : Set (SurfaceInterior S)
  localSource_open : IsOpen localSource
  cells_in_source : SurfaceCriticalHandleTransport.cellPreimages index chart epsilon ⊆ localSource
  source_in_port : localSource ⊆ port chart radius
  matching : ∀ q ∈ localSource, ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1,
    step field 0 t q = localTimeMap (SurfaceCriticalHandleTransport.unitTime t ht) q
  deepFixed : ∀ q : SurfaceInterior S, f (q : S) ≤ f (p : S) - epsilon - delta →
    ∀ t₀ t₁ : ℝ, step field t₀ t₁ q = q
  sublevel_iff : ∀ q : SurfaceInterior S,
    roundedScalar f modification (step field 0 1 q : S) ≤ f (p : S) - epsilon ↔
      f (q : S) ≤ f (p : S) + epsilon
  exteriorFormula : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1,
    ∀ q : SurfaceInterior S, (q : S) ∉ imageψ chart (Metric.ball 0 (3 * radius)) →
    f (q : S) ≤ f (p : S) + epsilon - 2 * epsilon * t₀ →
    step field t₀ t₁ q = SurfaceRegularLevelFlow.flow exteriorField
      (q, SurfaceCriticalHandleTransport.scalarFlow epsilon (f (p : S) - epsilon)
        delta (t₁ - t₀) (f (q : S)) - f (q : S))

def CriticalTuple.lower {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    {p : SurfaceInterior S} {Upper : ℝ} (A : CriticalTuple f hb p Upper) : OriginalCut f hb :=
  ⟨f (p : S) - A.epsilon, A.lower_lt, A.lower_regular⟩

def CriticalTuple.upper {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    {p : SurfaceInterior S} {Upper : ℝ} (A : CriticalTuple f hb p Upper) : OriginalCut f hb :=
  ⟨f (p : S) + A.epsilon, A.upper_lt, A.upper_regular⟩

abbrev CriticalTuple.Rounded {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    {p : SurfaceInterior S} {Upper : ℝ} (A : CriticalTuple f hb p Upper) :=
  SurfaceRoundedHandleSeams.Rounded f A.modification p A.epsilon

@[instance_reducible] def CriticalTuple.roundedCharts {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    {p : SurfaceInterior S} {Upper : ℝ} (A : CriticalTuple f hb p Upper) :
    ChartedSpace HalfPlane A.Rounded :=
  nativeRoundedChartedSpace f hb p A.index A.chart A.epsilon A.radius
    A.signed A.modification A.localTimeMap A.modificationProof

/-- The same whole flow, restricted to both independently generated native
atlases. The forward and reverse maps are not merely local chart maps. -/
def CriticalTuple.endpoint {f : Scalar (S := S)}
    {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
    {p : SurfaceInterior S} {Upper : ℝ} (A : CriticalTuple f hb p Upper) :
    letI := A.upper.charts
    letI := A.roundedCharts
    Diffeomorph boundaryModel boundaryModel A.upper.Carrier A.Rounded ∞ := by
  letI := A.upper.charts
  letI := A.roundedCharts
  exact endpointDiffeomorph f (roundedScalar f A.modification) hb
    (rounded_boundary f A.modification p A.index A.chart A.epsilon A.radius
      A.localTimeMap A.modificationProof hb)
    (f (p : S) + A.epsilon) (f (p : S) - A.epsilon) A.upper_lt
    (signed_chart_lower_regular f p A.index A.chart A.epsilon A.radius A.signed).1
    A.upper_regular
    (rounded_lower_regular f A.modification p A.index A.chart A.epsilon A.radius
      A.localTimeMap A.modificationProof)
    A.field A.smoothField A.spatialCompact A.spatialCompact_compact A.zero_off_support A.sublevel_iff


set_option backward.isDefEq.respectTransparency false in
/-- Actual original-data producer. Every field above is discharged by the
SAME frozen raw Transport principal; no cell or geometric output is input. -/
theorem exists_criticalTuple (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p : S) < 1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) (Upper : ℝ) (hUpper : 0 < Upper) :
    Nonempty (CriticalTuple f hb p Upper) := by
  obtain ⟨idx, ψ, r, η, τext, Next, Kext, Vext, χext, Oext, hCore, hCoarse, hScale⟩ :=
    SurfaceCriticalHandleTransport.exists_actual_single_critical_surgery_bridge
      f hb p hp hc hFinite hValues
  obtain ⟨ε, M, Φ, ha, hRA, hbE, hRB, hBG, hGA, δ, σ, P0, W, Kspace,
    α, Oα, N, Kparam, R, hFacts⟩ := hScale Upper hUpper
  rcases hFacts with ⟨hεU, hεη, hετ, hSigned, hMod, hCov, hMaps, hInner,
    hWdef, hOα, hTrace, hαOne, hαBounds, hαCompact, hαSupp, hN, hCover,
    hKparam, hRZero, hR, hR0, hNormalize, hP0, hCP0, hPport, hKspace,
    hWZero, hW, hAll, hFlow, hEs, hMatching, hDeep, hScalarE, hMono,
    hDisplace, hBoundaryFlow, hExterior, hSigns, hNative⟩
  have hLe : ∀ q : SurfaceInterior S,
      roundedScalar f M (step W 0 1 q : S) ≤ f (p : S) - ε ↔
        f (q : S) ≤ f (p : S) + ε := by
    intro q
    have h := (hSigns 0 (by norm_num) 1 (by norm_num) q).2.1
    simp only [SurfaceCriticalHandleTransport.criticalLevelError_apply,
      zero_mul, one_mul, mul_zero, sub_zero] at h
    change f (step W 0 1 q : S) - M (step W 0 1 q : S) ≤ f (p : S) - ε ↔ _
    constructor
    · intro hq
      have hz := h.mp (by linarith)
      linarith
    · intro hq
      have hz := h.mpr (by linarith)
      linarith
  exact ⟨{
    index := idx, chart := ψ, radius := r, core := hCore
    eta := η, exteriorTime := τext, exteriorOpen := Next, exteriorCompact := Kext
    exteriorField := Vext, exteriorCutoff := χext, exteriorOriginalOpen := Oext
    exteriorData := hCoarse, epsilon := ε, epsilon_upper := hεU
    epsilon_exterior := ⟨hεη, hετ⟩, signed := hSigned
    modification := M, localTimeMap := Φ, modificationProof := hMod
    lower_lt := ha, upper_lt := hbE, lower_regular := hRA, upper_regular := hRB
    delta := δ, sigma := σ, innerBuffer := hInner, plateau := α
    parameterReciprocal := R, field := W, fieldFormula := hWdef
    spatialCompact := Kspace, spatialCompact_compact := hKspace
    zero_off_support := hWZero, smoothField := hW
    localSource := P0, localSource_open := hP0, cells_in_source := hCP0
    source_in_port := hPport, matching := hMatching, deepFixed := hDeep
    sublevel_iff := hLe, exteriorFormula := hExterior }⟩

/-- The original relative-Morse input supplies the critical-height bound. -/
theorem exists_criticalTuple_of_relative (f : Scalar (S := S))
    (hBC : RelativeBoundaryConditions f) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f))
    (Upper : ℝ) (hUpper : 0 < Upper) :
    Nonempty (CriticalTuple f hBC.1 p Upper) :=
  exists_criticalTuple f hBC.1 p hp (hBC.2.1 p) hFinite hValues Upper hUpper

section CanonicalCell
variable {f : Scalar (S := S)}
  {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
  {p : SurfaceInterior S} {Upper : ℝ}

omit [CompactSpace S] in
/-- Actual smooth birth map, with the selected coordinates and scale. -/
theorem canonicalBirthSmooth (A : CriticalTuple f hb p Upper) (h0 : A.index = 0) :
    ContMDiff boundaryModel boundaryModel ∞ (diskMap A.chart (Real.sqrt (2 * A.epsilon))) := by
  have hS : SignedChart f p 0 A.chart A.epsilon A.radius := by simpa only [h0] using A.signed
  have hm := signed_chart_endpoint_maps f hb p 0 A.chart A.epsilon A.radius
    hS A.lower_lt A.lower_regular
  change _ ∧ _ ∧ _ ∧ _ at hm
  exact hm.1

omit [CompactSpace S] in
/-- Actual smooth cap map, with the SAME selected coordinates and scale. -/
theorem canonicalCapSmooth (A : CriticalTuple f hb p Upper) (h2 : A.index = 2) :
    ContMDiff boundaryModel boundaryModel ∞ (diskMap A.chart (Real.sqrt A.epsilon)) := by
  have hS : SignedChart f p 2 A.chart A.epsilon A.radius := by simpa only [h2] using A.signed
  have hm := signed_chart_endpoint_maps f hb p 2 A.chart A.epsilon A.radius
    hS A.lower_lt A.lower_regular
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hm
  exact hm.1

/-- Literal canonical map selection: no reparameterization field is present. -/
def canonicalPaddedCell (A : CriticalTuple f hb p Upper) : PhysicalCell S :=
  if h0 : A.index = 0 then
    .birth ⟨diskMap A.chart (Real.sqrt (2 * A.epsilon)), canonicalBirthSmooth A h0⟩
  else if h1 : A.index = 1 then
    .saddle ⟨bandMap A.chart A.epsilon,
      bandMap_contMDiff f p A.index A.chart A.epsilon A.radius A.signed⟩
  else
    .cap ⟨diskMap A.chart (Real.sqrt A.epsilon), canonicalCapSmooth A (by
      apply Fin.ext
      have hi := A.index.isLt
      have h0' : A.index.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h1' : A.index.val ≠ 1 := fun h => h1 (Fin.ext h)
      omega)⟩

/-- Literal constructor equalities discharge dependent source transport once. -/
theorem canonicalPaddedCell_birth (A : CriticalTuple f hb p Upper) (h0 : A.index = 0) :
    canonicalPaddedCell A = PhysicalCell.birth
      ⟨diskMap A.chart (Real.sqrt (2 * A.epsilon)), canonicalBirthSmooth A h0⟩ := by
  unfold canonicalPaddedCell
  rw [dite_eq_left h0]

theorem canonicalPaddedCell_saddle (A : CriticalTuple f hb p Upper) (h1 : A.index = 1) :
    canonicalPaddedCell A = PhysicalCell.saddle
      ⟨bandMap A.chart A.epsilon,
        bandMap_contMDiff f p A.index A.chart A.epsilon A.radius A.signed⟩ := by
  have h0 : ¬A.index = 0 := by omega
  unfold canonicalPaddedCell
  rw [dite_eq_right h0, dite_eq_left h1]

theorem canonicalPaddedCell_cap (A : CriticalTuple f hb p Upper) (h2 : A.index = 2) :
    canonicalPaddedCell A = PhysicalCell.cap
      ⟨diskMap A.chart (Real.sqrt A.epsilon), canonicalCapSmooth A h2⟩ := by
  have h0 : ¬A.index = 0 := by omega
  have h1 : ¬A.index = 1 := by omega
  unfold canonicalPaddedCell
  rw [dite_eq_right h0, dite_eq_right h1]

structure SingleCriticalAssembly (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (Upper : ℝ) where
  tuple : CriticalTuple f hb p Upper

def SingleCriticalAssembly.cell (A : SingleCriticalAssembly f hb p Upper) : PhysicalCell S :=
  canonicalPaddedCell A.tuple

/-- Actual raw principal for the whole one-step carrier; its cell is computed
from the generated tuple, not supplied by the caller. -/
theorem exists_singleCriticalAssembly (f : Scalar (S := S))
    (hBC : RelativeBoundaryConditions f) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f))
    (Upper : ℝ) (hUpper : 0 < Upper) :
    Nonempty (SingleCriticalAssembly f hBC.1 p Upper) := by
  obtain ⟨A⟩ := exists_criticalTuple_of_relative f hBC p hp hFinite hValues Upper hUpper
  exact ⟨⟨A⟩⟩

@[simp] theorem SingleCriticalAssembly.cell_index (A : SingleCriticalAssembly f hb p Upper) :
    A.cell.index = A.tuple.index := by
  classical
  unfold cell canonicalPaddedCell
  split_ifs with h0 h1
  · simpa only [PhysicalCell.index] using h0.symm
  · simpa only [PhysicalCell.index] using h1.symm
  · change (2 : Fin 3) = A.tuple.index
    apply Fin.ext
    have hi := A.tuple.index.isLt
    have h0' : A.tuple.index.val ≠ 0 := fun h => h0 (Fin.ext h)
    have h1' : A.tuple.index.val ≠ 1 := fun h => h1 (Fin.ext h)
    omega

omit [IsManifold boundaryModel ∞ S] [T2Space S] [CompactSpace S] in
set_option backward.isDefEq.respectTransparency false in
 theorem PhysicalCell.eval_continuous (C : PhysicalCell S) : Continuous C.eval := by
  cases C with
  | birth j => exact j.contMDiff.continuous
  | saddle j => exact j.contMDiff.continuous
  | cap j => exact j.contMDiff.continuous

set_option backward.isDefEq.respectTransparency false in
 theorem SingleCriticalAssembly.cell_original_isEmbedding
    (A : SingleCriticalAssembly f hb p Upper) : Topology.IsEmbedding A.cell.eval := by
  classical
  by_cases h0 : A.tuple.index = 0
  · have hS : SignedChart f p 0 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
      simpa only [h0] using A.tuple.signed
    have hm := signed_chart_endpoint_maps f hb p 0 A.tuple.chart A.tuple.epsilon
      A.tuple.radius hS A.tuple.lower_lt A.tuple.lower_regular
    change _ ∧ _ ∧ _ ∧ _ at hm
    have he := congrArg (fun C : PhysicalCell S => Topology.IsEmbedding C.eval)
      (canonicalPaddedCell_birth A.tuple h0)
    exact he.mpr hm.2.1
  · by_cases h1 : A.tuple.index = 1
    · have he := congrArg (fun C : PhysicalCell S => Topology.IsEmbedding C.eval)
        (canonicalPaddedCell_saddle A.tuple h1)
      exact he.mpr (bandMap_isEmbedding f p A.tuple.index A.tuple.chart
        A.tuple.epsilon A.tuple.radius A.tuple.signed)
    · have h2 : A.tuple.index = 2 := by
        apply Fin.ext
        have hi := A.tuple.index.isLt
        have h0' : A.tuple.index.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : A.tuple.index.val ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      have hS : SignedChart f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
        simpa only [h2] using A.tuple.signed
      have hm := signed_chart_endpoint_maps f hb p 2 A.tuple.chart A.tuple.epsilon
        A.tuple.radius hS A.tuple.lower_lt A.tuple.lower_regular
      change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hm
      have he := congrArg (fun C : PhysicalCell S => Topology.IsEmbedding C.eval)
        (canonicalPaddedCell_cap A.tuple h2)
      exact he.mpr hm.2.1

set_option backward.isDefEq.respectTransparency false in
/-- The entire modified lower carrier is exactly old plus the literal cell. -/
theorem SingleCriticalAssembly.whole_cover (A : SingleCriticalAssembly f hb p Upper) (q : S) :
    roundedScalar f A.tuple.modification q ≤ f (p : S) - A.tuple.epsilon ↔
      f q ≤ f (p : S) - A.tuple.epsilon ∨ q ∈ range A.cell.eval := by
  classical
  by_cases h0 : A.tuple.index = 0
  · have hS : SignedChart f p 0 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
      simpa only [h0] using A.tuple.signed
    have hM : Modification f p 0 A.tuple.chart A.tuple.epsilon A.tuple.radius
        A.tuple.modification A.tuple.localTimeMap := by
      simpa only [h0] using A.tuple.modificationProof
    have hf := (birth_whole_carrier f p A.tuple.chart A.tuple.epsilon A.tuple.radius
      hS A.tuple.modification A.tuple.localTimeMap hM).1
    have hc := congrArg (fun C : PhysicalCell S => range C.eval)
      (canonicalPaddedCell_birth A.tuple h0)
    change range A.cell.eval = range (diskMap A.tuple.chart
      (Real.sqrt (2 * A.tuple.epsilon))) at hc
    rw [hc]
    exact Set.ext_iff.mp hf q
  · by_cases h1 : A.tuple.index = 1
    · have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
        simpa only [h1] using A.tuple.signed
      have hM : Modification f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius
          A.tuple.modification A.tuple.localTimeMap := by
        simpa only [h1] using A.tuple.modificationProof
      have hf := saddle_whole_carrier f p A.tuple.chart A.tuple.epsilon A.tuple.radius
        hS A.tuple.modification A.tuple.localTimeMap hM
      have hc := congrArg (fun C : PhysicalCell S => range C.eval)
        (canonicalPaddedCell_saddle A.tuple h1)
      change range A.cell.eval = range (bandMap A.tuple.chart A.tuple.epsilon) at hc
      rw [hc]
      constructor
      · intro hq
        have hm : q ∈ range (trimVal f p A.tuple.chart A.tuple.epsilon) ∪
            range (bandMap A.tuple.chart A.tuple.epsilon) := Set.ext_iff.mp hf q |>.mp hq
        rcases hm with ⟨x, rfl⟩ | hz
        · exact Or.inl x.val.property
        · exact Or.inr hz
      · rintro (hq | ⟨z, rfl⟩)
        · have hn := (A.tuple.modificationProof.2.2.1 q).1
          change f q - A.tuple.modification q ≤ _
          linarith
        · exact saddle_band_le f p A.tuple.chart A.tuple.epsilon A.tuple.radius
            hS A.tuple.modification A.tuple.localTimeMap hM z
    · have h2 : A.tuple.index = 2 := by
        apply Fin.ext
        have hi := A.tuple.index.isLt
        have h0' : A.tuple.index.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : A.tuple.index.val ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      have hS : SignedChart f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
        simpa only [h2] using A.tuple.signed
      have hM : Modification f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius
          A.tuple.modification A.tuple.localTimeMap := by
        simpa only [h2] using A.tuple.modificationProof
      have hf := (cap_whole_carrier f p A.tuple.chart A.tuple.epsilon A.tuple.radius
        hS A.tuple.modification A.tuple.localTimeMap hM).1
      have hc := congrArg (fun C : PhysicalCell S => range C.eval)
        (canonicalPaddedCell_cap A.tuple h2)
      change range A.cell.eval = range (diskMap A.tuple.chart
        (Real.sqrt A.tuple.epsilon)) at hc
      rw [hc]
      exact Set.ext_iff.mp hf q

/-- Canonical cell lift to the actual rounded sublevel. -/
def SingleCriticalAssembly.cellToRounded (A : SingleCriticalAssembly f hb p Upper)
    (z : A.cell.Source) : A.tuple.Rounded :=
  ⟨A.cell.eval z, (A.whole_cover (A.cell.eval z)).mpr (Or.inr ⟨z, rfl⟩)⟩

@[simp] theorem SingleCriticalAssembly.cellToRounded_value
    (A : SingleCriticalAssembly f hb p Upper) (z : A.cell.Source) :
    (A.cellToRounded z : S) = A.cell.eval z := rfl

/-- SAME physical minimal EqvGen adjunction; no arbitrary kernel quotient. -/
abbrev SingleCriticalAssembly.PaddedQuotient (A : SingleCriticalAssembly f hb p Upper) :=
  SurfaceCriticalAttachmentTopology.Adjunction (f : S → ℝ)
    (f (p : S) - A.tuple.epsilon) A.cell.eval

def SingleCriticalAssembly.physicalFold (A : SingleCriticalAssembly f hb p Upper) :
    A.tuple.lower.Carrier ⊕ A.cell.Source → A.tuple.Rounded
  | .inl q => ⟨q.val, (A.whole_cover q.val).mpr (Or.inl q.property)⟩
  | .inr z => A.cellToRounded z

set_option backward.isDefEq.respectTransparency false in
 theorem SingleCriticalAssembly.exists_foldHomeomorph
    (A : SingleCriticalAssembly f hb p Upper) :
    ∃ E : A.PaddedQuotient ≃ₜ A.tuple.Rounded,
      ∀ z : A.tuple.lower.Carrier ⊕ A.cell.Source,
        E (SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
          (f (p : S) - A.tuple.epsilon) A.cell.eval z) = A.physicalFold z := by
  obtain ⟨E, hE, hInv, hQ⟩ := SurfaceCriticalAttachmentTopology.adjunction_to_union
    (f : S → ℝ) (f (p : S) - A.tuple.epsilon) A.cell.eval f.contMDiff.continuous
    A.cell.eval_continuous A.cell_original_isEmbedding.injective
  have hSet : {q : S | f q ≤ f (p : S) - A.tuple.epsilon ∨ q ∈ range A.cell.eval} =
      {q : S | roundedScalar f A.tuple.modification q ≤ f (p : S) - A.tuple.epsilon} := by
    ext q
    exact (A.whole_cover q).symm
  let H := Homeomorph.setCongr hSet
  refine ⟨E.trans H, ?_⟩
  intro z
  apply Subtype.ext
  change (H (E (SurfaceCriticalAttachmentTopology.classOf _ _ _ z)) : S) = _
  rw [hE]
  cases z <;> rfl

def SingleCriticalAssembly.foldHomeomorph (A : SingleCriticalAssembly f hb p Upper) :
    A.PaddedQuotient ≃ₜ A.tuple.Rounded := A.exists_foldHomeomorph.choose

@[simp] theorem SingleCriticalAssembly.foldHomeomorph_classOf
    (A : SingleCriticalAssembly f hb p Upper) (z : A.tuple.lower.Carrier ⊕ A.cell.Source) :
    A.foldHomeomorph (SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
      (f (p : S) - A.tuple.epsilon) A.cell.eval z) = A.physicalFold z :=
  A.exists_foldHomeomorph.choose_spec z

/-- Actual native upper endpoint, composed with the actual physical fold. -/
def SingleCriticalAssembly.wholeUpperHomeomorph (A : SingleCriticalAssembly f hb p Upper) :
    A.PaddedQuotient ≃ₜ A.tuple.upper.Carrier := by
  letI := A.tuple.upper.charts
  letI := A.tuple.roundedCharts
  exact A.foldHomeomorph.trans A.tuple.endpoint.symm.toHomeomorph



def bandClockInverse (ε : ℝ) (w : Plane) : Plane :=
  pairPlaneEquiv (w 0 / tau ε, w 1)

theorem bandClockInverse_smooth (ε : ℝ) : ContDiff ℝ ∞ (bandClockInverse ε) := by
  have h0 : ContDiff ℝ ∞ (fun w : Plane => w 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun w : Plane => w 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp ((h0.div_const (tau ε)).prodMk h1)

def bandClockDiffeomorph (ε : ℝ) (hε : 0 < ε) :
    Diffeomorph ordinaryModel ordinaryModel Plane Plane ∞ where
  toEquiv := {
    toFun := bandClockAmbient ε
    invFun := bandClockInverse ε
    left_inv := by
      intro w
      simp [bandClockAmbient, bandClockInverse, (tau_pos ε hε).ne']
    right_inv := by
      intro w
      apply pairPlaneEquiv.symm.injective
      simp only [bandClockAmbient, bandClockInverse, pair_zero, pair_one,
        ContinuousLinearEquiv.symm_apply_apply]
      change (tau ε * (w 0 / tau ε), w 1) = (w 0, w 1)
      apply Prod.ext
      · field_simp [(tau_pos ε hε).ne']
      · rfl }
  contMDiff_toFun := (bandClockAmbient_smooth ε).contMDiff
  contMDiff_invFun := (bandClockInverse_smooth ε).contMDiff

/-- Smooth inverse of the SAME ambient strip/clock map generating the padded band. -/
def bandAmbientDiffeomorph (ε : ℝ) (hε : 0 < ε) :
    Diffeomorph ordinaryModel ordinaryModel Plane Plane ∞ :=
  (bandClockDiffeomorph ε hε).trans (stripDiffeomorph ε hε)

theorem literalBandCoord_mfderiv_injective (ε : ℝ) (hε : 0 < ε) (z : Rect) :
    Injective (mfderiv rectModel ordinaryModel (bandCoord ε) z) := by
  have he : bandCoord ε = bandAmbientDiffeomorph ε hε ∘ rectCoordinates := by
    funext x
    change bandCoord ε x = stripAmbient ε (bandClockAmbient ε (rectCoordinates x))
    simp [bandCoord, bandClockAmbient, stripAmbient, rectCoordinates]
  rw [he, mfderiv_comp z
    (((bandAmbientDiffeomorph ε hε).contMDiff (rectCoordinates z)).mdifferentiableAt (by simp))
    ((rectCoordinates_contMDiff z).mdifferentiableAt (by simp))]
  exact ((bandAmbientDiffeomorph ε hε).mfderivToContinuousLinearEquiv
    (by simp) (rectCoordinates z)).injective.comp (rectCoordinates_mfderiv_injective z)

def literalBandMapInterior
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (z : Rect) :
    SurfaceInterior S := ψ.symm (bandCoord ε z)

omit [CompactSpace S] in
theorem literalBandMapInterior_contMDiff (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hS : SignedChart f p 1 ψ ε r) :
    ContMDiff rectModel ordinaryModel ∞ (literalBandMapInterior ψ ε) :=
  hS.1.2.2.2.2.1.comp_contMDiff (bandCoord_contMDiff ε hS.2.1)
    (bandCoord_target f p 1 ψ ε r hS)

omit [CompactSpace S] in
theorem literalBandMapInterior_mfderiv_injective (f : Scalar (S := S))
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hS : SignedChart f p 1 ψ ε r) (z : Rect) :
    Injective (mfderiv rectModel ordinaryModel (literalBandMapInterior ψ ε) z) := by
  have ht := bandCoord_target f p 1 ψ ε r hS z
  have hψ := (hS.1.2.2.2.2.1 _ ht).contMDiffAt (ψ.open_target.mem_nhds ht)
  have he : mfderiv rectModel ordinaryModel (literalBandMapInterior ψ ε) z =
      (mfderiv ordinaryModel ordinaryModel ψ.symm (bandCoord ε z)).comp
        (mfderiv rectModel ordinaryModel (bandCoord ε) z) :=
    mfderiv_comp z (hψ.mdifferentiableAt (by simp))
      ((bandCoord_contMDiff ε hS.2.1 z).mdifferentiableAt (by simp))
  rw [he]
  exact (signedChart_inverse_mfderiv_injective f p 1 ψ r hS.1 _ ht).comp
    (literalBandCoord_mfderiv_injective ε hS.2.1 z)

/-- Literal whole tau-band, including all corners, in the actual Rounded carrier. -/
def literalBandToRounded (f M : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hS : SignedChart f p 1 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hM : Modification f p 1 ψ ε r M Φ) : Rect → Rounded f M p ε :=
  fun z => ⟨bandMap ψ ε z, saddle_band_le f p ψ ε r hS M Φ hM z⟩

omit [CompactSpace S] in
theorem literalBandToRounded_contMDiff (f M : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hS : SignedChart f p 1 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hM : Modification f p 1 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hS M Φ hM
    ContMDiff rectModel boundaryModel ∞ (literalBandToRounded f M p ψ ε r hS Φ hM) := by
  letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hS M Φ hM
  apply (native_sublevel_lift_contMDiff_iff_original (roundedScalar f M)
    (rounded_boundary f M p 1 ψ ε r Φ hM hb) (f (p : S) - ε)
    (signed_chart_lower_regular f p 1 ψ ε r hS).1
    (rounded_lower_regular f M p 1 ψ ε r Φ hM) rectModel
    (literalBandToRounded f M p ψ ε r hS Φ hM)).mpr
  exact bandMap_contMDiff f p 1 ψ ε r hS

omit [CompactSpace S] in
theorem literalBandToRounded_mfderiv_injective (f M : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hS : SignedChart f p 1 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hM : Modification f p 1 ψ ε r M Φ) (z : Rect) :
    letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hS M Φ hM
    Injective (mfderiv rectModel boundaryModel
      (literalBandToRounded f M p ψ ε r hS Φ hM) z) := by
  letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hS M Φ hM
  let j := sublevelToInterior (roundedScalar f M)
    (rounded_boundary f M p 1 ψ ε r Φ hM hb) (f (p : S) - ε)
    (signed_chart_lower_regular f p 1 ψ ε r hS).1
  let k := literalBandToRounded f M p ψ ε r hS Φ hM
  have hj : ContMDiff boundaryModel ordinaryModel ∞ j :=
    native_sublevel_inclusion_contMDiff (roundedScalar f M)
      (rounded_boundary f M p 1 ψ ε r Φ hM hb) (f (p : S) - ε)
      (signed_chart_lower_regular f p 1 ψ ε r hS).1
      (rounded_lower_regular f M p 1 ψ ε r Φ hM)
  have hk := literalBandToRounded_contMDiff f M hb p ψ ε r hS Φ hM
  have he : j ∘ k = literalBandMapInterior ψ ε := by
    funext x
    apply Subtype.ext
    rfl
  have hi : Injective (mfderiv rectModel ordinaryModel (j ∘ k) z) := by
    rw [he]
    exact literalBandMapInterior_mfderiv_injective f p ψ ε r hS z
  rw [mfderiv_comp z ((hj (k z)).mdifferentiableAt (by simp))
    ((hk z).mdifferentiableAt (by simp))] at hi
  intro v w hvw
  apply hi
  exact congrArg (mfderiv boundaryModel ordinaryModel j (k z)) hvw

omit [CompactSpace S] in
theorem literalBandToRounded_isEmbedding (f M : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hS : SignedChart f p 1 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hM : Modification f p 1 ψ ε r M Φ) :
    Topology.IsEmbedding (literalBandToRounded f M p ψ ε r hS Φ hM) := by
  letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hS M Φ hM
  exact ((literalBandToRounded_contMDiff f M hb p ψ ε r hS Φ hM).continuous.isClosedEmbedding
    (fun x y he => (bandMap_injective f p 1 ψ ε r hS)
      (congrArg (fun q : Rounded f M p ε => (q : S)) he))).isEmbedding



theorem actualInteriorInclusion_mfderiv_injective (q : SurfaceInterior S) :
    Injective (mfderiv ordinaryModel boundaryModel
      (Subtype.val : SurfaceInterior S → S) q) := by
  have hm := (interior_inclusion_contMDiff q).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt ordinaryModel boundaryModel q
      (Subtype.val : SurfaceInterior S → S) =ᶠ[
        𝓝 ((extChartAt ordinaryModel q) q)] id := by
    simpa only [writtenInExtChartAt, ordinaryModel, extChartAt, interior_chartAt,
      Function.comp_def, mfld_simps] using interior_inclusion_coordinates_eventuallyEq q
  have hd : fderivWithin ℝ
      (writtenInExtChartAt ordinaryModel boundaryModel q
        (Subtype.val : SurfaceInterior S → S)) (range ordinaryModel)
          ((extChartAt ordinaryModel q) q) = ContinuousLinearMap.id ℝ Plane := by
    rw [show range ordinaryModel = univ by simp [ordinaryModel],
      fderivWithin_univ, hw.fderiv_eq, fderiv_id]
  unfold mfderiv
  rw [ite_eq_left hm, hd]
  intro v w hvw
  apply (tangentSpaceCastModel ordinaryModel q).injective
  apply (tangentSpaceCastModel boundaryModel (q : S)).symm.injective
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe] using hvw

theorem literalBandMap_mfderiv_injective (f : Scalar (S := S))
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hS : SignedChart f p 1 ψ ε r) (z : Rect) :
    Injective (mfderiv rectModel boundaryModel (bandMap ψ ε) z) := by
  have he : bandMap ψ ε =
      (Subtype.val : SurfaceInterior S → S) ∘ literalBandMapInterior ψ ε := rfl
  rw [he, mfderiv_comp z
    ((interior_inclusion_contMDiff (literalBandMapInterior ψ ε z)).mdifferentiableAt (by simp))
    ((literalBandMapInterior_contMDiff f p ψ ε r hS z).mdifferentiableAt (by simp))]
  exact (actualInteriorInclusion_mfderiv_injective _).comp
    (literalBandMapInterior_mfderiv_injective f p ψ ε r hS z)

theorem actualDiskMap_mfderiv_injective (f : Scalar (S := S))
    (p : SurfaceInterior S) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r R : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hR : 0 < R) (hRr : R ≤ r)
    (d : StandardDiskManifold.Disk) :
    Injective (mfderiv boundaryModel boundaryModel (diskMap ψ R) d) := by
  have he : diskMap ψ R =
      (Subtype.val : SurfaceInterior S → S) ∘ diskMapInterior ψ R := rfl
  rw [he, mfderiv_comp d
    ((interior_inclusion_contMDiff (diskMapInterior ψ R d)).mdifferentiableAt (by simp))
    ((diskMapInterior_contMDiff f p idx ψ r R hCore hR hRr d).mdifferentiableAt (by simp))]
  exact (actualInteriorInclusion_mfderiv_injective _).comp
    (diskMapInterior_mfderiv_injective f p idx ψ r R hCore hR hRr d)

/-- Actual native original inclusion rank, with no full Unit diffeomorphism. -/
theorem actualNativeSublevel_original_mfderiv_injective
    (h : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (a : ℝ) (ha : a < 1)
    (hRegular : ∀ q : S, h q = a → ¬IsCritical h q) (q : Sublevel (h : S → ℝ) a) :
    letI := nativeSublevelChartedSpace h hb a ha hRegular
    Injective (mfderiv boundaryModel boundaryModel
      (Subtype.val : Sublevel (h : S → ℝ) a → S) q) := by
  letI := nativeSublevelChartedSpace h hb a ha hRegular
  let j := sublevelToInterior h hb a ha
  have he : (Subtype.val : Sublevel (h : S → ℝ) a → S) =
      (Subtype.val : SurfaceInterior S → S) ∘ j := rfl
  rw [he, mfderiv_comp q
    ((interior_inclusion_contMDiff (j q)).mdifferentiableAt (by simp))
    ((native_sublevel_inclusion_contMDiff h hb a ha hRegular q).mdifferentiableAt (by simp))]
  exact (actualInteriorInclusion_mfderiv_injective _).comp
    ((native_sublevel_inclusion_isImmersion h hb a ha hRegular).isImmersion.mfderiv_injective
      (by simp) q)


/-- Every literal canonical cell has actual all-point native original rank and embedding. -/
theorem SingleCriticalAssembly.cell_original_nativeRegular
    (A : SingleCriticalAssembly f hb p Upper) : A.cell.nativeRegular A.cell.eval := by
  classical
  by_cases h0 : A.tuple.index = 0
  · have hS : SignedChart f p 0 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
      simpa only [h0] using A.tuple.signed
    have hrad := signed_disk_radii f p 0 A.tuple.chart A.tuple.epsilon A.tuple.radius hS
    have he := congrArg (fun C : PhysicalCell S => C.nativeRegular C.eval)
      (canonicalPaddedCell_birth A.tuple h0)
    apply he.mpr
    change ContMDiff boundaryModel boundaryModel ∞
        (diskMap A.tuple.chart (Real.sqrt (2 * A.tuple.epsilon))) ∧
      (∀ d, Injective (mfderiv boundaryModel boundaryModel
        (diskMap A.tuple.chart (Real.sqrt (2 * A.tuple.epsilon))) d)) ∧ _
    refine ⟨canonicalBirthSmooth A.tuple h0, ?_, ?_⟩
    · exact actualDiskMap_mfderiv_injective f p 0 A.tuple.chart A.tuple.radius
        (Real.sqrt (2 * A.tuple.epsilon)) hS.1 hrad.1 hrad.2.1.le
    · have hm := signed_chart_endpoint_maps f hb p 0 A.tuple.chart A.tuple.epsilon
        A.tuple.radius hS A.tuple.lower_lt A.tuple.lower_regular
      change _ ∧ _ ∧ _ ∧ _ at hm
      exact hm.2.1
  · by_cases h1 : A.tuple.index = 1
    · have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
        simpa only [h1] using A.tuple.signed
      have he := congrArg (fun C : PhysicalCell S => C.nativeRegular C.eval)
        (canonicalPaddedCell_saddle A.tuple h1)
      apply he.mpr
      change ContMDiff rectModel boundaryModel ∞
          (bandMap A.tuple.chart A.tuple.epsilon) ∧
        (∀ z, Injective (mfderiv rectModel boundaryModel
          (bandMap A.tuple.chart A.tuple.epsilon) z)) ∧ _
      exact ⟨bandMap_contMDiff f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius hS,
        literalBandMap_mfderiv_injective f p A.tuple.chart A.tuple.epsilon A.tuple.radius hS,
        bandMap_isEmbedding f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius hS⟩
    · have h2 : A.tuple.index = 2 := by
        apply Fin.ext
        have hi := A.tuple.index.isLt
        have h0' : A.tuple.index.val ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : A.tuple.index.val ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      have hS : SignedChart f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
        simpa only [h2] using A.tuple.signed
      have hrad := signed_disk_radii f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius hS
      have he := congrArg (fun C : PhysicalCell S => C.nativeRegular C.eval)
        (canonicalPaddedCell_cap A.tuple h2)
      apply he.mpr
      change ContMDiff boundaryModel boundaryModel ∞
          (diskMap A.tuple.chart (Real.sqrt A.tuple.epsilon)) ∧
        (∀ d, Injective (mfderiv boundaryModel boundaryModel
          (diskMap A.tuple.chart (Real.sqrt A.tuple.epsilon)) d)) ∧ _
      refine ⟨canonicalCapSmooth A.tuple h2, ?_, ?_⟩
      · exact actualDiskMap_mfderiv_injective f p 2 A.tuple.chart A.tuple.radius
          (Real.sqrt A.tuple.epsilon) hS.1 hrad.2.2.1 hrad.2.2.2.le
      · have hm := signed_chart_endpoint_maps f hb p 2 A.tuple.chart A.tuple.epsilon
          A.tuple.radius hS A.tuple.lower_lt A.tuple.lower_regular
        change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hm
        exact hm.2.1



theorem SingleCriticalAssembly.lower_compact (A : SingleCriticalAssembly f hb p Upper) :
    CompactSpace A.tuple.lower.Carrier := by
  exact isCompact_iff_compactSpace.mp
    ((isClosed_le f.contMDiff.continuous continuous_const).isCompact)

theorem SingleCriticalAssembly.paddedQuotient_compact (A : SingleCriticalAssembly f hb p Upper) :
    CompactSpace A.PaddedQuotient := by
  letI : CompactSpace (SurfaceCriticalAttachmentTopology.OldCut (f : S → ℝ)
      (f (p : S) - A.tuple.epsilon)) := A.lower_compact
  exact inferInstance

theorem SingleCriticalAssembly.paddedQuotient_t2 (A : SingleCriticalAssembly f hb p Upper) :
    T2Space A.PaddedQuotient := A.foldHomeomorph.isEmbedding.t2Space

theorem SingleCriticalAssembly.physicalFold_continuous
    (A : SingleCriticalAssembly f hb p Upper) : Continuous A.physicalFold := by
  have he : A.physicalFold = A.foldHomeomorph ∘
      SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
        (f (p : S) - A.tuple.epsilon) A.cell.eval := by
    funext z
    exact (A.foldHomeomorph_classOf z).symm
  rw [he]
  exact A.foldHomeomorph.continuous.comp continuous_quotient_mk'

theorem SingleCriticalAssembly.physicalFold_surjective
    (A : SingleCriticalAssembly f hb p Upper) : Surjective A.physicalFold := by
  intro q
  obtain ⟨z, hz⟩ := Quotient.exists_rep (A.foldHomeomorph.symm q)
  have hz' : SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
      (f (p : S) - A.tuple.epsilon) A.cell.eval z = A.foldHomeomorph.symm q := hz
  refine ⟨z, ?_⟩
  rw [← A.foldHomeomorph_classOf z, hz', A.foldHomeomorph.apply_symm_apply]

/-- Properness comes from compact actual old and compact actual Disk/Rect. -/
theorem SingleCriticalAssembly.physicalFold_isProperMap
    (A : SingleCriticalAssembly f hb p Upper) : IsProperMap A.physicalFold := by
  letI := A.lower_compact
  exact A.physicalFold_continuous.isProperMap

theorem SingleCriticalAssembly.physicalFold_isQuotientMap
    (A : SingleCriticalAssembly f hb p Upper) : IsQuotientMap A.physicalFold :=
  A.physicalFold_isProperMap.isClosedMap.isQuotientMap
    A.physicalFold_continuous A.physicalFold_surjective

/-- Both inverse branches are literal quotient classes, including the entire seam. -/
@[simp] theorem SingleCriticalAssembly.foldHomeomorph_symm_physicalFold
    (A : SingleCriticalAssembly f hb p Upper)
    (z : A.tuple.lower.Carrier ⊕ A.cell.Source) :
    A.foldHomeomorph.symm (A.physicalFold z) =
      SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
        (f (p : S) - A.tuple.epsilon) A.cell.eval z := by
  rw [← A.foldHomeomorph_classOf z, A.foldHomeomorph.symm_apply_apply]

theorem SingleCriticalAssembly.classOf_eq_iff_physicalFold
    (A : SingleCriticalAssembly f hb p Upper)
    (x y : A.tuple.lower.Carrier ⊕ A.cell.Source) :
    SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
        (f (p : S) - A.tuple.epsilon) A.cell.eval x =
      SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
        (f (p : S) - A.tuple.epsilon) A.cell.eval y ↔
      A.physicalFold x = A.physicalFold y := by
  constructor
  · intro h
    rw [← A.foldHomeomorph_classOf x, ← A.foldHomeomorph_classOf y, h]
  · intro h
    apply A.foldHomeomorph.injective
    simpa only [A.foldHomeomorph_classOf] using h

/-- The quotient is preserved on every open Rounded patch. -/
theorem SingleCriticalAssembly.physicalFold_openRestriction_isQuotientMap
    (A : SingleCriticalAssembly f hb p Upper)
    (V : Set A.tuple.Rounded) (hV : IsOpen V) :
    IsQuotientMap (V.restrictPreimage A.physicalFold) :=
  A.physicalFold_isQuotientMap.restrictPreimage_isOpen hV

/-- Time-product descent uses proper × identity; no product-quotient assumption. -/
theorem SingleCriticalAssembly.timedPhysicalFold_isProperMap
    (A : SingleCriticalAssembly f hb p Upper)
    (T : Type v) [TopologicalSpace T] :
    IsProperMap (Prod.map (id : T → T) A.physicalFold) :=
  isProperMap_id.prodMap A.physicalFold_isProperMap

theorem SingleCriticalAssembly.timedPhysicalFold_surjective
    (A : SingleCriticalAssembly f hb p Upper)
    (T : Type v) [TopologicalSpace T] :
    Surjective (Prod.map (id : T → T) A.physicalFold) := by
  rintro ⟨t, q⟩
  obtain ⟨z, hz⟩ := A.physicalFold_surjective q
  exact ⟨(t, z), Prod.ext rfl hz⟩

theorem SingleCriticalAssembly.timedPhysicalFold_isQuotientMap
    (A : SingleCriticalAssembly f hb p Upper)
    (T : Type v) [TopologicalSpace T] :
    IsQuotientMap (Prod.map (id : T → T) A.physicalFold) :=
  (A.timedPhysicalFold_isProperMap T).isClosedMap.isQuotientMap
    (A.timedPhysicalFold_isProperMap T).continuous
    (A.timedPhysicalFold_surjective T)

/-- Actual whole native Transport endpoint on every physical quotient branch. -/
theorem SingleCriticalAssembly.wholeUpperHomeomorph_classOf
    (A : SingleCriticalAssembly f hb p Upper)
    (z : A.tuple.lower.Carrier ⊕ A.cell.Source) :
    letI := A.tuple.upper.charts
    letI := A.tuple.roundedCharts
    A.wholeUpperHomeomorph (SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
      (f (p : S) - A.tuple.epsilon) A.cell.eval z) =
      A.tuple.endpoint.symm (A.physicalFold z) := by
  letI := A.tuple.upper.charts
  letI := A.tuple.roundedCharts
  change A.tuple.endpoint.symm
    (A.foldHomeomorph (SurfaceCriticalAttachmentTopology.classOf _ _ _ z)) = _
  rw [A.foldHomeomorph_classOf]

theorem SingleCriticalAssembly.wholeUpperHomeomorph_symm_value
    (A : SingleCriticalAssembly f hb p Upper) (q : A.tuple.upper.Carrier) :
    letI := A.tuple.upper.charts
    letI := A.tuple.roundedCharts
    A.wholeUpperHomeomorph.symm q = A.foldHomeomorph.symm (A.tuple.endpoint q) := by
  letI := A.tuple.upper.charts
  letI := A.tuple.roundedCharts
  rfl



theorem actualNativeSublevel_regular_lift
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (h : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (a : ℝ) (ha : a < 1)
    (hRegular : ∀ q : S, h q = a → ¬IsCritical h q)
    (k : X → Sublevel (h : S → ℝ) a)
    (hSmooth : ContMDiff J boundaryModel ∞ (fun x => (k x : S)))
    (hRank : ∀ x, Injective (mfderiv J boundaryModel (fun x => (k x : S)) x))
    (hEmbedding : Topology.IsEmbedding (fun x => (k x : S))) :
    letI := nativeSublevelChartedSpace h hb a ha hRegular
    ContMDiff J boundaryModel ∞ k ∧
      (∀ x, Injective (mfderiv J boundaryModel k x)) ∧ Topology.IsEmbedding k := by
  letI := nativeSublevelChartedSpace h hb a ha hRegular
  have hk := (native_sublevel_lift_contMDiff_iff_original h hb a ha hRegular J k).mpr hSmooth
  have hj := native_sublevel_original_inclusion_contMDiff h hb a ha hRegular
  refine ⟨hk, ?_, ?_⟩
  · intro x
    have hi : Injective (mfderiv J boundaryModel
        ((Subtype.val : Sublevel (h : S → ℝ) a → S) ∘ k) x) := hRank x
    rw [mfderiv_comp x ((hj (k x)).mdifferentiableAt (by simp))
      ((hk x).mdifferentiableAt (by simp))] at hi
    intro v w hvw
    apply hi
    exact congrArg (mfderiv boundaryModel boundaryModel
      (Subtype.val : Sublevel (h : S → ℝ) a → S) (k x)) hvw
  · exact Topology.IsEmbedding.subtypeVal.of_comp_iff.mp hEmbedding

/-- Case-native Disk/Rect lifting preserves the SAME source dictionaries. -/
theorem PhysicalCell.nativeRegular_lift
    (C : PhysicalCell S) (h : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (a : ℝ) (ha : a < 1)
    (hRegular : ∀ q : S, h q = a → ¬IsCritical h q)
    (k : C.Source → Sublevel (h : S → ℝ) a)
    (hValue : ∀ z, (k z : S) = C.eval z)
    (hC : C.nativeRegular C.eval) :
    letI := nativeSublevelChartedSpace h hb a ha hRegular
    C.nativeRegular k := by
  letI := nativeSublevelChartedSpace h hb a ha hRegular
  cases C with
  | birth j =>
    have he : (fun z => (k z : S)) = (j : StandardDiskManifold.Disk → S) := funext hValue
    change ContMDiff boundaryModel boundaryModel ∞ (j : StandardDiskManifold.Disk → S) ∧
      (∀ d, Injective (mfderiv boundaryModel boundaryModel j d)) ∧ Topology.IsEmbedding j at hC
    exact actualNativeSublevel_regular_lift boundaryModel h hb a ha hRegular k
      (he.symm ▸ hC.1) (he.symm ▸ hC.2.1) (he.symm ▸ hC.2.2)
  | saddle j =>
    have he : (fun z => (k z : S)) = (j : Rect → S) := funext hValue
    change ContMDiff rectModel boundaryModel ∞ (j : Rect → S) ∧
      (∀ z, Injective (mfderiv rectModel boundaryModel j z)) ∧ Topology.IsEmbedding j at hC
    exact actualNativeSublevel_regular_lift rectModel h hb a ha hRegular k
      (he.symm ▸ hC.1) (he.symm ▸ hC.2.1) (he.symm ▸ hC.2.2)
  | cap j =>
    have he : (fun z => (k z : S)) = (j : StandardDiskManifold.Disk → S) := funext hValue
    change ContMDiff boundaryModel boundaryModel ∞ (j : StandardDiskManifold.Disk → S) ∧
      (∀ d, Injective (mfderiv boundaryModel boundaryModel j d)) ∧ Topology.IsEmbedding j at hC
    exact actualNativeSublevel_regular_lift boundaryModel h hb a ha hRegular k
      (he.symm ▸ hC.1) (he.symm ▸ hC.2.1) (he.symm ▸ hC.2.2)

/-- Full native regularity of the computed canonical cell in SAME actual Rounded. -/
theorem SingleCriticalAssembly.cellToRounded_nativeRegular
    (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.tuple.roundedCharts
    A.cell.nativeRegular A.cellToRounded := by
  letI := A.tuple.roundedCharts
  exact PhysicalCell.nativeRegular_lift A.cell (roundedScalar f A.tuple.modification)
    (rounded_boundary f A.tuple.modification p A.tuple.index A.tuple.chart
      A.tuple.epsilon A.tuple.radius A.tuple.localTimeMap A.tuple.modificationProof hb)
    (f (p : S) - A.tuple.epsilon)
    (signed_chart_lower_regular f p A.tuple.index A.tuple.chart A.tuple.epsilon
      A.tuple.radius A.tuple.signed).1
    (rounded_lower_regular f A.tuple.modification p A.tuple.index A.tuple.chart
      A.tuple.epsilon A.tuple.radius A.tuple.localTimeMap A.tuple.modificationProof)
    A.cellToRounded (fun _ => rfl) A.cell_original_nativeRegular

end CanonicalCell

section NativeHomeomorphTransfer
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [IsManifold boundaryModel ∞ X]

/-- The canonical Mathlib homeomorphism pushforward of the actual native atlas. -/
@[instance_reducible] def homeomorphNativeCharts (e : X ≃ₜ Y) : ChartedSpace HalfPlane Y :=
  e.chartedSpace

/-- Actual local inverses of a homeomorphism equal its inverse on their whole sources. -/
theorem homeomorph_localInverse_eq (e : X ≃ₜ Y) (x : X) {y : Y}
    (hy : y ∈ (e.isLocalHomeomorph.localInverseAt x).source) :
    e.isLocalHomeomorph.localInverseAt x y = e.symm y := by
  apply e.injective
  rw [e.isLocalHomeomorph.apply_localInverseAt_of_mem hy, e.apply_symm_apply]

/-- Smoothness of every transition in the canonical pushed atlas, proved by the
actual source restrictions and native chart transitions. -/
theorem homeomorphNative_isManifold (e : X ≃ₜ Y) :
    letI := homeomorphNativeCharts e
    IsManifold boundaryModel ∞ Y := by
  letI := homeomorphNativeCharts e
  let g : Y → X := e.surjective.hasRightInverse.choose
  let L (q : Y) := e.isLocalHomeomorph.localInverseAt (g q)
  let c (q : Y) := chartAt HalfPlane (g q)
  apply isManifold_of_contDiffOn boundaryModel ∞ Y
  intro b b' hb hb'
  change b ∈ {(L q).trans (c q) | q : Y} at hb
  change b' ∈ {(L q).trans (c q) | q : Y} at hb'
  rcases hb with ⟨q, rfl⟩
  rcases hb' with ⟨q', rfl⟩
  have hseq (z : HalfPlane) : ((L q).trans (c q)).symm z = e ((c q).symm z) := by
    simp only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, L,
      IsLocalHomeomorph.localInverseAt_symm]
  have hmem (z : HalfPlane)
      (hz : z ∈ (((L q).trans (c q)).symm.trans ((L q').trans (c q'))).source) :
      z ∈ ((c q).symm.trans (c q')).source ∧
        (((L q).trans (c q)).symm.trans ((L q').trans (c q'))) z =
          ((c q).symm.trans (c q')) z := by
    have hz' : (z ∈ (c q).target ∧ (c q).symm z ∈ (L q).target) ∧
        (((L q).trans (c q)).symm z ∈ (L q').source ∧
          (L q') (((L q).trans (c q)).symm z) ∈ (c q').source) := by
      simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] using hz
    have hid : (L q') (((L q).trans (c q)).symm z) = (c q).symm z := by
      apply e.injective
      rw [e.isLocalHomeomorph.apply_localInverseAt_of_mem hz'.2.1, hseq]
    constructor
    · change z ∈ (c q).target ∧ (c q).symm z ∈ (c q').source
      refine ⟨hz'.1.1, ?_⟩
      rw [← hid]
      exact hz'.2.2
    · simp only [OpenPartialHomeomorph.trans_apply, hid]
  have hc := ((contDiffGroupoid ∞ boundaryModel).compatible
    (chart_mem_atlas HalfPlane (g q)) (chart_mem_atlas HalfPlane (g q'))).1
  refine (hc.mono ?_).congr ?_
  · intro z hz
    exact ⟨(hmem (boundaryModel.symm z) hz.1).1, hz.2⟩
  · intro z hz
    exact congrArg boundaryModel (hmem (boundaryModel.symm z) hz.1).2


/-- The canonical chosen right inverse is the actual whole inverse. -/
theorem homeomorph_chosenRightInverse (e : X ≃ₜ Y) (y : Y) :
    e.surjective.hasRightInverse.choose y = e.symm y := by
  apply e.injective
  rw [e.surjective.hasRightInverse.choose_spec y, e.apply_symm_apply]

/-- Actual selected chart, with its chosen-center expressed through the whole inverse. -/
theorem homeomorph_chartAt_formula (e : X ≃ₜ Y) (y : Y) :
    letI := homeomorphNativeCharts e
    chartAt HalfPlane y = (e.isLocalHomeomorph.localInverseAt (e.symm y)).trans
      (chartAt HalfPlane (e.symm y)) := by
  letI := homeomorphNativeCharts e
  change (e.isLocalHomeomorph.localInverseAt (e.surjective.hasRightInverse.choose y)).trans
      (chartAt HalfPlane (e.surjective.hasRightInverse.choose y)) = _
  rw [homeomorph_chosenRightInverse]


/-- Whole inverse extended-chart expression of the canonical selected atlas. -/
theorem homeomorph_extChartAt_symm (e : X ≃ₜ Y) (y : Y) :
    letI := homeomorphNativeCharts e
    ((extChartAt boundaryModel y).symm : Plane → Y) =
      fun z => e ((extChartAt boundaryModel (e.symm y)).symm z) := by
  letI := homeomorphNativeCharts e
  funext z
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, homeomorph_chartAt_formula,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
    IsLocalHomeomorph.localInverseAt_symm]

/-- The actual selected chart sends its basepoint to the original inverse-basepoint chart. -/
theorem homeomorph_extChartAt_center (e : X ≃ₜ Y) (y : Y) :
    letI := homeomorphNativeCharts e
    extChartAt boundaryModel y y = extChartAt boundaryModel (e.symm y) (e.symm y) := by
  letI := homeomorphNativeCharts e
  have hL : e.isLocalHomeomorph.localInverseAt (e.symm y) y = e.symm y := by
    simpa only [e.apply_symm_apply] using
      (e.isLocalHomeomorph.localInverseAt_apply_self (x := e.symm y))
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, homeomorph_chartAt_formula,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, hL]

/-- The whole inverse, not merely a local selected inverse, is native infinity smooth. -/
theorem homeomorphNative_symm_contMDiff (e : X ≃ₜ Y) :
    letI := homeomorphNativeCharts e
    ContMDiff boundaryModel boundaryModel ∞ e.symm := by
  letI := homeomorphNativeCharts e
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have hc := (contMDiffAt_iff.mp (contMDiff_id (I := boundaryModel) (n := ∞) (e.symm y))).2
  rw [homeomorph_extChartAt_center]
  have heq : (extChartAt boundaryModel (e.symm y) ∘ e.symm ∘
      (extChartAt boundaryModel y).symm) =
      (extChartAt boundaryModel (e.symm y) ∘ (extChartAt boundaryModel (e.symm y)).symm) := by
    funext z
    simp only [homeomorph_extChartAt_symm, Function.comp_apply, e.symm_apply_apply]
  rw [heq]
  simpa only [Function.comp_id, id_comp, id_eq] using hc

/-- The whole forward map is smooth from actual equality germs in the selected local inverse source. -/
theorem homeomorphNative_contMDiff (e : X ≃ₜ Y) :
    letI := homeomorphNativeCharts e
    ContMDiff boundaryModel boundaryModel ∞ e := by
  letI := homeomorphNativeCharts e
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  let L := e.isLocalHomeomorph.localInverseAt x
  have hs : ∀ᶠ t in 𝓝 x, e t ∈ L.source :=
    e.continuous.continuousAt.eventually
      (L.open_source.mem_nhds e.isLocalHomeomorph.apply_self_mem_localInverseAt_source)
  have ht : Tendsto (extChartAt boundaryModel x).symm
      (𝓝[range boundaryModel] (extChartAt boundaryModel x x)) (𝓝 x) := by
    rw [Tendsto, map_extChartAt_symm_nhdsWithin_range' (mem_extChartAt_source x)]
  have hw : (extChartAt boundaryModel (e x) ∘ e ∘ (extChartAt boundaryModel x).symm) =ᶠ[
      𝓝[range boundaryModel] (extChartAt boundaryModel x x)]
      (extChartAt boundaryModel x ∘ (extChartAt boundaryModel x).symm) := by
    filter_upwards [ht.eventually hs] with z hz
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe, homeomorph_chartAt_formula,
      e.symm_apply_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    have hh := (homeomorph_localInverse_eq e x hz).trans
      (e.symm_apply_apply ((extChartAt boundaryModel x).symm z))
    exact congrArg (fun t : X => boundaryModel (chartAt HalfPlane x t)) hh
  have hc := (contMDiffAt_iff.mp (contMDiff_id (I := boundaryModel) (n := ∞) x)).2
  apply (show ContDiffWithinAt ℝ ∞
    (extChartAt boundaryModel x ∘ (extChartAt boundaryModel x).symm)
    (range boundaryModel) (extChartAt boundaryModel x x) from by
      simpa only [Function.comp_id, id_comp, id_eq] using hc).congr_of_eventuallyEq_of_mem hw
  exact mem_range.mpr ⟨chartAt HalfPlane x x, rfl⟩

/-- Canonical native diffeomorphism of the actual homeomorphism with both whole inverse proofs. -/
def homeomorphNativeDiffeomorph (e : X ≃ₜ Y) :
    letI := homeomorphNativeCharts e
    Diffeomorph boundaryModel boundaryModel X Y ∞ := by
  letI := homeomorphNativeCharts e
  exact { toEquiv := e.toEquiv
          contMDiff_toFun := homeomorphNative_contMDiff e
          contMDiff_invFun := homeomorphNative_symm_contMDiff e }

end NativeHomeomorphTransfer

variable {f : Scalar (S := S)}
  {hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1}
  {p : SurfaceInterior S} {Upper : ℝ}

/-- Actual Rounded native manifold, from the same rounded scalar and regular lower level. -/
theorem CriticalTuple.rounded_isManifold (A : CriticalTuple f hb p Upper) :
    letI := A.roundedCharts
    IsManifold boundaryModel ∞ A.Rounded := by
  exact native_sublevel_isManifold (roundedScalar f A.modification)
    (rounded_boundary f A.modification p A.index A.chart A.epsilon A.radius
      A.localTimeMap A.modificationProof hb)
    (f (p : S) - A.epsilon)
    (signed_chart_lower_regular f p A.index A.chart A.epsilon A.radius A.signed).1
    (rounded_lower_regular f A.modification p A.index A.chart A.epsilon A.radius
      A.localTimeMap A.modificationProof)

/-- The canonical native atlas on the actual minimal physical quotient. -/
@[instance_reducible] def SingleCriticalAssembly.quotientCharts
    (A : SingleCriticalAssembly f hb p Upper) : ChartedSpace HalfPlane A.PaddedQuotient := by
  letI := A.tuple.roundedCharts
  exact homeomorphNativeCharts A.foldHomeomorph.symm

/-- Every actual mixed quotient transition is smooth in that selected native atlas. -/
theorem SingleCriticalAssembly.quotient_isManifold (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.quotientCharts
    IsManifold boundaryModel ∞ A.PaddedQuotient := by
  letI := A.tuple.roundedCharts
  letI := A.tuple.rounded_isManifold
  exact homeomorphNative_isManifold A.foldHomeomorph.symm

/-- SAME actual physical fold, now a whole native diffeomorphism on the minimal quotient. -/
def SingleCriticalAssembly.foldNativeDiffeomorph (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.tuple.roundedCharts
    letI := A.quotientCharts
    Diffeomorph boundaryModel boundaryModel A.PaddedQuotient A.tuple.Rounded ∞ := by
  letI := A.tuple.roundedCharts
  letI := A.tuple.rounded_isManifold
  letI := A.quotientCharts
  exact (homeomorphNativeDiffeomorph A.foldHomeomorph.symm).symm

/-- Both whole endpoint maps are native infinity smooth in the independently generated upper atlas. -/
def SingleCriticalAssembly.wholeUpperNativeDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.quotientCharts
    letI := A.tuple.upper.charts
    Diffeomorph boundaryModel boundaryModel A.PaddedQuotient A.tuple.upper.Carrier ∞ := by
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  letI := A.tuple.upper.charts
  exact A.foldNativeDiffeomorph.trans A.tuple.endpoint.symm


/-- The actual old inclusion into SAME Rounded is physical identity. -/
def SingleCriticalAssembly.oldToRounded (A : SingleCriticalAssembly f hb p Upper)
    (q : A.tuple.lower.Carrier) : A.tuple.Rounded := A.physicalFold (.inl q)

@[simp] theorem SingleCriticalAssembly.oldToRounded_value
    (A : SingleCriticalAssembly f hb p Upper) (q : A.tuple.lower.Carrier) :
    (A.oldToRounded q : S) = q.val := rfl

/-- Full native old identity embedding with actual rank; no boundary preservation assertion. -/
theorem SingleCriticalAssembly.oldToRounded_nativeRegular
    (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.tuple.lower.charts
    letI := A.tuple.roundedCharts
    ContMDiff boundaryModel boundaryModel ∞ A.oldToRounded ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel A.oldToRounded q)) ∧
      Topology.IsEmbedding A.oldToRounded := by
  letI := A.tuple.lower.charts
  letI := A.tuple.roundedCharts
  letI : ChartedSpace HalfPlane (Sublevel (f : S → ℝ) (f (p : S) - A.tuple.epsilon)) :=
    A.tuple.lower.charts
  have hj : ContMDiff boundaryModel boundaryModel ∞
      (fun q : A.tuple.lower.Carrier => (A.oldToRounded q : S)) := by
    exact (interior_inclusion_contMDiff (S := S)).comp
      (native_sublevel_inclusion_contMDiff f hb (f (p : S) - A.tuple.epsilon)
        A.tuple.lower_lt A.tuple.lower_regular)
  have hr : ∀ q : A.tuple.lower.Carrier, Injective (mfderiv boundaryModel boundaryModel
      (fun q : A.tuple.lower.Carrier => (A.oldToRounded q : S)) q) := by
    exact actualNativeSublevel_original_mfderiv_injective f hb
      (f (p : S) - A.tuple.epsilon) A.tuple.lower_lt A.tuple.lower_regular
  have he : Topology.IsEmbedding (fun q : A.tuple.lower.Carrier => (A.oldToRounded q : S)) :=
    Topology.IsEmbedding.subtypeVal
  exact actualNativeSublevel_regular_lift boundaryModel (roundedScalar f A.tuple.modification)
    (rounded_boundary f A.tuple.modification p A.tuple.index A.tuple.chart
      A.tuple.epsilon A.tuple.radius A.tuple.localTimeMap A.tuple.modificationProof hb)
    (f (p : S) - A.tuple.epsilon) A.tuple.lower_lt
    (rounded_lower_regular f A.tuple.modification p A.tuple.index A.tuple.chart
      A.tuple.epsilon A.tuple.radius A.tuple.localTimeMap A.tuple.modificationProof)
    A.oldToRounded hj hr he

/-- Only the actual image of the old physical identity. -/
abbrev SingleCriticalAssembly.OldImage (A : SingleCriticalAssembly f hb p Upper) :=
  Set.range A.oldToRounded

/-- Actual old-to-image homeomorphism, obtained from the proved identity embedding. -/
def SingleCriticalAssembly.oldImageHomeomorph (A : SingleCriticalAssembly f hb p Upper) :
    A.tuple.lower.Carrier ≃ₜ A.OldImage := by
  letI := A.tuple.lower.charts
  letI := A.tuple.roundedCharts
  exact A.oldToRounded_nativeRegular.2.2.toHomeomorph

/-- The native old image atlas; this does not replace the whole Rounded atlas. -/
@[instance_reducible] def SingleCriticalAssembly.oldImageCharts
    (A : SingleCriticalAssembly f hb p Upper) : ChartedSpace HalfPlane A.OldImage := by
  letI := A.tuple.lower.charts
  exact homeomorphNativeCharts A.oldImageHomeomorph

/-- Actual whole old-image inverse smoothness, on precisely the old image. -/
def SingleCriticalAssembly.oldImageNativeDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.tuple.lower.charts
    letI := A.oldImageCharts
    Diffeomorph boundaryModel boundaryModel A.tuple.lower.Carrier A.OldImage ∞ := by
  letI := A.tuple.lower.charts
  letI : IsManifold boundaryModel ∞ A.tuple.lower.Carrier :=
    native_sublevel_isManifold f hb (f (p : S) - A.tuple.epsilon)
      A.tuple.lower_lt A.tuple.lower_regular
  letI := A.oldImageCharts
  exact homeomorphNativeDiffeomorph A.oldImageHomeomorph


/-- Actual original f=a closed saddle arcs, generated from the SAME signed tuple.
They are distinguished from the outer faces of the padded tau-band. -/
theorem SingleCriticalAssembly.exists_trueAttachingArcs
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) :
    letI := nativeOriginalLevelChartedSpace f hb (f (p : S) - A.tuple.epsilon)
      A.tuple.lower_lt A.tuple.lower_regular
    ∃ arcs : Fin 2 → J → OriginalLevel f (f (p : S) - A.tuple.epsilon),
      (∀ i : Fin 2,
        ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (arcs i) ∧ Topology.IsEmbedding (arcs i) ∧
        (∀ y : J, (arcs i y : S) = (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S))) ∧
      Disjoint (range (arcs 0)) (range (arcs 1)) := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  letI := nativeOriginalLevelChartedSpace f hb (f (p : S) - A.tuple.epsilon)
    A.tuple.lower_lt A.tuple.lower_regular
  obtain ⟨arcs, hs, hd⟩ := exists_native_attaching_arcs f hb p A.tuple.chart
    A.tuple.epsilon A.tuple.radius hS A.tuple.lower_lt A.tuple.lower_regular
  exact ⟨arcs, fun i => ⟨(hs i).1, (hs i).2.1, fun y => ((hs i).2.2 y).1⟩, hd⟩

/-- Actual whole original cap Circle, generated from the SAME tuple and literal disk map. -/
theorem SingleCriticalAssembly.exists_trueAttachingCircle
    (A : SingleCriticalAssembly f hb p Upper) (h2 : A.tuple.index = 2) :
    letI := nativeOriginalLevelChartedSpace f hb (f (p : S) - A.tuple.epsilon)
      A.tuple.lower_lt A.tuple.lower_regular
    ∃ circle : Circle → OriginalLevel f (f (p : S) - A.tuple.epsilon),
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ circle ∧ Topology.IsEmbedding circle ∧
      (∀ z : Circle, (circle z : S) =
        (A.tuple.chart.symm (Real.sqrt A.tuple.epsilon • γ z) : S) ∧
        diskMap A.tuple.chart (Real.sqrt A.tuple.epsilon)
          (StandardDiskManifold.boundaryCircle z) = (circle z : S)) := by
  have hS : SignedChart f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h2] using A.tuple.signed
  exact exists_native_attaching_circle f hb p A.tuple.chart A.tuple.epsilon
    A.tuple.radius hS A.tuple.lower_lt A.tuple.lower_regular


/-- The whole literal old overlap lobe, including its closed curved and outer faces. -/
def saddleOmega (ε : ℝ) (i : Fin 2) : Set Plane :=
  {z | Real.sqrt (ε + z 1 ^ 2) ≤ σ i * z 0 ∧ σ i * z 0 ≤ tau ε}

/-- Actual norm representation of the convex square-root profile. -/
theorem saddle_profile_norm (ε : ℝ) (hε : 0 < ε) (v : ℝ) :
    Real.sqrt (ε + v ^ 2) = ‖pairPlaneEquiv (Real.sqrt ε, v)‖ := by
  have hn := plane_norm_squared (pairPlaneEquiv (Real.sqrt ε, v))
  simp only [pair_zero, pair_one, Real.sq_sqrt hε.le] at hn
  have hs := Real.sq_sqrt (show 0 ≤ ε + v ^ 2 by positivity)
  nlinarith [norm_nonneg (pairPlaneEquiv (Real.sqrt ε, v)), Real.sqrt_nonneg (ε + v ^ 2)]

theorem saddleOmega_isClosed (ε : ℝ) (i : Fin 2) : IsClosed (saddleOmega ε i) := by
  have h0 : Continuous (fun z : Plane => z 0) := (coordinateCovector 0).continuous
  have h1 : Continuous (fun z : Plane => z 1) := (coordinateCovector 1).continuous
  exact (isClosed_le ((continuous_const.add (h1.pow 2)).sqrt)
    (continuous_const.mul h0)).inter (isClosed_le (continuous_const.mul h0) continuous_const)

/-- The whole closed Omega, not just its attaching arc, is convex. -/
theorem saddleOmega_convex (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    Convex ℝ (saddleOmega ε i) := by
  intro z hz w hw a b ha hb hab
  have h0 : (a • z + b • w) 0 = a * z 0 + b * w 0 := by simp
  have h1 : (a • z + b • w) 1 = a * z 1 + b * w 1 := by simp
  have hv : pairPlaneEquiv (Real.sqrt ε, (a • z + b • w) 1) =
      a • pairPlaneEquiv (Real.sqrt ε, z 1) + b • pairPlaneEquiv (Real.sqrt ε, w 1) := by
    apply pairPlaneEquiv.symm.injective
    simp only [map_add, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    apply Prod.ext
    · change Real.sqrt ε = a * Real.sqrt ε + b * Real.sqrt ε
      rw [← add_mul, hab, one_mul]
    · simpa using h1
  have hn := norm_add_le (a • pairPlaneEquiv (Real.sqrt ε, z 1))
    (b • pairPlaneEquiv (Real.sqrt ε, w 1))
  rw [← hv, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at hn
  rw [← saddle_profile_norm ε hε ((a • z + b • w) 1),
    ← saddle_profile_norm ε hε (z 1), ← saddle_profile_norm ε hε (w 1)] at hn
  change Real.sqrt (ε + (a • z + b • w) 1 ^ 2) ≤ σ i * (a • z + b • w) 0 ∧
    σ i * (a • z + b • w) 0 ≤ tau ε
  rw [h0]
  constructor
  · have hza := mul_le_mul_of_nonneg_left hz.1 ha
    have hwb := mul_le_mul_of_nonneg_left hw.1 hb
    nlinarith
  · calc
      σ i * (a * z 0 + b * w 0) = a * (σ i * z 0) + b * (σ i * w 0) := by ring
      _ ≤ a * tau ε + b * tau ε := add_le_add
        (mul_le_mul_of_nonneg_left hz.2 ha) (mul_le_mul_of_nonneg_left hw.2 hb)
      _ = tau ε := by rw [← add_mul, hab, one_mul]

/-- Exact whole-lobe original old inequality and uniform compact coordinate bounds. -/
theorem saddleOmega_bounds (ε : ℝ) (hε : 0 < ε) (i : Fin 2) {z : Plane}
    (hz : z ∈ saddleOmega ε i) :
    |z 0| ≤ tau ε ∧ z 1 ^ 2 ≤ z 0 ^ 2 - ε ∧ ‖z‖ ^ 2 ≤ 4 * ε := by
  have hsign : 0 ≤ σ i * z 0 := (Real.sqrt_nonneg _).trans hz.1
  have hAbs : |z 0| = σ i * z 0 := by
    calc
      |z 0| = |σ i * z 0| := by simp only [abs_mul, sigma_abs, one_mul]
      _ = σ i * z 0 := abs_of_nonneg hsign
  have hu : |z 0| ≤ tau ε := hAbs.symm ▸ hz.2
  have hsq := (sq_le_sq₀ (Real.sqrt_nonneg _) hsign).mpr hz.1
  rw [Real.sq_sqrt (show 0 ≤ ε + z 1 ^ 2 by positivity), mul_pow, sigma_squared, one_mul] at hsq
  have hut := (sq_le_sq₀ (abs_nonneg (z 0)) (tau_pos ε hε).le).mpr hu
  rw [sq_abs, tau_sq ε hε] at hut
  refine ⟨hu, by linarith, ?_⟩
  rw [plane_norm_squared]
  linarith

/-- Compactness concerns the entire lobe, with both arc endpoints retained. -/
theorem saddleOmega_isCompact (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    IsCompact (saddleOmega ε i) := by
  apply (isCompact_closedBall (0 : Plane) (Real.sqrt (4 * ε))).of_isClosed_subset
    (saddleOmega_isClosed ε i)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn := (saddleOmega_bounds ε hε i hz).2.2
  have hs := Real.sq_sqrt (show 0 ≤ 4 * ε by positivity)
  nlinarith [norm_nonneg z, Real.sqrt_nonneg (4 * ε)]

/-- Both whole lobes are disjoint; epsilon positivity separates them everywhere. -/
theorem saddleOmega_disjoint (ε : ℝ) (hε : 0 < ε) :
    Disjoint (saddleOmega ε 0) (saddleOmega ε 1) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hs : 0 < Real.sqrt (ε + z 1 ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h0 := hz.1
  have h1 := hw.1
  norm_num [σ] at h0 h1
  linarith

/-- Exact whole old overlap condition, with no extra physical face identifications. -/
theorem saddleOmega_union (ε : ℝ) (hε : 0 < ε) :
    saddleOmega ε 0 ∪ saddleOmega ε 1 =
      {z : Plane | |z 0| ≤ tau ε ∧ z 1 ^ 2 ≤ z 0 ^ 2 - ε} := by
  ext z
  constructor
  · rintro (hz | hz)
    · exact ⟨(saddleOmega_bounds ε hε 0 hz).1, (saddleOmega_bounds ε hε 0 hz).2.1⟩
    · exact ⟨(saddleOmega_bounds ε hε 1 hz).1, (saddleOmega_bounds ε hε 1 hz).2.1⟩
  · intro hz
    have hs := Real.sq_sqrt (show 0 ≤ ε + z 1 ^ 2 by positivity)
    have hsr := Real.sqrt_nonneg (ε + z 1 ^ 2)
    by_cases hpos : 0 ≤ z 0
    · right
      change Real.sqrt (ε + z 1 ^ 2) ≤ σ 1 * z 0 ∧ σ 1 * z 0 ≤ tau ε
      norm_num [σ]
      exact ⟨by nlinarith [hz.2], by simpa only [abs_of_nonneg hpos] using hz.1⟩
    · left
      have hneg : z 0 ≤ 0 := (lt_of_not_ge hpos).le
      change Real.sqrt (ε + z 1 ^ 2) ≤ σ 0 * z 0 ∧ σ 0 * z 0 ≤ tau ε
      norm_num [σ]
      exact ⟨by nlinarith [hz.2], by simpa only [abs_of_nonpos hneg] using hz.1⟩

/-- Whole physical band-old overlap is exactly the two literal Omega images. -/
theorem saddle_whole_physical_overlap (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    range (bandMap ψ ε) ∩ {q : S | f q ≤ f (p : S) - ε} =
      imageψ ψ (saddleOmega ε 0) ∪ imageψ ψ (saddleOmega ε 1) := by
  have hε := hSigned.2.1
  have hdist : imageψ ψ (saddleOmega ε 0 ∪ saddleOmega ε 1) =
      imageψ ψ (saddleOmega ε 0) ∪ imageψ ψ (saddleOmega ε 1) := by
    simp only [imageψ, Set.inter_union_distrib_left, Set.image_union]
  rw [← hdist, bandMap_range f p 1 ψ ε r hSigned, saddleOmega_union ε hε]
  ext q
  constructor
  · rintro ⟨⟨z, ⟨hz, hu, hv⟩, rfl⟩, ho⟩
    have hvOld := (saddle_old_coordinate f p ψ ε r hSigned (ψ.symm z)
      (ψ.map_target hz)).mp ho
    rw [ψ.right_inv hz] at hvOld
    exact ⟨z, ⟨hz, hu, hvOld⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hu, hv⟩, rfl⟩
    have hB : z 0 ^ 2 - ε ≤ B ε (z 0) :=
      (le_max_left _ _).trans
        (smoothMax_bounds (ε / 4) (by positivity) (z 0 ^ 2 - ε) ε).1
    refine ⟨⟨z, ⟨hz, hu, hv.trans hB⟩, rfl⟩, ?_⟩
    exact (saddle_old_coordinate f p ψ ε r hSigned (ψ.symm z)
      (ψ.map_target hz)).mpr (by simpa only [ψ.right_inv hz] using hv)

/-- Actual target-guarded physical images of both whole lobes are disjoint. -/
theorem saddle_whole_physical_overlap_disjoint (ε : ℝ) (hε : 0 < ε)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) :
    Disjoint (imageψ ψ (saddleOmega ε 0)) (imageψ ψ (saddleOmega ε 1)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨z, ⟨hz, hzo⟩, hez⟩ ⟨w, ⟨hw, hwo⟩, hew⟩
  have he : ψ.symm z = ψ.symm w := Subtype.ext (hez.trans hew.symm)
  have hzw : z = w := ψ.symm.injOn hz hw he
  exact Set.disjoint_left.mp (saddleOmega_disjoint ε hε) (hzw ▸ hzo) hwo

/-- SAME canonical saddle cell's whole actual old intersection, not a face-only gluing relation. -/
theorem SingleCriticalAssembly.cell_old_whole_overlap
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) :
    range A.cell.eval ∩ {q : S | f q ≤ f (p : S) - A.tuple.epsilon} =
      imageψ A.tuple.chart (saddleOmega A.tuple.epsilon 0) ∪
        imageψ A.tuple.chart (saddleOmega A.tuple.epsilon 1) := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  have he := congrArg (fun C : PhysicalCell S => range C.eval)
    (canonicalPaddedCell_saddle A.tuple h1)
  change range A.cell.eval = range (bandMap A.tuple.chart A.tuple.epsilon) at he
  rw [he]
  exact saddle_whole_physical_overlap f p A.tuple.chart A.tuple.epsilon A.tuple.radius hS


/-- Continuous scalar projection to the whole closed attaching-arc vertical interval. -/
def saddleClamp (ε v : ℝ) : ℝ := max (-Real.sqrt ε) (min (Real.sqrt ε) v)

theorem saddleClamp_bounds (ε v : ℝ) :
    -Real.sqrt ε ≤ saddleClamp ε v ∧ saddleClamp ε v ≤ Real.sqrt ε ∧
      |saddleClamp ε v| ≤ |v| := by
  have hr := Real.sqrt_nonneg ε
  have hl : -Real.sqrt ε ≤ saddleClamp ε v := le_max_left _ _
  have hu : saddleClamp ε v ≤ Real.sqrt ε := max_le (by linarith) (min_le_left _ _)
  refine ⟨hl, hu, ?_⟩
  by_cases hvL : v ≤ -Real.sqrt ε
  · have hvR : v ≤ Real.sqrt ε := by linarith
    rw [saddleClamp, min_eq_right hvR, max_eq_left hvL]
    rw [abs_neg, abs_of_nonneg hr, abs_of_nonpos (by linarith : v ≤ 0)]
    linarith
  · by_cases hvR : Real.sqrt ε ≤ v
    · rw [saddleClamp, min_eq_left hvR, max_eq_right (by linarith)]
      rw [abs_of_nonneg hr, abs_of_nonneg (by linarith : 0 ≤ v)]
      exact hvR
    · rw [saddleClamp, min_eq_right (le_of_not_ge hvR), max_eq_right (le_of_not_ge hvL)]

/-- Actual continuous foot to the whole true original arc, including both closed ends. -/
def saddleFoot (ε : ℝ) (i : Fin 2) (z : Plane) : Plane :=
  pairPlaneEquiv (σ i * Real.sqrt (ε + saddleClamp ε (z 1) ^ 2), saddleClamp ε (z 1))

theorem saddleFoot_continuous (ε : ℝ) (i : Fin 2) : Continuous (saddleFoot ε i) := by
  have h1 : Continuous (fun z : Plane => z 1) := (coordinateCovector 1).continuous
  have hc : Continuous (fun z : Plane => saddleClamp ε (z 1)) :=
    continuous_const.max (continuous_const.min h1)
  exact pairPlaneEquiv.continuous.comp
    ((continuous_const.mul (continuous_const.add (hc.pow 2)).sqrt).prodMk hc)

theorem saddleFoot_memOmega (ε : ℝ) (hε : 0 < ε) (i : Fin 2) {z : Plane}
    (hz : z ∈ saddleOmega ε i) : saddleFoot ε i z ∈ saddleOmega ε i := by
  have hc := saddleClamp_bounds ε (z 1)
  have hcsq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hc.2.2
  rw [sq_abs, sq_abs] at hcsq
  have hb := saddleOmega_bounds ε hε i hz
  have hut := (sq_le_sq₀ (abs_nonneg (z 0)) (tau_pos ε hε).le).mpr hb.1
  rw [sq_abs, tau_sq ε hε] at hut
  have hRoot := Real.sq_sqrt (show 0 ≤ ε + saddleClamp ε (z 1) ^ 2 by positivity)
  have hτ := tau_sq ε hε
  have hτpos := tau_pos ε hε
  have hRootPos := Real.sqrt_nonneg (ε + saddleClamp ε (z 1) ^ 2)
  have hσ : σ i * σ i = 1 := by nlinarith [sigma_squared i]
  change Real.sqrt (ε + saddleFoot ε i z 1 ^ 2) ≤ σ i * saddleFoot ε i z 0 ∧
    σ i * saddleFoot ε i z 0 ≤ tau ε
  simp only [saddleFoot, pair_zero, pair_one, ← mul_assoc, hσ, one_mul, le_refl, true_and]
  nlinarith [hb.2.1]

/-- The entire foot image is the literal arc coordinate image; no smoothness of clamp is claimed. -/
theorem saddleFoot_in_arc_range (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (z : Plane) :
    saddleFoot ε i z ∈ range (arcCoord ε i) := by
  have hc := saddleClamp_bounds ε (z 1)
  have hR := Real.sqrt_pos.mpr hε
  let y : J := ⟨saddleClamp ε (z 1) / Real.sqrt ε,
    ⟨(le_div_iff₀ hR).mpr (by simpa only [neg_one_mul] using hc.1),
      (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hc.2.1)⟩⟩
  have hy : Real.sqrt ε * (y : ℝ) = saddleClamp ε (z 1) := by
    dsimp only [y]
    field_simp [hR.ne']
  have hysq := congrArg (fun t : ℝ => t ^ 2) hy
  rw [mul_pow, Real.sq_sqrt hε.le] at hysq
  refine ⟨y, ?_⟩
  change pairPlaneEquiv (σ i * Real.sqrt (ε + ε * (y : ℝ) ^ 2), Real.sqrt ε * (y : ℝ)) = _
  rw [hysq, hy]
  rfl

/-- The foot fixes every point of both actual closed arcs. -/
theorem saddleFoot_arcCoord (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : J) :
    saddleFoot ε i (arcCoord ε i y) = arcCoord ε i y := by
  have hr := Real.sqrt_nonneg ε
  have hl : -Real.sqrt ε ≤ Real.sqrt ε * (y : ℝ) := by
    simpa only [mul_neg_one] using (mul_le_mul_of_nonneg_left y.property.1 hr)
  have hu : Real.sqrt ε * (y : ℝ) ≤ Real.sqrt ε := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left y.property.2 hr)
  simp only [saddleFoot, arcCoord, pair_one, saddleClamp, min_eq_right hu, max_eq_right hl,
    mul_pow, Real.sq_sqrt hε.le]

/-- Straight homotopy stays in the whole Omega by its proved convexity. -/
abbrev SaddleHomotopyTime := Icc (0 : ℝ) 1

def saddleOmegaHomotopy (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : SaddleHomotopyTime × saddleOmega ε i) : saddleOmega ε i :=
  ⟨(1 - (z.1 : ℝ)) • (z.2 : Plane) + (z.1 : ℝ) • saddleFoot ε i z.2,
    (saddleOmega_convex ε hε i) z.2.property
      (saddleFoot_memOmega ε hε i z.2.property)
      (by linarith [z.1.property.2]) z.1.property.1 (by ring)⟩

theorem saddleOmegaHomotopy_continuous (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    Continuous (saddleOmegaHomotopy ε hε i) := by
  have h : Continuous (fun z : SaddleHomotopyTime × saddleOmega ε i =>
      (1 - (z.1 : ℝ)) • (z.2 : Plane) + (z.1 : ℝ) • saddleFoot ε i z.2) := by
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((saddleFoot_continuous ε i).comp (continuous_subtype_val.comp continuous_snd)))
  exact h.subtype_mk _

@[simp] theorem saddleOmegaHomotopy_zero (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : saddleOmega ε i) : (saddleOmegaHomotopy ε hε i (⟨0, by constructor <;> norm_num⟩, z) : Plane) = z := by
  simp [saddleOmegaHomotopy]

@[simp] theorem saddleOmegaHomotopy_one (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (z : saddleOmega ε i) : (saddleOmegaHomotopy ε hε i (⟨1, by constructor <;> norm_num⟩, z) : Plane) =
      saddleFoot ε i z := by
  simp [saddleOmegaHomotopy]

/-- The straight homotopy fixes each actual attaching-arc point for every time. -/
theorem saddleOmegaHomotopy_fixed (ε : ℝ) (hε : 0 < ε) (i : Fin 2)
    (t : SaddleHomotopyTime) (z : saddleOmega ε i) (hz : saddleFoot ε i z = z) :
    (saddleOmegaHomotopy ε hε i (t, z) : Plane) = z := by
  simp only [saddleOmegaHomotopy, hz, ← add_smul]
  rw [sub_add_cancel, one_smul]

/-- Every whole Omega coordinate lies in the SAME original chart target. -/
theorem saddleOmega_chart_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) : saddleOmega ε i ⊆ ψ.target := by
  intro z hz
  have hε := hSigned.2.1
  have hb := saddleOmega_bounds ε hε i hz
  have hB : z 0 ^ 2 - ε ≤ B ε (z 0) :=
    (le_max_left _ _).trans
      (smoothMax_bounds (ε / 4) (by positivity) (z 0 ^ 2 - ε) ε).1
  have hband : z ∈ range (bandCoord ε) := by
    rw [bandCoord_range ε hSigned.2.1]
    exact ⟨hb.1, hb.2.1.trans hB⟩
  obtain ⟨b, hbe⟩ := hband
  rw [← hbe]
  exact bandCoord_target f p 1 ψ ε r hSigned b

/-- Both full J arcs, including endpoints, are retained in their whole overlap lobes. -/
theorem arcCoord_mem_saddleOmega (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : J) :
    arcCoord ε i y ∈ saddleOmega ε i := by
  have hσ : σ i * σ i = 1 := by nlinarith [sigma_squared i]
  have hRoot := Real.sq_sqrt (show 0 ≤ ε + ε * (y : ℝ) ^ 2 by positivity)
  have hprod := mul_le_mul_of_nonneg_left (interval_sq_le_one y) hε.le
  simp only [mul_one] at hprod
  have hTau := tau_sq ε hε
  have hTauPos := tau_pos ε hε
  change Real.sqrt (ε + arcCoord ε i y 1 ^ 2) ≤ σ i * arcCoord ε i y 0 ∧
    σ i * arcCoord ε i y 0 ≤ tau ε
  simp only [arcCoord, pair_zero, pair_one, mul_pow, Real.sq_sqrt hε.le,
    ← mul_assoc, hσ, one_mul, le_refl, true_and]
  nlinarith [Real.sqrt_nonneg (ε + ε * (y : ℝ) ^ 2)]

/-- Literal physical old image of the entire Omega, not merely the closed arc. -/
def saddleOmegaToOld (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : saddleOmega ε i) : Old f p ε :=
  ⟨(ψ.symm z : S), (saddle_old_coordinate f p ψ ε r hSigned (ψ.symm z)
    (ψ.map_target (saddleOmega_chart_target f p ψ ε r hSigned i z.property))).mpr
      (by simpa only [ψ.right_inv (saddleOmega_chart_target f p ψ ε r hSigned i z.property)] using
        (saddleOmega_bounds ε hSigned.2.1 i z.property).2.1)⟩

theorem saddleOmegaToOld_continuous (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    Continuous (saddleOmegaToOld f p ψ ε r hSigned i) := by
  have hI : Continuous (fun z : saddleOmega ε i => ψ.symm (z : Plane)) :=
    ψ.continuousOn_symm.comp_continuous continuous_subtype_val
      (fun z => saddleOmega_chart_target f p ψ ε r hSigned i z.property)
  exact ((interior_inclusion_contMDiff (S := S)).continuous.comp hI).subtype_mk _

/-- Whole physical foot homotopy stays in the actual OLD original sublevel at every time. -/
def saddleOmegaPhysicalHomotopy (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) : SaddleHomotopyTime × saddleOmega ε i → Old f p ε :=
  saddleOmegaToOld f p ψ ε r hSigned i ∘ saddleOmegaHomotopy ε hSigned.2.1 i

theorem saddleOmegaPhysicalHomotopy_continuous (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    Continuous (saddleOmegaPhysicalHomotopy f p ψ ε r hSigned i) :=
  (saddleOmegaToOld_continuous f p ψ ε r hSigned i).comp
    (saddleOmegaHomotopy_continuous ε hSigned.2.1 i)

/-- Physical final foot lies on the entire actual original f=a arc. -/
theorem saddleOmegaPhysicalHomotopy_one_in_arc (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : saddleOmega ε i) :
    (saddleOmegaPhysicalHomotopy f p ψ ε r hSigned i
      (⟨1, by constructor <;> norm_num⟩, z) : S) ∈
      range (fun y : J => (ψ.symm (arcCoord ε i y) : S)) := by
  obtain ⟨y, hy⟩ := saddleFoot_in_arc_range ε hSigned.2.1 i z
  refine ⟨y, ?_⟩
  change (ψ.symm (arcCoord ε i y) : S) =
    (ψ.symm (saddleOmegaHomotopy ε hSigned.2.1 i (⟨1, by constructor <;> norm_num⟩, z)) : S)
  rw [saddleOmegaHomotopy_one, hy]


/-- Actual linear normal clock covers the entire closed old interval [0,epsilon/4]. -/
def uniformOldCollarTime (ε : ℝ) (hε : 0 < ε) (s : J) : CTime ε :=
  ⟨ε / 8 * (1 + (s : ℝ)), by
    have hl : 0 ≤ ε / 8 * (1 + (s : ℝ)) := mul_nonneg (by positivity) (by linarith [s.property.1])
    have hu := mul_le_mul_of_nonneg_left (show 1 + (s : ℝ) ≤ 2 by linarith [s.property.2])
      (show 0 ≤ ε / 8 by positivity)
    constructor <;> linarith⟩

theorem uniformOldCollarTime_bounds (ε : ℝ) (hε : 0 < ε) (s : J) :
    0 ≤ (uniformOldCollarTime ε hε s : ℝ) ∧
      (uniformOldCollarTime ε hε s : ℝ) ≤ ε / 4 := by
  constructor
  · exact mul_nonneg (by positivity) (by linarith [s.property.1])
  · have hu := mul_le_mul_of_nonneg_left (show 1 + (s : ℝ) ≤ 2 by linarith [s.property.2])
      (show 0 ≤ ε / 8 by positivity)
    change ε / 8 * (1 + (s : ℝ)) ≤ ε / 4
    linarith

def uniformOldCollarClock (ε : ℝ) (hε : 0 < ε) (z : Rect) : J × CTime ε :=
  (z.1, uniformOldCollarTime ε hε z.2)

theorem uniformOldCollarClock_contMDiff (ε : ℝ) (hε : 0 < ε) :
    ContMDiff rectModel ((𝓡∂ 1).prod 𝓘(ℝ)) ∞ (uniformOldCollarClock ε hε) := by
  have hS : ContMDiff rectModel 𝓘(ℝ) ∞ (fun z : Rect => (z.2 : ℝ)) :=
    contMDiff_snd.comp rectRealProduct_isImmersion.contMDiff
  have hT : ContMDiff rectModel 𝓘(ℝ) ∞
      (fun z : Rect => uniformOldCollarTime ε hε z.2) := by
    apply (ContMDiff.subtypeVal_comp_iff (collarOpen ε) _).mp
    exact contMDiff_const.mul (contMDiff_const.add hS)
  exact contMDiff_fst.prodMk hT

theorem uniformOldCollarClock_injective (ε : ℝ) (hε : 0 < ε) :
    Injective (uniformOldCollarClock ε hε) := by
  intro z w he
  have hY : z.1 = w.1 := congrArg (fun q : J × CTime ε => q.1) he
  have hT := congrArg (fun q : J × CTime ε => (q.2 : ℝ)) he
  change ε / 8 * (1 + (z.2 : ℝ)) = ε / 8 * (1 + (w.2 : ℝ)) at hT
  have hS : (z.2 : ℝ) = (w.2 : ℝ) := by
    have hT' := mul_left_cancel₀ (show ε / 8 ≠ 0 by positivity) hT
    linarith
  exact Prod.ext hY (Subtype.ext hS)

theorem uniformOldCollarClock_isEmbedding (ε : ℝ) (hε : 0 < ε) :
    Topology.IsEmbedding (uniformOldCollarClock ε hε) :=
  ((uniformOldCollarClock_contMDiff ε hε).continuous.isClosedEmbedding
    (uniformOldCollarClock_injective ε hε)).isEmbedding

/-- Actual physical closed old collar, with a fixed native corner source Rect. -/
def uniformOldCollar (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (hε : 0 < ε) (i : Fin 2) : Rect → S :=
  arcCollar ψ ε i ∘ uniformOldCollarClock ε hε

theorem uniformOldCollar_contMDiff (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    ContMDiff rectModel boundaryModel ∞ (uniformOldCollar ψ ε hSigned.2.1 i) :=
  (arcCollar_geometry f p ψ ε r hSigned i).1.comp
    (uniformOldCollarClock_contMDiff ε hSigned.2.1)

theorem uniformOldCollar_isEmbedding (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    Topology.IsEmbedding (uniformOldCollar ψ ε hSigned.2.1 i) :=
  (arcCollar_geometry f p ψ ε r hSigned i).2.1.comp
    (uniformOldCollarClock_isEmbedding ε hSigned.2.1)

/-- Actual original scalar decreases by the SAME normal clock at every closed collar point. -/
theorem uniformOldCollar_f_value (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : Rect) :
    f (uniformOldCollar ψ ε hSigned.2.1 i z) =
      f (p : S) - ε - (uniformOldCollarTime ε hSigned.2.1 z.2 : ℝ) :=
  (arcCollar_geometry f p ψ ε r hSigned i).2.2.2.1 (uniformOldCollarClock ε hSigned.2.1 z)

/-- The entire actual epsilon/4 closed collar lies in the original OLD sublevel. -/
def uniformOldCollarToOld (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : Rect) : Old f p ε :=
  ⟨uniformOldCollar ψ ε hSigned.2.1 i z, by
    rw [uniformOldCollar_f_value f p ψ ε r hSigned i]
    linarith [(uniformOldCollarTime_bounds ε hSigned.2.1 z.2).1]⟩

theorem uniformOldCollarToOld_contMDiff (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    letI := nativeOldChartedSpace f hb p 1 ψ ε r hSigned
    ∀ i : Fin 2, ContMDiff rectModel boundaryModel ∞
      (uniformOldCollarToOld f p ψ ε r hSigned i) := by
  letI := nativeOldChartedSpace f hb p 1 ψ ε r hSigned
  intro i
  rw [native_sublevel_lift_contMDiff_iff_original f hb (f (p : S) - ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).2 rectModel]
  exact uniformOldCollar_contMDiff f p ψ ε r hSigned i

theorem uniformOldCollarToOld_isEmbedding (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) :
    Topology.IsEmbedding (uniformOldCollarToOld f p ψ ε r hSigned i) :=
  Topology.IsEmbedding.subtypeVal.of_comp_iff.mp (uniformOldCollar_isEmbedding f p ψ ε r hSigned i)

/-- Physical homotopy starts at the entire actual old-overlap point. -/
theorem saddleOmegaPhysicalHomotopy_zero (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : saddleOmega ε i) :
    (saddleOmegaPhysicalHomotopy f p ψ ε r hSigned i
      (⟨0, by constructor <;> norm_num⟩, z) : S) = (ψ.symm z : S) := by
  change (ψ.symm (saddleOmegaHomotopy ε hSigned.2.1 i
    (⟨0, by constructor <;> norm_num⟩, z)) : S) = _
  rw [saddleOmegaHomotopy_zero]

/-- Physical homotopy fixes every point of the true f=a arc throughout closed time. -/
theorem saddleOmegaPhysicalHomotopy_fixes_arc (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (t : SaddleHomotopyTime) (y : J) :
    (saddleOmegaPhysicalHomotopy f p ψ ε r hSigned i
      (t, ⟨arcCoord ε i y, arcCoord_mem_saddleOmega ε hSigned.2.1 i y⟩) : S) =
      (ψ.symm (arcCoord ε i y) : S) := by
  change (ψ.symm (saddleOmegaHomotopy ε hSigned.2.1 i
    (t, ⟨arcCoord ε i y, arcCoord_mem_saddleOmega ε hSigned.2.1 i y⟩)) : S) = _
  rw [saddleOmegaHomotopy_fixed ε hSigned.2.1 i t
    ⟨arcCoord ε i y, arcCoord_mem_saddleOmega ε hSigned.2.1 i y⟩
    (saddleFoot_arcCoord ε hSigned.2.1 i y)]

/-- Uniform actual true-arc old collar produced in the SAME original lower carrier. -/
def SingleCriticalAssembly.trueOldCollar (A : SingleCriticalAssembly f hb p Upper)
    (h1 : A.tuple.index = 1) (i : Fin 2) : Rect → A.tuple.lower.Carrier := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  exact uniformOldCollarToOld f p A.tuple.chart A.tuple.epsilon A.tuple.radius hS i

/-- Full native smooth embedding of the actual closed epsilon/4 old collar. -/
theorem SingleCriticalAssembly.trueOldCollar_nativeSmoothEmbedding
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    letI := A.tuple.lower.charts
    ContMDiff rectModel boundaryModel ∞ (A.trueOldCollar h1 i) ∧
      Topology.IsEmbedding (A.trueOldCollar h1 i) := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  letI := A.tuple.lower.charts
  exact ⟨uniformOldCollarToOld_contMDiff f hb p A.tuple.chart A.tuple.epsilon A.tuple.radius hS i,
    uniformOldCollarToOld_isEmbedding f p A.tuple.chart A.tuple.epsilon A.tuple.radius hS i⟩


/-- Literal coordinates of the SAME actual closed old collar. -/
def uniformOldCollarCoord (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (z : Rect) : Plane :=
  pairPlaneEquiv (σ i * Real.sqrt (ε + ε * (z.1 : ℝ) ^ 2 +
    (uniformOldCollarTime ε hε z.2 : ℝ)), Real.sqrt ε * (z.1 : ℝ))

/-- Polynomial inverse of the actual coordinate clock; no max-clamp occurs. -/
def uniformOldCollarInversePlane (ε : ℝ) (z : Plane) : Plane :=
  pairPlaneEquiv (z 1 / Real.sqrt ε, (8 / ε) * (z 0 ^ 2 - z 1 ^ 2 - ε) - 1)

theorem uniformOldCollarInversePlane_smooth (ε : ℝ) :
    ContDiff ℝ ∞ (uniformOldCollarInversePlane ε) := by
  have h0 : ContDiff ℝ ∞ (fun z : Plane => z 0) := (coordinateCovector 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun z : Plane => z 1) := (coordinateCovector 1).contDiff
  exact pairPlaneEquiv.contDiff.comp ((h1.div_const (Real.sqrt ε)).prodMk
    ((contDiff_const.mul (((h0.pow 2).sub (h1.pow 2)).sub contDiff_const)).sub contDiff_const))

/-- Actual inverse expression is the literal original Rect coordinates at every point. -/
theorem uniformOldCollarInversePlane_coord (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (z : Rect) :
    uniformOldCollarInversePlane ε (uniformOldCollarCoord ε hε i z) = rectCoordinates z := by
  have ht := uniformOldCollarTime_bounds ε hε z.2
  have hpos : 0 ≤ ε + ε * (z.1 : ℝ) ^ 2 + (uniformOldCollarTime ε hε z.2 : ℝ) := by
    linarith [ht.1, mul_nonneg hε.le (sq_nonneg (z.1 : ℝ))]
  have hR := (Real.sqrt_pos.mpr hε).ne'
  have hy : Real.sqrt ε * (z.1 : ℝ) / Real.sqrt ε = (z.1 : ℝ) := by field_simp [hR]
  simp only [uniformOldCollarInversePlane, uniformOldCollarCoord, pair_zero, pair_one,
    mul_pow, sigma_squared, one_mul, Real.sq_sqrt hpos, Real.sq_sqrt hε.le, hy]
  congr 1
  apply Prod.ext
  · rfl
  · change (8 / ε) * (ε + ε * (z.1 : ℝ) ^ 2 + (ε / 8 * (1 + (z.2 : ℝ))) -
      ε * (z.1 : ℝ) ^ 2 - ε) - 1 = (z.2 : ℝ)
    field_simp [hε.ne']
    ring

/-- Every point of the entire uniform closed collar lies in its whole Omega lobe. -/
theorem uniformOldCollarCoord_memOmega (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (z : Rect) :
    uniformOldCollarCoord ε hε i z ∈ saddleOmega ε i := by
  have ht := uniformOldCollarTime_bounds ε hε z.2
  have hy := mul_le_mul_of_nonneg_left (interval_sq_le_one z.1) hε.le
  simp only [mul_one] at hy
  have hpos : 0 ≤ ε + ε * (z.1 : ℝ) ^ 2 + (uniformOldCollarTime ε hε z.2 : ℝ) := by
    linarith [ht.1, mul_nonneg hε.le (sq_nonneg (z.1 : ℝ))]
  have hRoot := Real.sq_sqrt hpos
  have hTau := tau_sq ε hε
  have hTauPos := tau_pos ε hε
  have hσ : σ i * σ i = 1 := by nlinarith [sigma_squared i]
  change Real.sqrt (ε + uniformOldCollarCoord ε hε i z 1 ^ 2) ≤
      σ i * uniformOldCollarCoord ε hε i z 0 ∧
      σ i * uniformOldCollarCoord ε hε i z 0 ≤ tau ε
  simp only [uniformOldCollarCoord, pair_zero, pair_one, mul_pow, Real.sq_sqrt hε.le,
    ← mul_assoc, hσ, one_mul]
  constructor
  · exact Real.sqrt_le_sqrt (by linarith [ht.1])
  · nlinarith [Real.sqrt_nonneg (ε + ε * (z.1 : ℝ) ^ 2 + (uniformOldCollarTime ε hε z.2 : ℝ))]

/-- Entire actual collar coordinate target, proved from WHOLE Omega containment. -/
theorem uniformOldCollarCoord_target (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : Rect) :
    uniformOldCollarCoord ε hSigned.2.1 i z ∈ ψ.target :=
  saddleOmega_chart_target f p ψ ε r hSigned i
    (uniformOldCollarCoord_memOmega ε hSigned.2.1 i z)

/-- Full native collar rank, including all closed Rect corners, from the actual smooth inverse expression. -/
theorem uniformOldCollarToOld_mfderiv_injective (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    letI := nativeOldChartedSpace f hb p 1 ψ ε r hSigned
    ∀ i : Fin 2, ∀ z : Rect, Injective (mfderiv rectModel boundaryModel
      (uniformOldCollarToOld f p ψ ε r hSigned i) z) := by
  letI := nativeOldChartedSpace f hb p 1 ψ ε r hSigned
  intro i z
  let j := sublevelToInterior f hb (f (p : S) - ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
  let c := uniformOldCollarToOld f p ψ ε r hSigned i
  let k : Old f p ε → Plane := uniformOldCollarInversePlane ε ∘ ψ ∘ j
  have hj : ContMDiff boundaryModel ordinaryModel ∞ j :=
    native_sublevel_inclusion_contMDiff f hb (f (p : S) - ε)
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
      (signed_chart_lower_regular f p 1 ψ ε r hSigned).2
  have hc := uniformOldCollarToOld_contMDiff f hb p ψ ε r hSigned i
  have hq : j (c z) ∈ ψ.source := by
    change ψ.symm (uniformOldCollarCoord ε hSigned.2.1 i z) ∈ ψ.source
    exact ψ.map_target (uniformOldCollarCoord_target f p ψ ε r hSigned i z)
  have hk : ContMDiffAt boundaryModel ordinaryModel ∞ k (c z) :=
    ((uniformOldCollarInversePlane_smooth ε).contMDiff _).comp (c z)
      ((hSigned.1.2.2.2.1.contMDiffAt (ψ.open_source.mem_nhds hq)).comp (c z) (hj (c z)))
  have he : k ∘ c = rectCoordinates := by
    funext w
    change uniformOldCollarInversePlane ε (ψ (ψ.symm (uniformOldCollarCoord ε hSigned.2.1 i w))) = _
    rw [ψ.right_inv (uniformOldCollarCoord_target f p ψ ε r hSigned i w)]
    exact uniformOldCollarInversePlane_coord ε hSigned.2.1 i w
  have hi : Injective (mfderiv rectModel ordinaryModel (k ∘ c) z) := by
    rw [he]
    exact rectCoordinates_mfderiv_injective z
  rw [mfderiv_comp z (hk.mdifferentiableAt (by simp)) ((hc z).mdifferentiableAt (by simp))] at hi
  intro v w hvw
  apply hi
  exact congrArg (mfderiv boundaryModel ordinaryModel k (c z)) hvw

/-- SAME computed true old collar has actual whole native rank and embedding. -/
theorem SingleCriticalAssembly.trueOldCollar_nativeRegular
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    letI := A.tuple.lower.charts
    ContMDiff rectModel boundaryModel ∞ (A.trueOldCollar h1 i) ∧
      (∀ z, Injective (mfderiv rectModel boundaryModel (A.trueOldCollar h1 i) z)) ∧
      Topology.IsEmbedding (A.trueOldCollar h1 i) := by
  letI := A.tuple.lower.charts
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  exact ⟨(A.trueOldCollar_nativeSmoothEmbedding h1 i).1,
    uniformOldCollarToOld_mfderiv_injective f hb p A.tuple.chart A.tuple.epsilon A.tuple.radius hS i,
    (A.trueOldCollar_nativeSmoothEmbedding h1 i).2⟩

/-- Literal quadratic value of every closed true attaching arc point. -/
theorem saddle_arcCoord_Q (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : J) :
    Q 1 (arcCoord ε i y) = -ε := by
  change -(arcCoord ε i y 0 ^ 2) + arcCoord ε i y 1 ^ 2 = -ε
  have hBase : 0 ≤ ε + ε * (y : ℝ) ^ 2 := by positivity
  simp only [arcCoord, pair_zero, pair_one, mul_pow, sigma_squared,
    Real.sq_sqrt hBase, Real.sq_sqrt hε.le, one_mul]
  ring

/-- The final actual physical foot has exactly the original lower scalar value. -/
theorem saddleOmegaPhysicalHomotopy_one_f_value (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : saddleOmega ε i) :
    f (saddleOmegaPhysicalHomotopy f p ψ ε r hSigned i
      (⟨1, by constructor <;> norm_num⟩, z) : S) = f (p : S) - ε := by
  obtain ⟨y, hy⟩ := saddleOmegaPhysicalHomotopy_one_in_arc f p ψ ε r hSigned i z
  rw [← hy]
  have ht := saddleOmega_chart_target f p ψ ε r hSigned i
    (arcCoord_mem_saddleOmega ε hSigned.2.1 i y)
  rw [hSigned.1.2.2.2.2.2.2.1 _ (ψ.map_target ht), ψ.right_inv ht,
    saddle_arcCoord_Q ε hSigned.2.1 i y]
  ring

/-- Whole actual old-overlap foot homotopy computed from the SAME assembly tuple. -/
def SingleCriticalAssembly.saddlePhysicalFootHomotopy
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    SaddleHomotopyTime × saddleOmega A.tuple.epsilon i → A.tuple.lower.Carrier := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  exact saddleOmegaPhysicalHomotopy f p A.tuple.chart A.tuple.epsilon A.tuple.radius hS i

theorem SingleCriticalAssembly.saddlePhysicalFootHomotopy_continuous
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    Continuous (A.saddlePhysicalFootHomotopy h1 i) := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  exact saddleOmegaPhysicalHomotopy_continuous f p A.tuple.chart
    A.tuple.epsilon A.tuple.radius hS i

theorem SingleCriticalAssembly.saddlePhysicalFootHomotopy_one_f_value
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2)
    (z : saddleOmega A.tuple.epsilon i) :
    f (A.saddlePhysicalFootHomotopy h1 i (⟨1, by constructor <;> norm_num⟩, z) : S) =
      A.tuple.lower.value := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  exact saddleOmegaPhysicalHomotopy_one_f_value f p A.tuple.chart
    A.tuple.epsilon A.tuple.radius hS i z

section CornerHomeomorphTransfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace H X] [IsManifold I ∞ X]

/-- The canonical Mathlib cornerHomeomorphism pushforward of the actual native atlas. -/
@[instance_reducible] def cornerHomeomorphNativeCharts (e : X ≃ₜ Y) : ChartedSpace H Y :=
  e.chartedSpace

/-- Actual local inverses of a cornerHomeomorphism equal its inverse on their whole sources. -/
theorem cornerHomeomorph_localInverse_eq (e : X ≃ₜ Y) (x : X) {y : Y}
    (hy : y ∈ (e.isLocalHomeomorph.localInverseAt x).source) :
    e.isLocalHomeomorph.localInverseAt x y = e.symm y := by
  apply e.injective
  rw [e.isLocalHomeomorph.apply_localInverseAt_of_mem hy, e.apply_symm_apply]

/-- Smoothness of every transition in the canonical pushed atlas, proved by the
actual source restrictions and native chart transitions. -/
theorem cornerHomeomorphNative_isManifold (e : X ≃ₜ Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    IsManifold I ∞ Y := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  let g : Y → X := e.surjective.hasRightInverse.choose
  let L (q : Y) := e.isLocalHomeomorph.localInverseAt (g q)
  let c (q : Y) := chartAt H (g q)
  apply isManifold_of_contDiffOn I ∞ Y
  intro b b' hb hb'
  change b ∈ {(L q).trans (c q) | q : Y} at hb
  change b' ∈ {(L q).trans (c q) | q : Y} at hb'
  rcases hb with ⟨q, rfl⟩
  rcases hb' with ⟨q', rfl⟩
  have hseq (z : H) : ((L q).trans (c q)).symm z = e ((c q).symm z) := by
    simp only [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, L,
      IsLocalHomeomorph.localInverseAt_symm]
  have hmem (z : H)
      (hz : z ∈ (((L q).trans (c q)).symm.trans ((L q').trans (c q'))).source) :
      z ∈ ((c q).symm.trans (c q')).source ∧
        (((L q).trans (c q)).symm.trans ((L q').trans (c q'))) z =
          ((c q).symm.trans (c q')) z := by
    have hz' : (z ∈ (c q).target ∧ (c q).symm z ∈ (L q).target) ∧
        (((L q).trans (c q)).symm z ∈ (L q').source ∧
          (L q') (((L q).trans (c q)).symm z) ∈ (c q').source) := by
      simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage] using hz
    have hid : (L q') (((L q).trans (c q)).symm z) = (c q).symm z := by
      apply e.injective
      rw [e.isLocalHomeomorph.apply_localInverseAt_of_mem hz'.2.1, hseq]
    constructor
    · change z ∈ (c q).target ∧ (c q).symm z ∈ (c q').source
      refine ⟨hz'.1.1, ?_⟩
      rw [← hid]
      exact hz'.2.2
    · simp only [OpenPartialHomeomorph.trans_apply, hid]
  have hc := ((contDiffGroupoid ∞ I).compatible
    (chart_mem_atlas H (g q)) (chart_mem_atlas H (g q'))).1
  refine (hc.mono ?_).congr ?_
  · intro z hz
    exact ⟨(hmem (I.symm z) hz.1).1, hz.2⟩
  · intro z hz
    exact congrArg I (hmem (I.symm z) hz.1).2


/-- The canonical chosen right inverse is the actual whole inverse. -/
theorem cornerHomeomorph_chosenRightInverse (e : X ≃ₜ Y) (y : Y) :
    e.surjective.hasRightInverse.choose y = e.symm y := by
  apply e.injective
  rw [e.surjective.hasRightInverse.choose_spec y, e.apply_symm_apply]

/-- Actual selected chart, with its chosen-center expressed through the whole inverse. -/
theorem cornerHomeomorph_chartAt_formula (e : X ≃ₜ Y) (y : Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    chartAt H y = (e.isLocalHomeomorph.localInverseAt (e.symm y)).trans
      (chartAt H (e.symm y)) := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  change (e.isLocalHomeomorph.localInverseAt (e.surjective.hasRightInverse.choose y)).trans
      (chartAt H (e.surjective.hasRightInverse.choose y)) = _
  rw [cornerHomeomorph_chosenRightInverse]


/-- Whole inverse extended-chart expression of the canonical selected atlas. -/
theorem cornerHomeomorph_extChartAt_symm (e : X ≃ₜ Y) (y : Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    ((extChartAt I y).symm : E → Y) =
      fun z => e ((extChartAt I (e.symm y)).symm z) := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  funext z
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, cornerHomeomorph_chartAt_formula,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
    IsLocalHomeomorph.localInverseAt_symm]

/-- The actual selected chart sends its basepoint to the original inverse-basepoint chart. -/
theorem cornerHomeomorph_extChartAt_center (e : X ≃ₜ Y) (y : Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    extChartAt I y y = extChartAt I (e.symm y) (e.symm y) := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  have hL : e.isLocalHomeomorph.localInverseAt (e.symm y) y = e.symm y := by
    simpa only [e.apply_symm_apply] using
      (e.isLocalHomeomorph.localInverseAt_apply_self (x := e.symm y))
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, cornerHomeomorph_chartAt_formula,
    OpenPartialHomeomorph.coe_trans, Function.comp_apply, hL]

/-- The whole inverse, not merely a local selected inverse, is native infinity smooth. -/
theorem cornerHomeomorphNative_symm_contMDiff (e : X ≃ₜ Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    ContMDiff I I ∞ e.symm := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  have hc := (contMDiffAt_iff.mp (contMDiff_id (I := I) (n := ∞) (e.symm y))).2
  rw [cornerHomeomorph_extChartAt_center]
  have heq : (extChartAt I (e.symm y) ∘ e.symm ∘
      (extChartAt I y).symm) =
      (extChartAt I (e.symm y) ∘ (extChartAt I (e.symm y)).symm) := by
    funext z
    simp only [cornerHomeomorph_extChartAt_symm, Function.comp_apply, e.symm_apply_apply]
  rw [heq]
  simpa only [Function.comp_id, id_comp, id_eq] using hc

/-- The whole forward map is smooth from actual equality germs in the selected local inverse source. -/
theorem cornerHomeomorphNative_contMDiff (e : X ≃ₜ Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    ContMDiff I I ∞ e := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  let L := e.isLocalHomeomorph.localInverseAt x
  have hs : ∀ᶠ t in 𝓝 x, e t ∈ L.source :=
    e.continuous.continuousAt.eventually
      (L.open_source.mem_nhds e.isLocalHomeomorph.apply_self_mem_localInverseAt_source)
  have ht : Tendsto (extChartAt I x).symm
      (𝓝[range I] (extChartAt I x x)) (𝓝 x) := by
    rw [Tendsto, map_extChartAt_symm_nhdsWithin_range' (mem_extChartAt_source x)]
  have hw : (extChartAt I (e x) ∘ e ∘ (extChartAt I x).symm) =ᶠ[
      𝓝[range I] (extChartAt I x x)]
      (extChartAt I x ∘ (extChartAt I x).symm) := by
    filter_upwards [ht.eventually hs] with z hz
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe, cornerHomeomorph_chartAt_formula,
      e.symm_apply_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    have hh := (cornerHomeomorph_localInverse_eq e x hz).trans
      (e.symm_apply_apply ((extChartAt I x).symm z))
    exact congrArg (fun t : X => I (chartAt H x t)) hh
  have hc := (contMDiffAt_iff.mp (contMDiff_id (I := I) (n := ∞) x)).2
  apply (show ContDiffWithinAt ℝ ∞
    (extChartAt I x ∘ (extChartAt I x).symm)
    (range I) (extChartAt I x x) from by
      simpa only [Function.comp_id, id_comp, id_eq] using hc).congr_of_eventuallyEq_of_mem hw
  exact mem_range.mpr ⟨chartAt H x x, rfl⟩

/-- Canonical native diffeomorphism of the actual cornerHomeomorphism with both whole inverse proofs. -/
def cornerHomeomorphNativeDiffeomorph (e : X ≃ₜ Y) :
    letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
    Diffeomorph I I X Y ∞ := by
  letI : ChartedSpace H Y := cornerHomeomorphNativeCharts (H := H) e
  exact { toEquiv := e.toEquiv
          contMDiff_toFun := cornerHomeomorphNative_contMDiff I e
          contMDiff_invFun := cornerHomeomorphNative_symm_contMDiff I e }

end CornerHomeomorphTransfer

/-- Precisely the actual uniform closed old collar image, with its corner model. -/
abbrev SingleCriticalAssembly.TrueOldCollarImage (A : SingleCriticalAssembly f hb p Upper)
    (h1 : A.tuple.index = 1) (i : Fin 2) := range (A.trueOldCollar h1 i)

def SingleCriticalAssembly.trueOldCollarHomeomorph (A : SingleCriticalAssembly f hb p Upper)
    (h1 : A.tuple.index = 1) (i : Fin 2) : Rect ≃ₜ A.TrueOldCollarImage h1 i := by
  letI := A.tuple.lower.charts
  exact (A.trueOldCollar_nativeRegular h1 i).2.2.toHomeomorph

/-- Native corner atlas on the actual entire closed collar image. -/
@[instance_reducible] def SingleCriticalAssembly.trueOldCollarImageCharts
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) (A.TrueOldCollarImage h1 i) :=
  cornerHomeomorphNativeCharts (A.trueOldCollarHomeomorph h1 i)

theorem SingleCriticalAssembly.trueOldCollarImage_isManifold
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    letI := A.trueOldCollarImageCharts h1 i
    IsManifold rectModel ∞ (A.TrueOldCollarImage h1 i) :=
  cornerHomeomorphNative_isManifold rectModel (A.trueOldCollarHomeomorph h1 i)

/-- Both WHOLE collar and inverse are smooth in the actual native corner image atlas. -/
def SingleCriticalAssembly.trueOldCollarNativeDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    letI := A.trueOldCollarImageCharts h1 i
    Diffeomorph rectModel rectModel Rect (A.TrueOldCollarImage h1 i) ∞ :=
  cornerHomeomorphNativeDiffeomorph rectModel (A.trueOldCollarHomeomorph h1 i)

/-- The inner normal face of the entire actual collar is exactly the true attaching arc. -/
theorem uniformOldCollar_trueArc (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : J) :
    uniformOldCollar ψ ε hε i (y,face 0) = (ψ.symm (arcCoord ε i y) : S) := by
  simp [uniformOldCollar, Function.comp_apply, arcCollar, uniformOldCollarClock,
    uniformOldCollarTime, face, σ, arcCoord]
/-- Actual closed normal clock reaches epsilon/4 along the whole outer face. -/
theorem uniformOldCollarTime_outer (ε : ℝ) (hε : 0 < ε) :
    (uniformOldCollarTime ε hε (face 1) : ℝ) = ε / 4 := by
  change ε / 8 * (1 + (1 : ℝ)) = ε / 4
  ring

/-- The saddle normal form of the SAME computed signed chart. -/
theorem CriticalTuple.signedSaddle (T : CriticalTuple f hb p Upper) (h1 : T.index = 1) :
    SignedChart f p 1 T.chart T.epsilon T.radius := by simpa only [h1] using T.signed

theorem CriticalTuple.signedCap (T : CriticalTuple f hb p Upper) (h2 : T.index = 2) :
    SignedChart f p 2 T.chart T.epsilon T.radius := by simpa only [h2] using T.signed

theorem CriticalTuple.signedBirth (T : CriticalTuple f hb p Upper) (h0 : T.index = 0) :
    SignedChart f p 0 T.chart T.epsilon T.radius := by simpa only [h0] using T.signed

theorem CriticalTuple.modificationCap (T : CriticalTuple f hb p Upper) (h2 : T.index = 2) :
    Modification f p 2 T.chart T.epsilon T.radius T.modification T.localTimeMap := by
  simpa only [h2] using T.modificationProof

theorem CriticalTuple.modificationBirth (T : CriticalTuple f hb p Upper) (h0 : T.index = 0) :
    Modification f p 0 T.chart T.epsilon T.radius T.modification T.localTimeMap := by
  simpa only [h0] using T.modificationProof

/-- Actual full native end tube including both closed J endpoints. -/
abbrev SingleCriticalAssembly.SaddleEndTube (A : SingleCriticalAssembly f hb p Upper)
    (h1 : A.tuple.index = 1) (i : Fin 2) :=
  EndTube f hb p A.tuple.chart A.tuple.epsilon A.tuple.radius (A.tuple.signedSaddle h1) i

def SingleCriticalAssembly.saddleEndNativeDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    letI := A.tuple.lower.charts
    letI : ChartedSpace HalfPlane (Old f p A.tuple.epsilon) := A.tuple.lower.charts
    Diffeomorph SurfaceNativeBandProduct.bandModel boundaryModel
      (EndTime A.tuple.epsilon × J) (A.SaddleEndTube h1 i) ∞ := by
  letI := A.tuple.lower.charts
  letI : ChartedSpace HalfPlane (Old f p A.tuple.epsilon) := A.tuple.lower.charts
  exact endTubeDiffeomorph f hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i

def SingleCriticalAssembly.saddleEndPartialDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) :
    letI := A.tuple.lower.charts
    PartialDiffeomorph SurfaceNativeBandProduct.bandModel boundaryModel
      (EndTime A.tuple.epsilon × J) A.tuple.lower.Carrier ∞ :=
  endPartialDiffeomorph f hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i

/-- Actual entire cap annulus in SAME Rounded, around the whole true Circle. -/
abbrev SingleCriticalAssembly.CapAnnulus (A : SingleCriticalAssembly f hb p Upper)
    (h2 : A.tuple.index = 2) :=
  CapTube f A.tuple.modification hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedCap h2) A.tuple.localTimeMap (A.tuple.modificationCap h2)

def SingleCriticalAssembly.capAnnularNativeDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) (h2 : A.tuple.index = 2) :
    letI := A.tuple.roundedCharts
    Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) boundaryModel
      (Circle × CTime A.tuple.epsilon) (A.CapAnnulus h2) ∞ :=
  capAnnularDiffeomorph f A.tuple.modification hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedCap h2) A.tuple.localTimeMap (A.tuple.modificationCap h2)

/-- Actual full birth disk component in SAME Rounded. -/
abbrev SingleCriticalAssembly.BirthDiskComponent (A : SingleCriticalAssembly f hb p Upper)
    (h0 : A.tuple.index = 0) :=
  BirthComponent f A.tuple.modification hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedBirth h0) A.tuple.localTimeMap (A.tuple.modificationBirth h0)

def SingleCriticalAssembly.birthDiskNativeDiffeomorph
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0) :
    letI := A.tuple.roundedCharts
    Diffeomorph boundaryModel boundaryModel StandardDiskManifold.Disk
      (A.BirthDiskComponent h0) ∞ :=
  birthComponentDiffeomorph f A.tuple.modification hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedBirth h0) A.tuple.localTimeMap (A.tuple.modificationBirth h0)

theorem SingleCriticalAssembly.birthDiskComponent_nonempty
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0) :
    Nonempty (A.BirthDiskComponent h0) := by
  letI := A.tuple.roundedCharts
  exact ⟨A.birthDiskNativeDiffeomorph h0 StandardDiskManifold.center⟩

theorem SingleCriticalAssembly.birthDiskComponent_compact
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0) :
    CompactSpace (A.BirthDiskComponent h0) := by
  letI := A.tuple.roundedCharts
  letI := StandardDiskManifold.diskCompactSpace
  exact (A.birthDiskNativeDiffeomorph h0).toHomeomorph.compactSpace


/-- SAME whole two-sided end tube is covered by the literal retained old and band pieces. -/
theorem SingleCriticalAssembly.saddleEnd_retained_union
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2)
    (z : EndTime A.tuple.epsilon × J) :
    endMap A.tuple.chart A.tuple.epsilon i z ∈
      range (trimVal f p A.tuple.chart A.tuple.epsilon) ∪
        range (bandMap A.tuple.chart A.tuple.epsilon) :=
  endMap_whole_retained_union f p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i z

/-- Exact actual end-corner split on every closed transverse point. -/
theorem SingleCriticalAssembly.saddleEnd_piece_iff
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2)
    (z : EndTime A.tuple.epsilon × J) :
    (endMap A.tuple.chart A.tuple.epsilon i z ∈
      range (trimVal f p A.tuple.chart A.tuple.epsilon) ↔ 0 ≤ (z.1 : ℝ)) ∧
    (endMap A.tuple.chart A.tuple.epsilon i z ∈
      range (bandMap A.tuple.chart A.tuple.epsilon) ↔ (z.1 : ℝ) ≤ 0) :=
  ⟨endMap_trim_iff f p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i z,
    endMap_band_iff f p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i z⟩

/-- Precisely the actual birth subset of SAME Rounded. -/
abbrev SingleCriticalAssembly.birthDiskSet (A : SingleCriticalAssembly f hb p Upper)
    (h0 : A.tuple.index = 0) : Set A.tuple.Rounded :=
  birthComponentOpen f A.tuple.modification hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedBirth h0) A.tuple.localTimeMap (A.tuple.modificationBirth h0)

theorem SingleCriticalAssembly.birthDiskSet_isClopen
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0) :
    IsClopen (A.birthDiskSet h0) := by
  have hc : IsCompact (A.birthDiskSet h0) :=
    isCompact_iff_compactSpace.mpr (A.birthDiskComponent_compact h0)
  exact ⟨hc.isClosed, (birthComponentOpen f A.tuple.modification hb p A.tuple.chart
    A.tuple.epsilon A.tuple.radius (A.tuple.signedBirth h0) A.tuple.localTimeMap
    (A.tuple.modificationBirth h0)).isOpen⟩

theorem SingleCriticalAssembly.birthDiskSet_isConnected
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0) :
    IsConnected (A.birthDiskSet h0) := by
  letI := A.tuple.roundedCharts
  have hdisk : IsConnected KnotHolonomy.Dots.SharedGeometry.closedD2 :=
    (convex_closedBall (0 : Plane) 1).isConnected
      ⟨0, by simp [KnotHolonomy.Dots.SharedGeometry.closedD2]⟩
  letI : ConnectedSpace StandardDiskManifold.Disk := isConnected_iff_connectedSpace.mp hdisk
  let d := A.birthDiskNativeDiffeomorph h0
  let k : StandardDiskManifold.Disk → A.tuple.Rounded := fun z => (d z).val
  have hk : Continuous k := continuous_subtype_val.comp d.contMDiff.continuous
  have him : range k = A.birthDiskSet h0 := by
    ext q
    constructor
    · rintro ⟨z,rfl⟩
      exact (d z).property
    · intro hq
      obtain ⟨z,hz⟩ := d.surjective ⟨q,hq⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  have hc := isConnected_univ.image k hk.continuousOn
  simpa only [image_univ,him] using hc

/-- The actual nonempty compact birth disk is the genuine connected component of each of its points. -/
theorem SingleCriticalAssembly.birthDiskSet_eq_connectedComponent
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0)
    (q : A.BirthDiskComponent h0) :
    connectedComponent q.val = A.birthDiskSet h0 :=
  Set.Subset.antisymm ((A.birthDiskSet_isClopen h0).connectedComponent_subset q.property)
    ((A.birthDiskSet_isConnected h0).subset_connectedComponent q.property)

/-- Both entire uniform actual closed collar images are disjoint in the ORIGINAL surface. -/
theorem uniformOldCollar_disjoint (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) :
    Disjoint (range (uniformOldCollar ψ ε hSigned.2.1 0))
      (range (uniformOldCollar ψ ε hSigned.2.1 1)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨z,rfl⟩ ⟨w,hw⟩
  apply Set.disjoint_left.mp (saddle_whole_physical_overlap_disjoint ε hSigned.2.1 ψ)
  · exact ⟨uniformOldCollarCoord ε hSigned.2.1 0 z,
      ⟨uniformOldCollarCoord_target f p ψ ε r hSigned 0 z,
        uniformOldCollarCoord_memOmega ε hSigned.2.1 0 z⟩,rfl⟩
  · refine ⟨uniformOldCollarCoord ε hSigned.2.1 1 w,
      ⟨uniformOldCollarCoord_target f p ψ ε r hSigned 1 w,
        uniformOldCollarCoord_memOmega ε hSigned.2.1 1 w⟩,?_⟩
    exact hw

/-- The actual native OLD boundary of the uniform collar is exactly its entire inner normal face. -/
theorem uniformOldCollarToOld_boundary_iff (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (i : Fin 2) (z : Rect) :
    letI := nativeOldChartedSpace f hb p 1 ψ ε r hSigned
    boundaryModel.IsBoundaryPoint (uniformOldCollarToOld f p ψ ε r hSigned i z) ↔ z.2 = face 0 := by
  letI := nativeOldChartedSpace f hb p 1 ψ ε r hSigned
  rw [native_sublevel_isBoundaryPoint_iff f hb (f (p : S) - ε)
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).1
    (signed_chart_lower_regular f p 1 ψ ε r hSigned).2]
  change f (uniformOldCollar ψ ε hSigned.2.1 i z) = f (p : S) - ε ↔ z.2 = face 0
  rw [uniformOldCollar_f_value f p ψ ε r hSigned i z]
  constructor
  · intro hf
    have ht : (uniformOldCollarTime ε hSigned.2.1 z.2 : ℝ) = 0 := by linarith
    change ε / 8 * (1 + (z.2 : ℝ)) = 0 at ht
    have hs : 1 + (z.2 : ℝ) = 0 := (mul_eq_zero.mp ht).resolve_left (div_ne_zero hSigned.2.1.ne' (by norm_num))
    apply Subtype.ext
    change (z.2 : ℝ) = -1
    linarith
  · intro hz
    rw [hz]
    simp [uniformOldCollarTime,face,σ]

/-- SAME actual closed collars have disjoint images in the original OLD carrier. -/
theorem SingleCriticalAssembly.trueOldCollar_disjoint
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) :
    Disjoint (range (A.trueOldCollar h1 0)) (range (A.trueOldCollar h1 1)) := by
  apply Set.disjoint_left.mpr
  rintro q ⟨z,rfl⟩ ⟨w,hw⟩
  apply Set.disjoint_left.mp (uniformOldCollar_disjoint f p A.tuple.chart
    A.tuple.epsilon A.tuple.radius (A.tuple.signedSaddle h1))
  · exact ⟨z,rfl⟩
  · exact ⟨w,congrArg (fun q : A.tuple.lower.Carrier => (q : S)) hw⟩

theorem SingleCriticalAssembly.trueOldCollar_boundary_iff
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) (z : Rect) :
    letI := A.tuple.lower.charts
    boundaryModel.IsBoundaryPoint (A.trueOldCollar h1 i z) ↔ z.2 = face 0 :=
  uniformOldCollarToOld_boundary_iff f hb p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i z

/-- SAME whole birth diffeomorphism has the actual literal canonical disk evaluation. -/
theorem SingleCriticalAssembly.birthDiskNativeDiffeomorph_value
    (A : SingleCriticalAssembly f hb p Upper) (h0 : A.tuple.index = 0)
    (d : StandardDiskManifold.Disk) :
    letI := A.tuple.roundedCharts
    (((A.birthDiskNativeDiffeomorph h0 d).val : A.tuple.Rounded) : S) =
      diskMap A.tuple.chart (Real.sqrt (2 * A.tuple.epsilon)) d := rfl

/-- Actual norm-preserving signed-core reflection; it preserves every Q0/Q1/Q2. -/
def signedCoreReflection : Plane ≃ₗᵢ[ℝ] Plane where
  toFun z := pairPlaneEquiv (-z 0,z 1)
  invFun z := pairPlaneEquiv (-z 0,z 1)
  left_inv z := by ext j; fin_cases j <;> simp [pair_zero,pair_one]
  right_inv z := by ext j; fin_cases j <;> simp [pair_zero,pair_one]
  map_add' z w := by ext j; fin_cases j <;> simp [pair_zero,pair_one,add_comm]
  map_smul' c z := by ext j; fin_cases j <;> simp [pair_zero,pair_one]
  norm_map' z := by
    change ‖pairPlaneEquiv (-z 0,z 1)‖ = ‖z‖
    have hr := plane_norm_squared (pairPlaneEquiv (-z 0,z 1))
    have hz := plane_norm_squared z
    simp only [pair_zero,pair_one,neg_sq] at hr
    nlinarith [norm_nonneg (pairPlaneEquiv (-z 0,z 1)),norm_nonneg z]

@[simp] theorem signedCoreReflection_Q (idx : Fin 3) (z : Plane) :
    Q idx (signedCoreReflection z) = Q idx z := by
  fin_cases idx <;> simp [Q,signedCoreReflection,pair_zero,pair_one]

/-- The actual signed reflection has determinant minus one in the original ordered Plane basis. -/
theorem signedCoreReflection_det :
    LinearMap.det signedCoreReflection.toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap = -1
  rw [det_eq_coordinate_formula]
  simp [signedCoreReflection,normalVector,tangentVector,pair_zero,pair_one]

/-- Reflection is performed on the selected original signed core BEFORE any modification or transport. -/
theorem signedCoreReflection_core (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) :
    SignedChartCore f p idx (ψ.transHomeomorph signedCoreReflection.toHomeomorph) r := by
  let ψR := ψ.transHomeomorph signedCoreReflection.toHomeomorph
  have hF : ContMDiffOn ordinaryModel ordinaryModel ∞ ψR ψR.source :=
    signedCoreReflection.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
      hCore.2.2.2.1
  have hI : ContMDiffOn ordinaryModel ordinaryModel ∞ ψR.symm ψR.target :=
    hCore.2.2.2.2.1.comp
      signedCoreReflection.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      (fun z hz => hz)
  have hLift : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => (ψR.symm z : S)) ψR.target :=
    hCore.2.2.2.2.2.1.comp
      signedCoreReflection.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn
      (fun z hz => hz)
  refine ⟨hCore.1,?_,hCore.2.2.1,hF,hI,hLift,?_,hCore.2.2.2.2.2.2.2.1,?_⟩
  · change signedCoreReflection (ψ p) = 0
    rw [hCore.2.1,map_zero]
  · intro q hq
    rw [hCore.2.2.2.2.2.2.1 q hq]
    change f (p : S) + Q idx (ψ q) = f (p : S) + Q idx (signedCoreReflection (ψ q))
    rw [signedCoreReflection_Q]
  · intro z hz
    change signedCoreReflection.symm z ∈ ψ.target
    apply hCore.2.2.2.2.2.2.2.2
    simpa only [Metric.mem_closedBall,dist_zero_right,signedCoreReflection.symm.norm_map] using hz

/-- Actual same-core Transport producer: the selected original core precedes every exterior field and modification. -/
theorem exists_criticalTuple_on_core (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p : S) < 1) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) (idx : Fin 3)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (Upper : ℝ) (hUpper : 0 < Upper) :
    ∃ T : CriticalTuple f hb p Upper, T.index = idx ∧ T.chart = ψ ∧ T.radius = r := by
  obtain ⟨η, τext, Next, Kext, Vext, χext, Oext, hCoarse, hScale⟩ :=
    SurfaceCriticalHandleTransport.exists_actual_single_critical_surgery_bridge_on_signed_chart_core
      f hb p hp hc hFinite hValues idx ψ r hCore
  obtain ⟨ε, M, Φ, ha, hRA, hbE, hRB, hBG, hGA, δ, σ, P0, W, Kspace,
    α, Oα, N, Kparam, R, hFacts⟩ := hScale Upper hUpper
  rcases hFacts with ⟨hεU, hεη, hετ, hSigned, hMod, hCov, hMaps, hInner,
    hWdef, hOα, hTrace, hαOne, hαBounds, hαCompact, hαSupp, hN, hCover,
    hKparam, hRZero, hR, hR0, hNormalize, hP0, hCP0, hPport, hKspace,
    hWZero, hW, hAll, hFlow, hEs, hMatching, hDeep, hScalarE, hMono,
    hDisplace, hBoundaryFlow, hExterior, hSigns, hNative⟩
  have hLe : ∀ q : SurfaceInterior S,
      roundedScalar f M (step W 0 1 q : S) ≤ f (p : S) - ε ↔
        f (q : S) ≤ f (p : S) + ε := by
    intro q
    have h := (hSigns 0 (by norm_num) 1 (by norm_num) q).2.1
    simp only [SurfaceCriticalHandleTransport.criticalLevelError_apply,
      zero_mul, one_mul, mul_zero, sub_zero] at h
    change f (step W 0 1 q : S) - M (step W 0 1 q : S) ≤ f (p : S) - ε ↔ _
    constructor
    · intro hq
      have hz := h.mp (by linarith)
      linarith
    · intro hq
      have hz := h.mpr (by linarith)
      linarith
  exact ⟨{
    index := idx, chart := ψ, radius := r, core := hCore
    eta := η, exteriorTime := τext, exteriorOpen := Next, exteriorCompact := Kext
    exteriorField := Vext, exteriorCutoff := χext, exteriorOriginalOpen := Oext
    exteriorData := hCoarse, epsilon := ε, epsilon_upper := hεU
    epsilon_exterior := ⟨hεη, hετ⟩, signed := hSigned
    modification := M, localTimeMap := Φ, modificationProof := hMod
    lower_lt := ha, upper_lt := hbE, lower_regular := hRA, upper_regular := hRB
    delta := δ, sigma := σ, innerBuffer := hInner, plateau := α
    parameterReciprocal := R, field := W, fieldFormula := hWdef
    spatialCompact := Kspace, spatialCompact_compact := hKspace
    zero_off_support := hWZero, smoothField := hW
    localSource := P0, localSource_open := hP0, cells_in_source := hCP0
    source_in_port := hPport, matching := hMatching, deepFixed := hDeep
    sublevel_iff := hLe, exteriorFormula := hExterior },rfl,rfl,rfl⟩

/-- Actual coordinates relative to a chosen chart of the ORIGINAL oriented atlas. -/
def orientedCoreCoordinates (e : OpenPartialHomeomorph S HalfPlane)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (z : Plane) : Plane :=
  boundaryModel (e (ψ.symm z : S))

theorem orientedCoreCoordinates_contDiffOn (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (hWithin : Uψ ψ ⊆ e.source) :
    ContDiffOn ℝ ∞ (orientedCoreCoordinates e ψ) ψ.target := by
  have hG : ContMDiffOn ordinaryModel boundaryModel ∞
      (fun z : Plane => e (ψ.symm z : S)) ψ.target :=
    (contMDiffOn_of_mem_maximalAtlas he).comp hCore.2.2.2.2.2.1
      (fun z hz => hWithin ⟨ψ.symm z,ψ.map_target hz,rfl⟩)
  exact contMDiffOn_iff_contDiffOn.mp (boundaryModel.contMDiff.comp_contMDiffOn hG)

/-- Actual native chart inverse, inclusion, oriented chart and model differential give full coordinate rank. -/
theorem orientedCoreCoordinates_fderiv_injective (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (hWithin : Uψ ψ ⊆ e.source) (z : Plane) (hz : z ∈ ψ.target) :
    Injective (fderiv ℝ (orientedCoreCoordinates e ψ) z) := by
  let l : Plane → S := fun w => (ψ.symm w : S)
  let g : Plane → HalfPlane := e ∘ l
  have hψ : ψ.MDifferentiable ordinaryModel ordinaryModel :=
    ⟨hCore.2.2.2.1.mdifferentiableOn (by simp),
      hCore.2.2.2.2.1.mdifferentiableOn (by simp)⟩
  have hl : ContMDiffAt ordinaryModel boundaryModel ∞ l z :=
    hCore.2.2.2.2.2.1.contMDiffAt (ψ.open_target.mem_nhds hz)
  have hli : Injective (mfderiv ordinaryModel boundaryModel l z) := by
    change Injective (mfderiv ordinaryModel boundaryModel
      ((Subtype.val : SurfaceInterior S → S) ∘ ψ.symm) z)
    rw [mfderiv_comp z ((interior_inclusion_contMDiff (ψ.symm z)).mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt_symm hz)]
    exact (actualInteriorInclusion_mfderiv_injective _).comp (hψ.symm.mfderiv_injective hz)
  have hq : l z ∈ e.source := hWithin ⟨ψ.symm z,ψ.map_target hz,rfl⟩
  have hE : e.MDifferentiable boundaryModel boundaryModel :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  have hg : ContMDiffAt ordinaryModel boundaryModel ∞ g z :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hq)).comp z hl
  have hgi : Injective (mfderiv ordinaryModel boundaryModel g z) := by
    rw [mfderiv_comp z (hE.mdifferentiableAt hq) (hl.mdifferentiableAt (by simp))]
    exact (hE.mfderiv_injective hq).comp hli
  have hni : Injective (mfderiv ordinaryModel ordinaryModel (orientedCoreCoordinates e ψ) z) := by
    change Injective (mfderiv ordinaryModel ordinaryModel (boundaryModel ∘ g) z)
    rw [mfderiv_comp z boundaryModel.mdifferentiableAt (hg.mdifferentiableAt (by simp)),
      boundaryModel.hasMFDerivAt.mfderiv]
    exact Function.injective_id.comp hgi
  rw [show ordinaryModel = 𝓘(ℝ,Plane) from rfl,mfderiv_eq_fderiv] at hni
  intro v w hvw
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.injective
  apply hni
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (orientedCoreCoordinates e ψ z)).symm hvw

/-- Actual target restriction retains the SAME coordinate functions and a positive closed-ball core radius. -/
theorem signedCore_target_restriction (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (U : Set Plane) (hU : IsOpen U) (h0 : (0 : Plane) ∈ U) :
    ∃ r' : ℝ, SignedChartCore f p idx (ψ.symm.restrOpen U hU).symm r' := by
  let ψU := (ψ.symm.restrOpen U hU).symm
  have hZero : (0 : Plane) ∈ ψ.target := hCore.2.1 ▸ ψ.map_source hCore.1
  have hZeroU : (0 : Plane) ∈ ψU.target := ⟨hZero,h0⟩
  have hInvZero : ψU.symm 0 = p := by
    change ψ.symm 0 = p
    rw [← hCore.2.1,ψ.left_inv hCore.1]
  have hpU : p ∈ ψU.source := hInvZero ▸ ψU.map_target hZeroU
  have hsource : ψU.source ⊆ ψ.source := fun _ hq => hq.1
  have htarget : ψU.target ⊆ ψ.target := fun _ hz => hz.1
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp (ψU.open_target.mem_nhds hZeroU)
  let r' := ρ / 8
  have hr' : 0 < r' := by dsimp [r']; positivity
  have hClosed : Metric.closedBall (0 : Plane) (4 * r') ⊆ ψU.target := by
    intro z hz
    apply hBall
    rw [Metric.mem_ball,dist_zero_right]
    have hz' : ‖z‖ ≤ 4 * r' := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    dsimp [r'] at hz'
    linarith
  refine ⟨r',hpU,hCore.2.1,interior_inclusion_isOpenEmbedding.isOpenMap _ ψU.open_source,
    hCore.2.2.2.1.mono hsource,hCore.2.2.2.2.1.mono htarget,
    hCore.2.2.2.2.2.1.mono htarget,?_,hr',hClosed⟩
  intro q hq
  exact hCore.2.2.2.2.2.2.1 q (hsource hq)

/-- Actual determinant on the literal ordered Plane coordinates is continuous. -/
theorem planeDet_continuous :
    Continuous (fun L : Plane →L[ℝ] Plane => LinearMap.det L.toLinearMap) := by
  have he : (fun L : Plane →L[ℝ] Plane => LinearMap.det L.toLinearMap) =
      fun L => L normalVector 0 * L tangentVector 1 - L tangentVector 0 * L normalVector 1 := by
    funext L
    exact det_eq_coordinate_formula L
  rw [he]
  fun_prop

theorem orientedCoreCoordinates_det_ne_zero (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (hWithin : Uψ ψ ⊆ e.source) (z : Plane) (hz : z ∈ ψ.target) :
    LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) z).toLinearMap ≠ 0 := by
  intro hdet
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet)
    (LinearMap.ker_eq_bot.mpr (orientedCoreCoordinates_fderiv_injective f p idx ψ r
      hCore e he hWithin z hz))

/-- Actual reflected inverse coordinates reverse the ORIGINAL oriented-chart determinant. -/
theorem orientedCoreCoordinates_reflected_det (e : OpenPartialHomeomorph S HalfPlane)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (z : Plane)
    (hf : DifferentiableAt ℝ (orientedCoreCoordinates e ψ) (signedCoreReflection.symm z)) :
    LinearMap.det (fderiv ℝ (orientedCoreCoordinates e
      (ψ.transHomeomorph signedCoreReflection.toHomeomorph)) z).toLinearMap =
        -LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) (signedCoreReflection.symm z)).toLinearMap := by
  have heq : orientedCoreCoordinates e (ψ.transHomeomorph signedCoreReflection.toHomeomorph) =
      orientedCoreCoordinates e ψ ∘ signedCoreReflection.symm := rfl
  have hRder : fderiv ℝ (signedCoreReflection.symm : Plane → Plane) z =
      signedCoreReflection.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    change fderiv ℝ (signedCoreReflection.symm.toContinuousLinearEquiv : Plane → Plane) z = _
    exact signedCoreReflection.symm.toContinuousLinearEquiv.hasFDerivAt.fderiv
  rw [heq,fderiv_comp z hf signedCoreReflection.symm.toContinuousLinearEquiv.differentiable.differentiableAt,hRder]
  change LinearMap.det ((fderiv ℝ (orientedCoreCoordinates e ψ) (signedCoreReflection.symm z)).toLinearMap.comp
    signedCoreReflection.symm.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_comp]
  have hr : LinearMap.det signedCoreReflection.symm.toLinearEquiv.toLinearMap = -1 := by
    change LinearMap.det signedCoreReflection.toLinearEquiv.toLinearMap = -1
    exact signedCoreReflection_det
  rw [hr]
  ring

/-- Positive original signed core is selected by actual differential sign and norm/Q-preserving reflection. -/
theorem exists_positive_signed_core_in_chart (f : Scalar (S := S)) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (hep : (p : S) ∈ e.source) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ),
      SignedChartCore f p idx ψ r ∧ Uψ ψ ⊆ e.source ∧
      ∀ z ∈ ψ.target, 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) z).toLinearMap := by
  obtain ⟨idx,ψ,r,hCore⟩ := exists_signed_chart_core f p hp
  let U : Set Plane := ψ.target ∩ ψ.symm ⁻¹' ((Subtype.val : SurfaceInterior S → S) ⁻¹' e.source)
  have hU : IsOpen U := ψ.isOpen_inter_preimage_symm (e.open_source.preimage continuous_subtype_val)
  have hZero : (0 : Plane) ∈ ψ.target := hCore.2.1 ▸ ψ.map_source hCore.1
  have hInvZero : ψ.symm 0 = p := by rw [← hCore.2.1,ψ.left_inv hCore.1]
  have hZeroU : (0 : Plane) ∈ U := by
    refine ⟨hZero,?_⟩
    change (ψ.symm 0 : S) ∈ e.source
    rw [hInvZero]
    exact hep
  let ψ₀ := (ψ.symm.restrOpen U hU).symm
  obtain ⟨r₀,hCore₀⟩ := signedCore_target_restriction f p idx ψ r hCore U hU hZeroU
  have hWithin₀ : Uψ ψ₀ ⊆ e.source := by
    rintro q ⟨w,hw,rfl⟩
    have hz := (ψ₀.map_source hw).2.2
    change (ψ₀.symm (ψ₀ w) : S) ∈ e.source at hz
    rwa [ψ₀.left_inv hw] at hz
  have hZero₀ : (0 : Plane) ∈ ψ₀.target := hCore₀.2.1 ▸ ψ₀.map_source hCore₀.1
  have hNZ := orientedCoreCoordinates_det_ne_zero f p idx ψ₀ r₀ hCore₀ e he hWithin₀ 0 hZero₀
  have hChoice : ∃ (ψ₁ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r₁ : ℝ),
      SignedChartCore f p idx ψ₁ r₁ ∧ Uψ ψ₁ ⊆ e.source ∧
        0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ₁) 0).toLinearMap := by
    by_cases hPos : 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ₀) 0).toLinearMap
    · exact ⟨ψ₀,r₀,hCore₀,hWithin₀,hPos⟩
    · let ψ₁ := ψ₀.transHomeomorph signedCoreReflection.toHomeomorph
      have hf := ((orientedCoreCoordinates_contDiffOn f p idx ψ₀ r₀ hCore₀ e he hWithin₀).contDiffAt
        (ψ₀.open_target.mem_nhds hZero₀)).differentiableAt (by simp)
      have hDet := orientedCoreCoordinates_reflected_det e ψ₀ 0 (by simpa only [map_zero] using hf)
      refine ⟨ψ₁,r₀,signedCoreReflection_core f p idx ψ₀ r₀ hCore₀,hWithin₀,?_⟩
      change 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e
        (ψ₀.transHomeomorph signedCoreReflection.toHomeomorph)) 0).toLinearMap
      rw [hDet,map_zero]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hPos) hNZ)
  obtain ⟨ψ₁,r₁,hCore₁,hWithin₁,hPos₁⟩ := hChoice
  have hZero₁ : (0 : Plane) ∈ ψ₁.target := hCore₁.2.1 ▸ ψ₁.map_source hCore₁.1
  have hDer := (orientedCoreCoordinates_contDiffOn f p idx ψ₁ r₁ hCore₁ e he hWithin₁).continuousOn_fderiv_of_isOpen ψ₁.open_target (by simp)
  have hDetC : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ₁) z).toLinearMap) 0 :=
    (planeDet_continuous.comp_continuousOn hDer).continuousAt (ψ₁.open_target.mem_nhds hZero₁)
  have hN : ψ₁.target ∩ {z | 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ₁) z).toLinearMap} ∈ 𝓝 0 :=
    inter_mem (ψ₁.open_target.mem_nhds hZero₁) (hDetC.eventually (isOpen_Ioi.mem_nhds hPos₁))
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp hN
  let ψ₂ := (ψ₁.symm.restrOpen (Metric.ball 0 ρ) Metric.isOpen_ball).symm
  obtain ⟨r₂,hCore₂⟩ := signedCore_target_restriction f p idx ψ₁ r₁ hCore₁
    (Metric.ball 0 ρ) Metric.isOpen_ball (by simpa using hρ)
  refine ⟨idx,ψ₂,r₂,hCore₂,?_,?_⟩
  · rintro q ⟨w,hw,rfl⟩
    exact hWithin₁ ⟨w,hw.1,rfl⟩
  · intro z hz
    exact (hBall hz.2).2

/-- ORIGINAL OrientedAtlas chooses a positive signed core BEFORE arbitrary Upper and SAME on-core Transport. -/
theorem exists_oriented_one_step_assembly (o : OrientedAtlas S) (f : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hc : f (p : S) < 1) (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f)) :
    ∃ (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
      (e : OpenPartialHomeomorph S HalfPlane), e ∈ o.charts ∧
      SignedChartCore f p idx ψ r ∧ Uψ ψ ⊆ e.source ∧
      (∀ z ∈ ψ.target, 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) z).toLinearMap) ∧
      ∀ Upper : ℝ, 0 < Upper → ∃ A : SingleCriticalAssembly f hb p Upper,
        A.tuple.index = idx ∧ A.tuple.chart = ψ ∧ A.tuple.radius = r := by
  obtain ⟨e,he,hep⟩ := o.covers (p : S)
  obtain ⟨idx,ψ,r,hCore,hWithin,hPos⟩ := exists_positive_signed_core_in_chart f p hp e (o.smooth he) hep
  refine ⟨idx,ψ,r,e,he,hCore,hWithin,hPos,?_⟩
  intro Upper hUpper
  obtain ⟨T,hidx,hchart,hr⟩ := exists_criticalTuple_on_core f hb p hp hc hFinite hValues
    idx ψ r hCore Upper hUpper
  exact ⟨⟨T⟩,hidx,hchart,hr⟩

section NativeOrientedDiffeomorphTransfer
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

/-- The actual whole inverse transports each orientation chart. -/
def diffeomorphPushChart (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c : OpenPartialHomeomorph X HalfPlane) : OpenPartialHomeomorph Y HalfPlane :=
  d.toHomeomorph.symm.toOpenPartialHomeomorph.trans c

@[simp] theorem diffeomorphPushChart_source
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c : OpenPartialHomeomorph X HalfPlane) :
    (diffeomorphPushChart d c).source = d.symm ⁻¹' c.source := by
  simp [diffeomorphPushChart, OpenPartialHomeomorph.trans_source]

@[simp] theorem diffeomorphPushChart_target
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c : OpenPartialHomeomorph X HalfPlane) :
    (diffeomorphPushChart d c).target = c.target := by
  simp [diffeomorphPushChart, OpenPartialHomeomorph.trans_target]

 theorem diffeomorphPushChart_maximal
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c : OpenPartialHomeomorph X HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X) :
    diffeomorphPushChart d c ∈ IsManifold.maximalAtlas boundaryModel ∞ Y := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [diffeomorphPushChart_source]
    change ContMDiffOn boundaryModel boundaryModel ∞ (c ∘ d.symm)
      (d.symm ⁻¹' c.source)
    exact (contMDiffOn_of_mem_maximalAtlas hc).comp d.symm.contMDiff.contMDiffOn
      (fun y hy => hy)
  · rw [diffeomorphPushChart_target]
    change ContMDiffOn boundaryModel boundaryModel ∞ (d ∘ c.symm) c.target
    exact d.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)

/-- Whole extended transitions retain both their exact source and coordinate function. -/
theorem diffeomorphPushChart_transition_source
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c c' : OpenPartialHomeomorph X HalfPlane) :
    (boundaryModel.extendCoordChange (diffeomorphPushChart d c)
      (diffeomorphPushChart d c')).source =
      (boundaryModel.extendCoordChange c c').source := by
  ext y
  simp [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
    diffeomorphPushChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.extend_source,
    OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_coe_symm]

 theorem diffeomorphPushChart_transition_function
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c c' : OpenPartialHomeomorph X HalfPlane) :
    (boundaryModel.extendCoordChange (diffeomorphPushChart d c)
      (diffeomorphPushChart d c') : Plane → Plane) =
      (boundaryModel.extendCoordChange c c' : Plane → Plane) := by
  funext y
  simp [ModelWithCorners.extendCoordChange, diffeomorphPushChart,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
    Function.comp_apply]

/-- A covering subatlas with positive WHOLE overlaps in the already fixed native atlas. -/
def pushNativeOrientedAtlas (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (o : OrientedAtlas X) : OrientedAtlas Y where
  charts := diffeomorphPushChart d '' o.charts
  smooth := by
    rintro _ ⟨c,hc,rfl⟩
    exact diffeomorphPushChart_maximal d c (o.smooth hc)
  covers y := by
    obtain ⟨c,hc,hy⟩ := o.covers (d.symm y)
    exact ⟨diffeomorphPushChart d c,⟨c,hc,rfl⟩,by simpa using hy⟩
  positive := by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨c',hc',rfl⟩ y hy
    rw [diffeomorphPushChart_transition_source] at hy
    have hp := o.positive c hc c' hc' y hy
    simpa only [transitionDerivative, diffeomorphPushChart_transition_function,
      diffeomorphPushChart_transition_source] using hp

end NativeOrientedDiffeomorphTransfer

/-- Exact target of an actual open chart restriction. -/
theorem nativeRestrictChart_target {X : Type*} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X HalfPlane) (V : Set X) (hV : IsOpen V) :
    (c.restrOpen V hV).target = c.target ∩ c.symm ⁻¹' V := rfl

section NativeImmersionOrientationCoordinates
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

/-- Actual extended coordinate map, including native boundary-to-interior maps. -/
def nativeMapCoordinates (F : X → Y) (c : OpenPartialHomeomorph X HalfPlane)
    (e : OpenPartialHomeomorph Y HalfPlane) : Plane → Plane :=
  (e.extend boundaryModel) ∘ F ∘ (c.extend boundaryModel).symm

def nativeMapCoordinateDomain (F : X → Y) (c : OpenPartialHomeomorph X HalfPlane)
    (e : OpenPartialHomeomorph Y HalfPlane) : Set Plane :=
  (c.extend boundaryModel).target ∩
    (c.extend boundaryModel).symm ⁻¹' (F ⁻¹' e.source)

/-- Positivity refers to the actual within-domain differential, without an
intrinsic-boundary-preservation assumption. -/
def PositiveNativeMap (oX : OrientedAtlas X) (oY : OrientedAtlas Y) (F : X → Y) : Prop :=
  ∀ c ∈ oX.charts, ∀ e ∈ oY.charts,
    ∀ y ∈ nativeMapCoordinateDomain F c e,
      0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
        (nativeMapCoordinateDomain F c e) y).toLinearMap

/-- The exact coordinate domain is an actual restricted native chart target. -/
theorem nativeMapCoordinateDomain_eq_restricted_target (F : X → Y) (hF : Continuous F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane) :
    nativeMapCoordinateDomain F c e =
      ((c.restrOpen (F ⁻¹' e.source) (e.open_source.preimage hF)).extend boundaryModel).target := by
  ext y
  simp [nativeMapCoordinateDomain, OpenPartialHomeomorph.extend_target,
    OpenPartialHomeomorph.extend_coe_symm, nativeRestrictChart_target,
    and_assoc, and_left_comm, and_comm]

 theorem nativeMapCoordinateDomain_uniqueDiffOn (F : X → Y) (hF : Continuous F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane) :
    UniqueDiffOn ℝ (nativeMapCoordinateDomain F c e) := by
  rw [nativeMapCoordinateDomain_eq_restricted_target F hF]
  rw [OpenPartialHomeomorph.extend_target]
  exact boundaryModel.uniqueDiffOn_preimage
    (c.restrOpen (F ⁻¹' e.source) (e.open_source.preimage hF)).open_target

 theorem nativeMapCoordinates_contDiffOn (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y) :
    ContDiffOn ℝ ∞ (nativeMapCoordinates F c e) (nativeMapCoordinateDomain F c e) := by
  have hInv : ContMDiffOn ordinaryModel boundaryModel ∞ (c.extend boundaryModel).symm
      (c.extend boundaryModel).target := by
    simpa only [OpenPartialHomeomorph.extend_target'] using contMDiffOn_extend_symm hc
  apply contMDiffOn_iff_contDiffOn.mp
  exact (e.contMDiffOn_extend he).comp
    (hF.comp_contMDiffOn (hInv.mono inter_subset_left)) (fun y hy => hy.2)

/-- The actual full native rank produces a nonzero determinant on every entire overlap. -/
theorem nativeMapCoordinates_fderivWithin_injective (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hRank : ∀ x, Injective (mfderiv boundaryModel boundaryModel F x))
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F c e) :
    Injective (fderivWithin ℝ (nativeMapCoordinates F c e)
      (nativeMapCoordinateDomain F c e) y) := by
  let U := nativeMapCoordinateDomain F c e
  have hU : UniqueMDiffWithinAt ordinaryModel U y :=
    (nativeMapCoordinateDomain_uniqueDiffOn F hF.continuous c e).uniqueMDiffOn y hy
  have hSub : U ⊆ range boundaryModel :=
    fun z hz => c.extend_target_subset_range hz.1
  have hc1 : c ∈ IsManifold.maximalAtlas boundaryModel 1 X :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hc
  have he1 : e ∈ IsManifold.maximalAtlas boundaryModel 1 Y :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  have hInv := mdifferentiableWithinAt_extend_symm hc1 hy.1
  have hInvU := hInv.mono hSub
  have hFD := (hF ((c.extend boundaryModel).symm y)).mdifferentiableAt (by simp)
  have hED := e.mdifferentiableAt_extend he1 hy.2
  have hFI := hFD.comp_mdifferentiableWithinAt y hInvU
  have hNative : Injective (mfderivWithin ordinaryModel ordinaryModel
      (nativeMapCoordinates F c e) U y) := by
    change Injective (mfderivWithin ordinaryModel ordinaryModel
      ((e.extend boundaryModel) ∘ F ∘ (c.extend boundaryModel).symm) U y)
    rw [mfderiv_comp_mfderivWithin y hED hFI hU,
      mfderiv_comp_mfderivWithin y hFD hInvU hU,
      mfderivWithin_subset hSub hU hInv]
    exact (isInvertible_mfderiv_extend he1 hy.2).injective.comp
      ((hRank _).comp (isInvertible_mfderivWithin_extend_symm hc1 hy.1).injective)
  rw [show ordinaryModel = 𝓘(ℝ,Plane) from rfl, mfderivWithin_eq_fderivWithin] at hNative
  intro v w hvw
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.injective
  apply hNative
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (nativeMapCoordinates F c e y)).symm hvw

 theorem nativeMapCoordinates_det_ne_zero (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hRank : ∀ x, Injective (mfderiv boundaryModel boundaryModel F x))
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F c e) :
    LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
      (nativeMapCoordinateDomain F c e) y).toLinearMap ≠ 0 := by
  have hi := nativeMapCoordinates_fderivWithin_injective F hF hRank c e hc he y hy
  intro hdet
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) (LinearMap.ker_eq_bot.mpr hi)

/-- The sign used for chart selection is continuous on the whole native overlap,
including its closed-half-plane boundary points. -/
theorem nativeMapCoordinates_det_continuousOn (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y) :
    ContinuousOn (fun y => LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
      (nativeMapCoordinateDomain F c e) y).toLinearMap) (nativeMapCoordinateDomain F c e) :=
  planeDet_continuous.comp_continuousOn
    ((nativeMapCoordinates_contDiffOn F hF c e hc he).continuousOn_fderivWithin
      (nativeMapCoordinateDomain_uniqueDiffOn F hF.continuous c e) (by simp))

end NativeImmersionOrientationCoordinates

/-- The native orientation reflection preserves the normal half-plane coordinate. -/
def nativeTangentReflectionPlane : Plane ≃ₗᵢ[ℝ] Plane where
  toFun z := pairPlaneEquiv (z 0,-z 1)
  invFun z := pairPlaneEquiv (z 0,-z 1)
  left_inv z := by ext j; fin_cases j <;> simp [pair_zero,pair_one]
  right_inv z := by ext j; fin_cases j <;> simp [pair_zero,pair_one]
  map_add' z w := by ext j; fin_cases j <;> simp [pair_zero,pair_one,add_comm]
  map_smul' c z := by ext j; fin_cases j <;> simp [pair_zero,pair_one]
  norm_map' z := by
    change ‖pairPlaneEquiv (z 0,-z 1)‖ = ‖z‖
    have hr := plane_norm_squared (pairPlaneEquiv (z 0,-z 1))
    have hz := plane_norm_squared z
    simp only [pair_zero,pair_one,neg_sq] at hr
    nlinarith [norm_nonneg (pairPlaneEquiv (z 0,-z 1)),norm_nonneg z]

 theorem nativeTangentReflectionPlane_det :
    LinearMap.det nativeTangentReflectionPlane.toLinearEquiv.toLinearMap = -1 := by
  change LinearMap.det nativeTangentReflectionPlane.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap = -1
  rw [det_eq_coordinate_formula]
  simp [nativeTangentReflectionPlane,normalVector,tangentVector,pair_zero,pair_one]

/-- A whole native half-plane homeomorphism, not an arbitrary plane reparametrization. -/
def nativeTangentReflectionHomeomorph : HalfPlane ≃ₜ HalfPlane where
  toFun x := ⟨nativeTangentReflectionPlane x.val, by simpa [nativeTangentReflectionPlane,pair_zero] using x.property⟩
  invFun x := ⟨nativeTangentReflectionPlane x.val, by simpa [nativeTangentReflectionPlane,pair_zero] using x.property⟩
  left_inv x := by apply Subtype.ext; ext j; fin_cases j <;> simp [nativeTangentReflectionPlane,pair_zero,pair_one]
  right_inv x := by apply Subtype.ext; ext j; fin_cases j <;> simp [nativeTangentReflectionPlane,pair_zero,pair_one]
  continuous_toFun := (nativeTangentReflectionPlane.continuous.comp continuous_subtype_val).subtype_mk (by intro x; simpa [nativeTangentReflectionPlane,pair_zero] using x.property)
  continuous_invFun := (nativeTangentReflectionPlane.continuous.comp continuous_subtype_val).subtype_mk (by intro x; simpa [nativeTangentReflectionPlane,pair_zero] using x.property)

@[simp] theorem nativeTangentReflection_model (x : HalfPlane) :
    boundaryModel (nativeTangentReflectionHomeomorph x) =
      nativeTangentReflectionPlane (boundaryModel x) := rfl

/-- Clipping only the normal coordinate commutes with the native tangential reflection. -/
theorem nativeTangentReflection_symm_model (z : Plane) :
    nativeTangentReflectionHomeomorph.symm (boundaryModel.symm z) =
      boundaryModel.symm (nativeTangentReflectionPlane z) := by
  apply Subtype.ext
  ext j
  fin_cases j <;> simp [nativeTangentReflectionHomeomorph,nativeTangentReflectionPlane,
    modelWithCornersEuclideanHalfSpace_symm_apply,pair_zero,pair_one]

 theorem nativeTangentReflection_contMDiff :
    ContMDiff boundaryModel boundaryModel ∞ nativeTangentReflectionHomeomorph := by
  rw [contMDiff_iff]
  refine ⟨nativeTangentReflectionHomeomorph.continuous,?_⟩
  intro x y
  have hR : ContDiffOn ℝ ∞ (boundaryModel ∘ nativeTangentReflectionHomeomorph ∘
      boundaryModel.symm) (range boundaryModel) := by
    apply nativeTangentReflectionPlane.contDiff.contDiffOn.congr
    intro z hz
    change boundaryModel (nativeTangentReflectionHomeomorph (boundaryModel.symm z)) = _
    rw [nativeTangentReflection_model,boundaryModel.right_inv hz]
  simpa [extChartAt,chartAt_self_eq,OpenPartialHomeomorph.extend,
    ModelWithCorners.source_eq,ModelWithCorners.target_eq] using hR

/-- Both directions use the actual native reflection and actual infinity proof. -/
def nativeTangentReflectionDiffeomorph :
    Diffeomorph boundaryModel boundaryModel HalfPlane HalfPlane ∞ where
  toEquiv := nativeTangentReflectionHomeomorph.toEquiv
  contMDiff_toFun := nativeTangentReflection_contMDiff
  contMDiff_invFun := nativeTangentReflection_contMDiff

section NativeOrientationChartRestriction
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

 theorem nativeRestrictChart_maximal (c : OpenPartialHomeomorph X HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X) (V : Set X) (hV : IsOpen V) :
    c.restrOpen V hV ∈ IsManifold.maximalAtlas boundaryModel ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · exact (contMDiffOn_of_mem_maximalAtlas hc).mono inter_subset_left
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).mono inter_subset_left

/-- Restriction preserves the actual coordinate function, on its genuine smaller source. -/
theorem nativeRestrictChart_coordinate_domain_subset (F : X → Y)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (V : Set X) (hV : IsOpen V) :
    nativeMapCoordinateDomain F (c.restrOpen V hV) e ⊆ nativeMapCoordinateDomain F c e := by
  intro y hy
  simp only [nativeMapCoordinateDomain,OpenPartialHomeomorph.extend_target,
    nativeRestrictChart_target,Set.mem_inter_iff,Set.mem_preimage] at hy ⊢
  exact ⟨⟨hy.1.1.1,hy.1.2⟩,hy.2⟩

 theorem nativeRestrictChart_coordinate_derivative (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (V : Set X) (hV : IsOpen V)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F (c.restrOpen V hV) e) :
    fderivWithin ℝ (nativeMapCoordinates F (c.restrOpen V hV) e)
        (nativeMapCoordinateDomain F (c.restrOpen V hV) e) y =
      fderivWithin ℝ (nativeMapCoordinates F c e) (nativeMapCoordinateDomain F c e) y := by
  have hSub := nativeRestrictChart_coordinate_domain_subset F c e V hV
  have hD := (nativeMapCoordinates_contDiffOn F hF c e hc he).differentiableOn (by simp)
  change fderivWithin ℝ (nativeMapCoordinates F c e)
      (nativeMapCoordinateDomain F (c.restrOpen V hV) e) y = _
  exact fderivWithin_subset hSub
    (nativeMapCoordinateDomain_uniqueDiffOn F hF.continuous (c.restrOpen V hV) e y hy)
    (hD y (hSub hy))

/-- An actually positive coordinate germ produces an actual open restricted chart
which is uniformly positive over its entire extended overlap. -/
theorem exists_positive_native_restriction (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (hWithin : c.source ⊆ F ⁻¹' e.source) (x : X) (hx : x ∈ c.source)
    (hpos : 0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
      (nativeMapCoordinateDomain F c e) (c.extend boundaryModel x)).toLinearMap) :
    ∃ V : Set X, ∃ hV : IsOpen V, x ∈ V ∧ V ⊆ c.source ∧
      ∀ y ∈ nativeMapCoordinateDomain F (c.restrOpen V hV) e,
        0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F (c.restrOpen V hV) e)
          (nativeMapCoordinateDomain F (c.restrOpen V hV) e) y).toLinearMap := by
  let D (y : Plane) := LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
    (nativeMapCoordinateDomain F c e) y).toLinearMap
  have hMaps : MapsTo (c.extend boundaryModel) c.source (nativeMapCoordinateDomain F c e) := by
    intro q hq
    refine ⟨(c.extend boundaryModel).map_source (by simpa only [OpenPartialHomeomorph.extend_source] using hq),?_⟩
    change F ((c.extend boundaryModel).symm (c.extend boundaryModel q)) ∈ e.source
    rw [c.extend_left_inv hq]
    exact hWithin hq
  have hC : ContinuousOn (c.extend boundaryModel) c.source :=
    boundaryModel.continuous.comp_continuousOn c.continuousOn
  have hD : ContinuousAt (D ∘ c.extend boundaryModel) x :=
    ((nativeMapCoordinates_det_continuousOn F hF c e hc he).comp hC hMaps).continuousAt
      (c.open_source.mem_nhds hx)
  have hN : {q : X | 0 < D (c.extend boundaryModel q)} ∈ 𝓝 x :=
    hD.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
  obtain ⟨V,hVSub,hV,hxV⟩ := mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds hx) hN)
  refine ⟨V,hV,hxV,(fun q hq => (hVSub hq).1),?_⟩
  intro y hy
  rw [nativeRestrictChart_coordinate_derivative F hF c e hc he V hV y hy]
  have hyV : (c.extend boundaryModel).symm y ∈ V := by
    have ht := hy.1
    simp only [OpenPartialHomeomorph.extend_target,nativeRestrictChart_target,
      Set.mem_inter_iff,Set.mem_preimage] at ht
    exact ht.1.2
  have hpositive := (hVSub hyV).2
  have hTarget : y ∈ (c.extend boundaryModel).target :=
    (nativeRestrictChart_coordinate_domain_subset F c e V hV hy).1
  simpa only [Set.mem_setOf_eq,PartialEquiv.right_inv _ hTarget,D] using hpositive

end NativeOrientationChartRestriction

section NativeOrientationChartReflection
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

/-- Only the tangent coordinate of the actual native half-plane chart is reversed. -/
def reverseNativeChart (c : OpenPartialHomeomorph X HalfPlane) :
    OpenPartialHomeomorph X HalfPlane :=
  c.transHomeomorph nativeTangentReflectionHomeomorph

@[simp] theorem reverseNativeChart_source (c : OpenPartialHomeomorph X HalfPlane) :
    (reverseNativeChart c).source = c.source := by
  simp [reverseNativeChart]

 theorem reverseNativeChart_maximal (c : OpenPartialHomeomorph X HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X) :
    reverseNativeChart c ∈ IsManifold.maximalAtlas boundaryModel ∞ X := by
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · rw [reverseNativeChart_source]
    exact nativeTangentReflection_contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hc)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hc).comp
      nativeTangentReflectionDiffeomorph.symm.contMDiff.contMDiffOn (fun y hy => hy)

 theorem reverseNativeChart_coordinates (F : X → Y)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane) :
    nativeMapCoordinates F (reverseNativeChart c) e =
      nativeMapCoordinates F c e ∘ nativeTangentReflectionPlane := by
  funext y
  change (e.extend boundaryModel) (F (c.symm
    (nativeTangentReflectionHomeomorph.symm (boundaryModel.symm y)))) =
    (e.extend boundaryModel) (F (c.symm (boundaryModel.symm (nativeTangentReflectionPlane y))))
  rw [nativeTangentReflection_symm_model]

 theorem reverseNativeChart_coordinate_domain (F : X → Y)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane) :
    nativeMapCoordinateDomain F (reverseNativeChart c) e =
      nativeTangentReflectionPlane ⁻¹' nativeMapCoordinateDomain F c e := by
  ext y
  simp [nativeMapCoordinateDomain,reverseNativeChart,OpenPartialHomeomorph.extend_target,
    OpenPartialHomeomorph.extend_coe_symm,nativeTangentReflection_symm_model,
    range_modelWithCornersEuclideanHalfSpace,nativeTangentReflectionPlane,pair_zero]

/-- The actual within-overlap determinant changes sign at every point of the
whole reversed native chart, including boundary points. -/
theorem reverseNativeChart_coordinate_det (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F (reverseNativeChart c) e) :
    LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F (reverseNativeChart c) e)
        (nativeMapCoordinateDomain F (reverseNativeChart c) e) y).toLinearMap =
      -LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
        (nativeMapCoordinateDomain F c e) (nativeTangentReflectionPlane y)).toLinearMap := by
  have hMaps : MapsTo nativeTangentReflectionPlane
      (nativeMapCoordinateDomain F (reverseNativeChart c) e) (nativeMapCoordinateDomain F c e) := by
    intro z hz
    simpa only [reverseNativeChart_coordinate_domain,Set.mem_preimage] using hz
  have hUD := nativeMapCoordinateDomain_uniqueDiffOn F hF.continuous (reverseNativeChart c) e y hy
  have hD := (nativeMapCoordinates_contDiffOn F hF c e hc he).differentiableOn (by simp)
    (nativeTangentReflectionPlane y) (hMaps hy)
  have hRder : fderivWithin ℝ (nativeTangentReflectionPlane : Plane → Plane)
      (nativeMapCoordinateDomain F (reverseNativeChart c) e) y =
      nativeTangentReflectionPlane.toContinuousLinearEquiv.toContinuousLinearMap := by
    change fderivWithin ℝ (nativeTangentReflectionPlane.toContinuousLinearEquiv : Plane → Plane) _ y = _
    exact nativeTangentReflectionPlane.toContinuousLinearEquiv.hasFDerivAt.hasFDerivWithinAt.fderivWithin hUD
  rw [reverseNativeChart_coordinates,fderivWithin_comp y hD
    nativeTangentReflectionPlane.toContinuousLinearEquiv.differentiable.differentiableAt.differentiableWithinAt
    hMaps hUD,hRder]
  change LinearMap.det ((fderivWithin ℝ (nativeMapCoordinates F c e) (nativeMapCoordinateDomain F c e)
    (nativeTangentReflectionPlane y)).toLinearMap.comp nativeTangentReflectionPlane.toLinearEquiv.toLinearMap) = _
  rw [LinearMap.det_comp,nativeTangentReflectionPlane_det]
  ring

end NativeOrientationChartReflection

section NativePositiveChartSelection
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

/-- The original oriented atlas and the actual full-rank native map select a
uniformly positive native chart about every point; no positive chart is an input. -/
theorem exists_positive_native_chart (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hRank : ∀ x, Injective (mfderiv boundaryModel boundaryModel F x))
    (o : OrientedAtlas Y) (x : X) :
    ∃ c : OpenPartialHomeomorph X HalfPlane,
      c ∈ IsManifold.maximalAtlas boundaryModel ∞ X ∧ x ∈ c.source ∧
      ∃ e ∈ o.charts, c.source ⊆ F ⁻¹' e.source ∧
        ∀ y ∈ nativeMapCoordinateDomain F c e,
          0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F c e)
            (nativeMapCoordinateDomain F c e) y).toLinearMap := by
  obtain ⟨e,he,hxe⟩ := o.covers (F x)
  let V := F ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage hF.continuous
  let c := (chartAt HalfPlane x).restrOpen V hV
  have hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X :=
    nativeRestrictChart_maximal _ (IsManifold.chart_mem_maximalAtlas x) V hV
  have hx : x ∈ c.source := ⟨mem_chart_source HalfPlane x,hxe⟩
  have hWithin : c.source ⊆ F ⁻¹' e.source := fun q hq => hq.2
  suffices hChoice : ∃ b : OpenPartialHomeomorph X HalfPlane,
      b ∈ IsManifold.maximalAtlas boundaryModel ∞ X ∧ x ∈ b.source ∧
      b.source ⊆ F ⁻¹' e.source ∧
      0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F b e)
        (nativeMapCoordinateDomain F b e) (b.extend boundaryModel x)).toLinearMap by
    obtain ⟨b,hb,hxb,hbWithin,hbpos⟩ := hChoice
    obtain ⟨W,hW,hxW,hWSub,hWpos⟩ := exists_positive_native_restriction F hF b e hb
      (o.smooth he) hbWithin x hxb hbpos
    refine ⟨b.restrOpen W hW,nativeRestrictChart_maximal b hb W hW,
      ⟨hxb,hxW⟩,e,he,(fun q hq => hbWithin hq.1),hWpos⟩
  have hy : c.extend boundaryModel x ∈ nativeMapCoordinateDomain F c e := by
    refine ⟨(c.extend boundaryModel).map_source (by simpa using hx),?_⟩
    change F ((c.extend boundaryModel).symm (c.extend boundaryModel x)) ∈ e.source
    rw [c.extend_left_inv hx]
    exact hxe
  have hne := nativeMapCoordinates_det_ne_zero F hF hRank c e hc (o.smooth he) _ hy
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let b := reverseNativeChart c
    have hxb : x ∈ b.source := by simpa [b] using hx
    have hbin : b.source ⊆ F ⁻¹' e.source := by simpa [b] using hWithin
    have hyb : b.extend boundaryModel x ∈ nativeMapCoordinateDomain F b e := by
      refine ⟨(b.extend boundaryModel).map_source (by simpa using hxb),?_⟩
      change F ((b.extend boundaryModel).symm (b.extend boundaryModel x)) ∈ e.source
      rw [b.extend_left_inv hxb]
      exact hxe
    refine ⟨b,reverseNativeChart_maximal c hc,hxb,hbin,?_⟩
    have hflip := reverseNativeChart_coordinate_det F hF c e hc (o.smooth he) _ hyb
    have hCenter : nativeTangentReflectionPlane (b.extend boundaryModel x) =
        c.extend boundaryModel x := by
      change nativeTangentReflectionPlane (boundaryModel (nativeTangentReflectionHomeomorph (c x))) = _
      rw [nativeTangentReflection_model]
      change nativeTangentReflectionPlane.symm (nativeTangentReflectionPlane (boundaryModel (c x))) = _
      exact nativeTangentReflectionPlane.symm_apply_apply _
    rw [hCenter] at hflip
    change 0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates F (reverseNativeChart c) e)
      (nativeMapCoordinateDomain F (reverseNativeChart c) e) (b.extend boundaryModel x)).toLinearMap
    rw [hflip]
    exact neg_pos.mpr hneg
  · exact ⟨c,hc,hx,hWithin,hpos⟩

end NativePositiveChartSelection

section NativeOrientedAtlasAssembly
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

abbrev nativeCoordinateDerivative (F : X → Y) (c : OpenPartialHomeomorph X HalfPlane)
    (e : OpenPartialHomeomorph Y HalfPlane) (y : Plane) : Plane →L[ℝ] Plane :=
  fderivWithin ℝ (nativeMapCoordinates F c e) (nativeMapCoordinateDomain F c e) y

/-- Actual postcomposition with an ORIGINAL chart transition, with every guard
proved on the entire native overlap. -/
theorem nativeCoordinateDerivative_postchart (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c : OpenPartialHomeomorph X HalfPlane) (e e' : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (he' : e' ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (hWithin : c.source ⊆ F ⁻¹' e.source)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F c e') :
    nativeCoordinateDerivative F c e' y =
      (transitionDerivative e e' (nativeMapCoordinates F c e y)).comp
        (nativeCoordinateDerivative F c e y) := by
  let U := nativeMapCoordinateDomain F c e'
  let G := nativeMapCoordinates F c e
  let T := boundaryModel.extendCoordChange e e'
  have hSub : U ⊆ nativeMapCoordinateDomain F c e := by
    intro z hz
    refine ⟨hz.1,hWithin ?_⟩
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hz.1
  have hMaps : MapsTo G U T.source := by
    intro z hz
    have hq : (c.extend boundaryModel).symm z ∈ c.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hz.1
    change G z ∈ (e.extend boundaryModel).target ∧
      (e.extend boundaryModel).symm (G z) ∈ (e'.extend boundaryModel).source
    refine ⟨(e.extend boundaryModel).map_source (by simpa using hWithin hq),?_⟩
    rw [OpenPartialHomeomorph.extend_source]
    change (e.extend boundaryModel).symm (e.extend boundaryModel (F ((c.extend boundaryModel).symm z))) ∈ e'.source
    rw [e.extend_left_inv (hWithin hq)]
    exact hz.2
  have hEq : EqOn (T ∘ G) (nativeMapCoordinates F c e') U := by
    intro z hz
    have hq : (c.extend boundaryModel).symm z ∈ c.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hz.1
    change (e'.extend boundaryModel) ((e.extend boundaryModel).symm
      (e.extend boundaryModel (F ((c.extend boundaryModel).symm z)))) = _
    rw [e.extend_left_inv (hWithin hq)]
    rfl
  have hG := (nativeMapCoordinates_contDiffOn F hF c e hc he).differentiableOn (by simp)
  have hT := (boundaryModel.contDiffOn_extendCoordChange he he').differentiableOn (by simp)
  have hUD := nativeMapCoordinateDomain_uniqueDiffOn F hF.continuous c e' y hy
  change fderivWithin ℝ _ U y = (fderivWithin ℝ T T.source (G y)).comp
    (fderivWithin ℝ G (nativeMapCoordinateDomain F c e) y)
  rw [← fderivWithin_congr' hEq hy,
    fderivWithin_comp y (hT _ (hMaps hy)) ((hG y (hSub hy)).mono hSub) hMaps hUD,
    fderivWithin_subset hSub hUD (hG y (hSub hy))]

 theorem positive_native_chart_all_targets (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F) (o : OrientedAtlas Y)
    (c : OpenPartialHomeomorph X HalfPlane) (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (e : OpenPartialHomeomorph Y HalfPlane) (he : e ∈ o.charts)
    (hWithin : c.source ⊆ F ⁻¹' e.source)
    (hPositive : ∀ y ∈ nativeMapCoordinateDomain F c e,
      0 < LinearMap.det (nativeCoordinateDerivative F c e y).toLinearMap)
    (e' : OpenPartialHomeomorph Y HalfPlane) (he' : e' ∈ o.charts)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F c e') :
    0 < LinearMap.det (nativeCoordinateDerivative F c e' y).toLinearMap := by
  have hq : (c.extend boundaryModel).symm y ∈ c.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hy.1
  have hyOld : y ∈ nativeMapCoordinateDomain F c e := ⟨hy.1,hWithin hq⟩
  have hOverlap : nativeMapCoordinates F c e y ∈ (boundaryModel.extendCoordChange e e').source := by
    change nativeMapCoordinates F c e y ∈ (e.extend boundaryModel).target ∧
      (e.extend boundaryModel).symm (nativeMapCoordinates F c e y) ∈ (e'.extend boundaryModel).source
    refine ⟨(e.extend boundaryModel).map_source (by simpa using hWithin hq),?_⟩
    rw [OpenPartialHomeomorph.extend_source]
    change (e.extend boundaryModel).symm (e.extend boundaryModel (F ((c.extend boundaryModel).symm y))) ∈ e'.source
    rw [e.extend_left_inv (hWithin hq)]
    exact hy.2
  rw [nativeCoordinateDerivative_postchart F hF c e e' hc (o.smooth he) (o.smooth he') hWithin y hy]
  change 0 < LinearMap.det ((transitionDerivative e e' (nativeMapCoordinates F c e y)).toLinearMap.comp
    (nativeCoordinateDerivative F c e y).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (o.positive e he e' he' _ hOverlap) (hPositive y hyOld)

/-- Actual precomposition through a native chart transition. -/
theorem nativeCoordinateDerivative_prechart (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (c d : OpenPartialHomeomorph X HalfPlane) (e : OpenPartialHomeomorph Y HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (hd : d ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (hWithin : c.source ⊆ F ⁻¹' e.source)
    (y : Plane) (hy : y ∈ (boundaryModel.extendCoordChange c d).source) :
    nativeCoordinateDerivative F c e y =
      (nativeCoordinateDerivative F d e ((boundaryModel.extendCoordChange c d) y)).comp
        (transitionDerivative c d y) := by
  let T := boundaryModel.extendCoordChange c d
  let U := T.source
  let G := nativeMapCoordinates F d e
  have hy' : y ∈ (c.extend boundaryModel).target ∧
      (c.extend boundaryModel).symm y ∈ d.source := by
    simpa only [ModelWithCorners.extendCoordChange,PartialEquiv.trans_source,
      PartialEquiv.symm_source,OpenPartialHomeomorph.extend_source,Set.mem_inter_iff,Set.mem_preimage] using hy
  have hSub : U ⊆ nativeMapCoordinateDomain F c e := by
    intro z hz
    have hz' : z ∈ (c.extend boundaryModel).target ∧
        (c.extend boundaryModel).symm z ∈ d.source := by
      simpa only [ModelWithCorners.extendCoordChange,PartialEquiv.trans_source,
        PartialEquiv.symm_source,OpenPartialHomeomorph.extend_source,Set.mem_inter_iff,Set.mem_preimage,U,T] using hz
    refine ⟨hz'.1,hWithin ?_⟩
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hz'.1
  have hMaps : MapsTo T U (nativeMapCoordinateDomain F d e) := by
    intro z hz
    have hz' : z ∈ (c.extend boundaryModel).target ∧
        (c.extend boundaryModel).symm z ∈ d.source := by
      simpa only [ModelWithCorners.extendCoordChange,PartialEquiv.trans_source,
        PartialEquiv.symm_source,OpenPartialHomeomorph.extend_source,Set.mem_inter_iff,Set.mem_preimage,U,T] using hz
    change (d.extend boundaryModel) ((c.extend boundaryModel).symm z) ∈ (d.extend boundaryModel).target ∧ _
    refine ⟨(d.extend boundaryModel).map_source (by simpa using hz'.2),?_⟩
    change F ((d.extend boundaryModel).symm (d.extend boundaryModel ((c.extend boundaryModel).symm z))) ∈ e.source
    rw [d.extend_left_inv hz'.2]
    exact (hSub hz).2
  have hEq : EqOn (G ∘ T) (nativeMapCoordinates F c e) U := by
    intro z hz
    have hz' : z ∈ (c.extend boundaryModel).target ∧
        (c.extend boundaryModel).symm z ∈ d.source := by
      simpa only [ModelWithCorners.extendCoordChange,PartialEquiv.trans_source,
        PartialEquiv.symm_source,OpenPartialHomeomorph.extend_source,Set.mem_inter_iff,Set.mem_preimage,U,T] using hz
    change (e.extend boundaryModel) (F ((d.extend boundaryModel).symm
      (d.extend boundaryModel ((c.extend boundaryModel).symm z)))) = _
    rw [d.extend_left_inv hz'.2]
    rfl
  have hD := (nativeMapCoordinates_contDiffOn F hF c e hc he).differentiableOn (by simp)
  have hG := (nativeMapCoordinates_contDiffOn F hF d e hd he).differentiableOn (by simp)
  have hT := (boundaryModel.contDiffOn_extendCoordChange hc hd).differentiableOn (by simp)
  have hUD := transition_uniqueDiffOn c d y hy
  change fderivWithin ℝ _ _ y = (fderivWithin ℝ G _ (T y)).comp (fderivWithin ℝ T U y)
  rw [← fderivWithin_subset hSub hUD (hD y (hSub hy)),
    ← fderivWithin_congr' hEq hy,
    fderivWithin_comp y (hG _ (hMaps hy)) (hT y hy) hMaps hUD]

/-- The selected subatlas is computed from the ORIGINAL orientation and actual
native inclusion. Every mixed overlap is positive by actual derivative composition. -/
def nativeImmersionOrientedAtlas (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hRank : ∀ x, Injective (mfderiv boundaryModel boundaryModel F x))
    (o : OrientedAtlas Y) : OrientedAtlas X where
  charts := {c | c ∈ IsManifold.maximalAtlas boundaryModel ∞ X ∧
    ∃ e ∈ o.charts, c.source ⊆ F ⁻¹' e.source ∧
      ∀ y ∈ nativeMapCoordinateDomain F c e,
        0 < LinearMap.det (nativeCoordinateDerivative F c e y).toLinearMap}
  smooth := fun _ hc => hc.1
  covers x := by
    obtain ⟨c,hc,hxc,e,he,hWithin,hPositive⟩ := exists_positive_native_chart F hF hRank o x
    exact ⟨c,⟨hc,e,he,hWithin,hPositive⟩,hxc⟩
  positive := by
    intro c hc d hd y hy
    obtain ⟨hc,e,he,hWithin,hPositive⟩ := hc
    obtain ⟨hd,e',he',hdWithin,hdPositive⟩ := hd
    have hy' : y ∈ (c.extend boundaryModel).target ∧
        (c.extend boundaryModel).symm y ∈ d.source := by
      simpa only [ModelWithCorners.extendCoordChange,PartialEquiv.trans_source,
        PartialEquiv.symm_source,OpenPartialHomeomorph.extend_source,Set.mem_inter_iff,Set.mem_preimage] using hy
    have hq : (c.extend boundaryModel).symm y ∈ c.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hy'.1
    have hY : y ∈ nativeMapCoordinateDomain F c e := ⟨hy'.1,hWithin hq⟩
    have hTY : (boundaryModel.extendCoordChange c d) y ∈ nativeMapCoordinateDomain F d e := by
      change (d.extend boundaryModel) ((c.extend boundaryModel).symm y) ∈ (d.extend boundaryModel).target ∧ _
      refine ⟨(d.extend boundaryModel).map_source (by simpa using hy'.2),?_⟩
      change F ((d.extend boundaryModel).symm (d.extend boundaryModel ((c.extend boundaryModel).symm y))) ∈ e.source
      rw [d.extend_left_inv hy'.2]
      exact hWithin hq
    have hposd := positive_native_chart_all_targets F hF o d hd e' he' hdWithin hdPositive e he _ hTY
    have hposc := hPositive y hY
    rw [nativeCoordinateDerivative_prechart F hF c d e hc hd (o.smooth he) hWithin y hy] at hposc
    change 0 < LinearMap.det ((nativeCoordinateDerivative F d e ((boundaryModel.extendCoordChange c d) y)).toLinearMap.comp
      (transitionDerivative c d y).toLinearMap) at hposc
    rw [LinearMap.det_comp] at hposc
    exact (mul_pos_iff_of_pos_left hposd).mp hposc

 theorem nativeImmersionOrientedAtlas_positive (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hRank : ∀ x, Injective (mfderiv boundaryModel boundaryModel F x))
    (o : OrientedAtlas Y) : PositiveNativeMap (nativeImmersionOrientedAtlas F hF hRank o) o F := by
  intro c hc e' he' y hy
  obtain ⟨hc,e,he,hWithin,hPositive⟩ := hc
  exact positive_native_chart_all_targets F hF o c hc e he hWithin hPositive e' he' y hy

end NativeOrientedAtlasAssembly

/-- Actual native regular sublevels receive a computed ORIGINAL-induced orientation. -/
def nativeSublevelOrientedAtlas (o : OrientedAtlas S) (h : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (a : ℝ) (ha : a < 1) (hRegular : ∀ q : S, h q = a → ¬IsCritical h q) :
    letI := nativeSublevelChartedSpace h hb a ha hRegular
    OrientedAtlas (Sublevel (h : S → ℝ) a) := by
  letI := nativeSublevelChartedSpace h hb a ha hRegular
  letI := native_sublevel_isManifold h hb a ha hRegular
  exact nativeImmersionOrientedAtlas (Subtype.val : Sublevel (h : S → ℝ) a → S)
    (native_sublevel_original_inclusion_contMDiff h hb a ha hRegular)
    (actualNativeSublevel_original_mfderiv_injective h hb a ha hRegular) o

 theorem nativeSublevelOrientedAtlas_inclusion_positive (o : OrientedAtlas S) (h : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → h q = 1)
    (a : ℝ) (ha : a < 1) (hRegular : ∀ q : S, h q = a → ¬IsCritical h q) :
    letI := nativeSublevelChartedSpace h hb a ha hRegular
    PositiveNativeMap (nativeSublevelOrientedAtlas o h hb a ha hRegular) o
      (Subtype.val : Sublevel (h : S → ℝ) a → S) := by
  letI := nativeSublevelChartedSpace h hb a ha hRegular
  letI := native_sublevel_isManifold h hb a ha hRegular
  exact nativeImmersionOrientedAtlas_positive _
    (native_sublevel_original_inclusion_contMDiff h hb a ha hRegular)
    (actualNativeSublevel_original_mfderiv_injective h hb a ha hRegular) o

/-- ORIGINAL lower/upper cut orientation, in its already fixed native atlas. -/
def OriginalCut.orientedAtlas (C : OriginalCut f hb) (o : OrientedAtlas S) :
    letI := C.charts
    OrientedAtlas C.Carrier :=
  nativeSublevelOrientedAtlas o f hb C.value C.lt_one C.regular

 theorem OriginalCut.original_inclusion_positive (C : OriginalCut f hb) (o : OrientedAtlas S) :
    letI := C.charts
    PositiveNativeMap (C.orientedAtlas o) o (Subtype.val : C.Carrier → S) :=
  nativeSublevelOrientedAtlas_inclusion_positive o f hb C.value C.lt_one C.regular

/-- Actual SAME-tuple modified sublevel selector, induced by the ORIGINAL orientation. -/
def CriticalTuple.roundedOrientedAtlas (A : CriticalTuple f hb p Upper) (o : OrientedAtlas S) :
    letI := A.roundedCharts
    OrientedAtlas A.Rounded :=
  nativeSublevelOrientedAtlas o (roundedScalar f A.modification)
    (rounded_boundary f A.modification p A.index A.chart A.epsilon A.radius A.localTimeMap A.modificationProof hb)
    (f (p : S) - A.epsilon)
    (signed_chart_lower_regular f p A.index A.chart A.epsilon A.radius A.signed).1
    (rounded_lower_regular f A.modification p A.index A.chart A.epsilon A.radius A.localTimeMap A.modificationProof)

 theorem CriticalTuple.rounded_original_inclusion_positive
    (A : CriticalTuple f hb p Upper) (o : OrientedAtlas S) :
    letI := A.roundedCharts
    PositiveNativeMap (A.roundedOrientedAtlas o) o (Subtype.val : A.Rounded → S) :=
  nativeSublevelOrientedAtlas_inclusion_positive o (roundedScalar f A.modification)
    (rounded_boundary f A.modification p A.index A.chart A.epsilon A.radius A.localTimeMap A.modificationProof hb)
    (f (p : S) - A.epsilon)
    (signed_chart_lower_regular f p A.index A.chart A.epsilon A.radius A.signed).1
    (rounded_lower_regular f A.modification p A.index A.chart A.epsilon A.radius A.localTimeMap A.modificationProof)

/-- The actual minimal physical quotient receives the computed rounded orientation
through its already proved whole native fold diffeomorphism. -/
def SingleCriticalAssembly.quotientOrientedAtlas
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.quotientCharts
    OrientedAtlas A.PaddedQuotient := by
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  letI := A.tuple.rounded_isManifold
  letI := A.quotient_isManifold
  exact pushNativeOrientedAtlas A.foldNativeDiffeomorph.symm (A.tuple.roundedOrientedAtlas o)

section NativeDiffeomorphOrientationPositivity
variable {X : Type v} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y]

 theorem diffeomorphCoordinate_forward_domain
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c c' : OpenPartialHomeomorph X HalfPlane) :
    nativeMapCoordinateDomain d c (diffeomorphPushChart d c') =
      (boundaryModel.extendCoordChange c c').source := by
  ext y
  simp [nativeMapCoordinateDomain,diffeomorphPushChart,ModelWithCorners.extendCoordChange,
    PartialEquiv.trans_source,OpenPartialHomeomorph.extend_source]

 theorem diffeomorphCoordinate_forward_function
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c c' : OpenPartialHomeomorph X HalfPlane) :
    nativeMapCoordinates d c (diffeomorphPushChart d c') =
      (boundaryModel.extendCoordChange c c' : Plane → Plane) := by
  funext y
  simp [nativeMapCoordinates,diffeomorphPushChart,ModelWithCorners.extendCoordChange,
    OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm]

 theorem diffeomorphCoordinate_inverse_domain
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c c' : OpenPartialHomeomorph X HalfPlane) :
    nativeMapCoordinateDomain d.symm (diffeomorphPushChart d c) c' =
      (boundaryModel.extendCoordChange c c').source := by
  ext y
  simp [nativeMapCoordinateDomain,diffeomorphPushChart,ModelWithCorners.extendCoordChange,
    PartialEquiv.trans_source,OpenPartialHomeomorph.extend_source,OpenPartialHomeomorph.extend_target]

 theorem diffeomorphCoordinate_inverse_function
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (c c' : OpenPartialHomeomorph X HalfPlane) :
    nativeMapCoordinates d.symm (diffeomorphPushChart d c) c' =
      (boundaryModel.extendCoordChange c c' : Plane → Plane) := by
  funext y
  simp [nativeMapCoordinates,diffeomorphPushChart,ModelWithCorners.extendCoordChange,
    OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm]

 theorem pushNativeOrientedAtlas_forward_positive
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞) (o : OrientedAtlas X) :
    PositiveNativeMap o (pushNativeOrientedAtlas d o) d := by
  rintro c hc _ ⟨c',hc',rfl⟩ y hy
  rw [diffeomorphCoordinate_forward_domain] at hy
  simpa only [diffeomorphCoordinate_forward_function,diffeomorphCoordinate_forward_domain,
    transitionDerivative] using o.positive c hc c' hc' y hy

 theorem pushNativeOrientedAtlas_inverse_positive
    (d : Diffeomorph boundaryModel boundaryModel X Y ∞) (o : OrientedAtlas X) :
    PositiveNativeMap (pushNativeOrientedAtlas d o) o d.symm := by
  rintro _ ⟨c,hc,rfl⟩ c' hc' y hy
  rw [diffeomorphCoordinate_inverse_domain] at hy
  simpa only [diffeomorphCoordinate_inverse_function,diffeomorphCoordinate_inverse_domain,
    transitionDerivative] using o.positive c hc c' hc' y hy

end NativeDiffeomorphOrientationPositivity

 theorem SingleCriticalAssembly.foldNative_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.quotientCharts
    letI := A.tuple.roundedCharts
    PositiveNativeMap (A.quotientOrientedAtlas o) (A.tuple.roundedOrientedAtlas o) A.foldNativeDiffeomorph := by
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  letI := A.tuple.rounded_isManifold
  letI := A.quotient_isManifold
  exact pushNativeOrientedAtlas_inverse_positive A.foldNativeDiffeomorph.symm (A.tuple.roundedOrientedAtlas o)

 theorem SingleCriticalAssembly.foldNative_inverse_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.quotientCharts
    letI := A.tuple.roundedCharts
    PositiveNativeMap (A.tuple.roundedOrientedAtlas o) (A.quotientOrientedAtlas o) A.foldNativeDiffeomorph.symm := by
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  letI := A.tuple.rounded_isManifold
  letI := A.quotient_isManifold
  exact pushNativeOrientedAtlas_forward_positive A.foldNativeDiffeomorph.symm (A.tuple.roundedOrientedAtlas o)

section CompatibleNativeImmersionOrientation
variable {X : Type v} {Y : Type u} {Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y] [ChartedSpace HalfPlane Z]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] [IsManifold boundaryModel ∞ Z]

/-- Equal actual original coevaluations give a genuine native differential chain
on the whole map overlap, even for boundary-to-interior maps. -/
theorem compatibleNativeCoordinateDerivative (jX : X → Z) (jY : Y → Z) (F : X → Y)
    (hX : ContMDiff boundaryModel boundaryModel ∞ jX)
    (hY : ContMDiff boundaryModel boundaryModel ∞ jY)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hIdentity : ∀ x, jY (F x) = jX x)
    (c : OpenPartialHomeomorph X HalfPlane) (d : OpenPartialHomeomorph Y HalfPlane)
    (e : OpenPartialHomeomorph Z HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (hd : d ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Z)
    (hWithin : c.source ⊆ jX ⁻¹' e.source)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F c d) :
    nativeCoordinateDerivative jX c e y =
      (nativeCoordinateDerivative jY d e (nativeMapCoordinates F c d y)).comp
        (nativeCoordinateDerivative F c d y) := by
  let U := nativeMapCoordinateDomain F c d
  let G := nativeMapCoordinates F c d
  let J := nativeMapCoordinates jY d e
  have hSub : U ⊆ nativeMapCoordinateDomain jX c e := by
    intro z hz
    refine ⟨hz.1,hWithin ?_⟩
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hz.1
  have hMaps : MapsTo G U (nativeMapCoordinateDomain jY d e) := by
    intro z hz
    change (d.extend boundaryModel) (F ((c.extend boundaryModel).symm z)) ∈
      (d.extend boundaryModel).target ∧ _
    refine ⟨(d.extend boundaryModel).map_source (by simpa using hz.2),?_⟩
    change jY ((d.extend boundaryModel).symm (d.extend boundaryModel (F ((c.extend boundaryModel).symm z)))) ∈ e.source
    rw [d.extend_left_inv hz.2,hIdentity]
    exact (hSub hz).2
  have hEq : EqOn (J ∘ G) (nativeMapCoordinates jX c e) U := by
    intro z hz
    change (e.extend boundaryModel) (jY ((d.extend boundaryModel).symm
      (d.extend boundaryModel (F ((c.extend boundaryModel).symm z))))) = _
    rw [d.extend_left_inv hz.2,hIdentity]
    rfl
  have hDX := (nativeMapCoordinates_contDiffOn jX hX c e hc he).differentiableOn (by simp)
  have hDY := (nativeMapCoordinates_contDiffOn jY hY d e hd he).differentiableOn (by simp)
  have hDF := (nativeMapCoordinates_contDiffOn F hF c d hc hd).differentiableOn (by simp)
  have hUD := nativeMapCoordinateDomain_uniqueDiffOn F hF.continuous c d y hy
  change fderivWithin ℝ _ _ y = (fderivWithin ℝ J _ (G y)).comp (fderivWithin ℝ G U y)
  rw [← fderivWithin_subset hSub hUD (hDX y (hSub hy)),
    ← fderivWithin_congr' hEq hy,
    fderivWithin_comp y (hDY _ (hMaps hy)) (hDF y hy) hMaps hUD]

/-- The ORIGINAL-induced orientations make every actual map with identical
original coevaluation positive, without asking for a desired positive output. -/
theorem compatibleNativeImmersions_positive (jX : X → Z) (jY : Y → Z) (F : X → Y)
    (hX : ContMDiff boundaryModel boundaryModel ∞ jX)
    (hY : ContMDiff boundaryModel boundaryModel ∞ jY)
    (hRankX : ∀ x, Injective (mfderiv boundaryModel boundaryModel jX x))
    (hRankY : ∀ x, Injective (mfderiv boundaryModel boundaryModel jY x))
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hIdentity : ∀ x, jY (F x) = jX x) (o : OrientedAtlas Z) :
    PositiveNativeMap (nativeImmersionOrientedAtlas jX hX hRankX o)
      (nativeImmersionOrientedAtlas jY hY hRankY o) F := by
  intro c hc d hd y hy
  obtain ⟨hc,e,he,hWithin,hPositive⟩ := hc
  obtain ⟨hd,e',he',hdWithin,hdPositive⟩ := hd
  have hq : (c.extend boundaryModel).symm y ∈ c.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hy.1
  have hyX : y ∈ nativeMapCoordinateDomain jX c e := ⟨hy.1,hWithin hq⟩
  have hyY : nativeMapCoordinates F c d y ∈ nativeMapCoordinateDomain jY d e := by
    change (d.extend boundaryModel) (F ((c.extend boundaryModel).symm y)) ∈
      (d.extend boundaryModel).target ∧ _
    refine ⟨(d.extend boundaryModel).map_source (by simpa using hy.2),?_⟩
    change jY ((d.extend boundaryModel).symm (d.extend boundaryModel (F ((c.extend boundaryModel).symm y)))) ∈ e.source
    rw [d.extend_left_inv hy.2,hIdentity]
    exact hWithin hq
  have hpY := positive_native_chart_all_targets jY hY o d hd e' he' hdWithin hdPositive e he _ hyY
  have hpX := hPositive y hyX
  rw [compatibleNativeCoordinateDerivative jX jY F hX hY hF hIdentity c d e hc hd
    (o.smooth he) hWithin y hy] at hpX
  change 0 < LinearMap.det ((nativeCoordinateDerivative jY d e (nativeMapCoordinates F c d y)).toLinearMap.comp
    (nativeCoordinateDerivative F c d y).toLinearMap) at hpX
  rw [LinearMap.det_comp] at hpX
  exact (mul_pos_iff_of_pos_left hpY).mp hpX

end CompatibleNativeImmersionOrientation

/-- The physical old inclusion preserves the computed ORIGINAL orientation on
its entire source. Intrinsic old boundary may land in Rounded interior. -/
theorem SingleCriticalAssembly.oldToRounded_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI : ChartedSpace HalfPlane A.tuple.lower.Carrier := A.tuple.lower.charts
    letI : ChartedSpace HalfPlane A.tuple.Rounded := A.tuple.roundedCharts
    PositiveNativeMap (A.tuple.lower.orientedAtlas o) (A.tuple.roundedOrientedAtlas o) A.oldToRounded := by
  letI : ChartedSpace HalfPlane A.tuple.lower.Carrier := A.tuple.lower.charts
  letI : ChartedSpace HalfPlane A.tuple.Rounded := A.tuple.roundedCharts
  letI : IsManifold boundaryModel ∞ A.tuple.lower.Carrier := native_sublevel_isManifold f hb (f (p : S) - A.tuple.epsilon)
    A.tuple.lower_lt A.tuple.lower_regular
  letI : IsManifold boundaryModel ∞ A.tuple.Rounded := A.tuple.rounded_isManifold
  let hr := roundedScalar f A.tuple.modification
  have hbr : ∀ q : S, boundaryModel.IsBoundaryPoint q → hr q = 1 :=
    rounded_boundary f A.tuple.modification p A.tuple.index A.tuple.chart A.tuple.epsilon
      A.tuple.radius A.tuple.localTimeMap A.tuple.modificationProof hb
  have har : f (p : S) - A.tuple.epsilon < 1 :=
    (signed_chart_lower_regular f p A.tuple.index A.tuple.chart A.tuple.epsilon A.tuple.radius A.tuple.signed).1
  have hrr : ∀ q : S, hr q = f (p : S) - A.tuple.epsilon → ¬IsCritical hr q :=
    rounded_lower_regular f A.tuple.modification p A.tuple.index A.tuple.chart A.tuple.epsilon
      A.tuple.radius A.tuple.localTimeMap A.tuple.modificationProof
  exact @compatibleNativeImmersions_positive A.tuple.lower.Carrier A.tuple.Rounded S
    inferInstance inferInstance inferInstance
    A.tuple.lower.charts A.tuple.roundedCharts inferInstance
    (native_sublevel_isManifold f hb _ A.tuple.lower_lt A.tuple.lower_regular)
    A.tuple.rounded_isManifold inferInstance
    (Subtype.val : A.tuple.lower.Carrier → S) (Subtype.val : A.tuple.Rounded → S) A.oldToRounded
    (native_sublevel_original_inclusion_contMDiff f hb _ A.tuple.lower_lt A.tuple.lower_regular)
    (native_sublevel_original_inclusion_contMDiff hr hbr _ har hrr)
    (actualNativeSublevel_original_mfderiv_injective f hb _ A.tuple.lower_lt A.tuple.lower_regular)
    (actualNativeSublevel_original_mfderiv_injective hr hbr _ har hrr)
    A.oldToRounded_nativeRegular.1 (fun _ => rfl) o

/-- Joint clock-space infinity smoothness of the SAME actual complete step. -/
theorem actualTimeStep_contMDiff (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a : ℝ) :
    ContMDiff augModel ordinaryModel ∞ (fun z : ℝ × SurfaceInterior S => step W a z.1 z.2) := by
  have h := compact_spatial_support_augmented_flow W hW K hK hZero
  have hInsert : ContMDiff augModel (augModel.prod (𝓘(ℝ))) ∞
      (fun z : ℝ × SurfaceInterior S => ((a,z.2),z.1-a)) :=
    (contMDiff_const.prodMk contMDiff_snd).prodMk (contMDiff_fst.sub contMDiff_const)
  exact contMDiff_snd.comp (h.2.2.1.comp hInsert)

/-- Actual complete trajectories are identity outside the fixed spatial support,
for ALL two-clock steps, by support invariance and the actual inverse step. -/
theorem actualStep_eq_self_off_support (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (a b : ℝ) (q : SurfaceInterior S) (hq : q ∉ K) : step W a b q = q := by
  have h := compact_spatial_support_augmented_flow W hW K hK hZero
  have hRange (s t : ℝ) (p : SurfaceInterior S) : step W s t p ∈ K ∪ {p} :=
    h.2.2.2.2.1 (s,p) (t-s)
  by_contra hne
  have hIn : step W a b q ∈ K := by
    rcases hRange a b q with hm | hm
    · exact hm
    · exact (hne (Set.mem_singleton_iff.mp hm)).elim
  have hReverse : step W b a (step W a b q) ∈ K := by
    rcases hRange b a (step W a b q) with hm | hm
    · exact hm
    · exact (Set.mem_singleton_iff.mp hm).symm ▸ hIn
  have hInverse : step W b a (step W a b q) = q :=
    (stepDiffeomorph W hW K hK hZero a b).left_inv q
  exact hq (hInverse ▸ hReverse)

/-- A total helper used only on the actual open intrinsic interior. -/
def actualInteriorRetraction (q0 : SurfaceInterior S) (q : S) : SurfaceInterior S := by
  classical
  exact if h : q ∈ boundaryModel.interior S then ⟨q,h⟩ else q0

@[simp] theorem actualInteriorRetraction_interior (q0 q : SurfaceInterior S) :
    actualInteriorRetraction q0 (q : S) = q := by
  classical
  simp [actualInteriorRetraction,q.property]

 theorem actualInteriorRetraction_contMDiffAt (q0 : SurfaceInterior S) (q : S)
    (hq : q ∈ boundaryModel.interior S) :
    ContMDiffAt boundaryModel ordinaryModel ∞ (actualInteriorRetraction q0) q := by
  classical
  apply (interior_lift_contMDiffAt_iff_original boundaryModel (actualInteriorRetraction q0) q).mpr
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [(boundaryModel.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hq] with z hz
  simp [actualInteriorRetraction,hz]

/-- The SAME complete physical step, extended by literal identity on the
original boundary. This is determined by actual interior trajectories. -/
def actualOriginalStep (W : SpatialSection (S := S)) (a b : ℝ) (q : S) : S := by
  classical
  exact if h : q ∈ boundaryModel.interior S then (step W a b ⟨q,h⟩ : S) else q

@[simp] theorem actualOriginalStep_interior (W : SpatialSection (S := S)) (a b : ℝ)
    (q : SurfaceInterior S) : actualOriginalStep W a b (q : S) = (step W a b q : S) := by
  classical
  simp [actualOriginalStep,q.property]

 theorem actualOriginalStep_off_support (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) (q : S)
    (hq : q ∉ (Subtype.val : SurfaceInterior S → S) '' K) : actualOriginalStep W a b q = q := by
  classical
  by_cases hi : q ∈ boundaryModel.interior S
  · let qI : SurfaceInterior S := ⟨q,hi⟩
    have hqK : qI ∉ K := fun hk => hq ⟨qI,hk,rfl⟩
    change actualOriginalStep W a b (qI : S) = _
    rw [actualOriginalStep_interior]
    exact congrArg (Subtype.val : SurfaceInterior S → S) (actualStep_eq_self_off_support W hW K hK hZero a b qI hqK)
  · simp [actualOriginalStep,hi]

/-- Joint smoothness holds also on the ORIGINAL boundary: the actual fixed
support is compact inside the intrinsic interior, so its complement has identity germs. -/
theorem actualOriginalTimeStep_contMDiff (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a : ℝ) :
    ContMDiff ((𝓘(ℝ)).prod boundaryModel) boundaryModel ∞
      (fun z : ℝ × S => actualOriginalStep W a z.1 z.2) := by
  classical
  intro z
  by_cases hi : z.2 ∈ boundaryModel.interior S
  · let q0 : SurfaceInterior S := ⟨z.2,hi⟩
    let R : ℝ × S → ℝ × SurfaceInterior S := fun w => (w.1,actualInteriorRetraction q0 w.2)
    have hR : ContMDiffAt ((𝓘(ℝ)).prod boundaryModel) augModel ∞ R z :=
      contMDiffAt_fst.prodMk ((actualInteriorRetraction_contMDiffAt q0 z.2 hi).comp z contMDiffAt_snd)
    have hStep : ContMDiffAt ((𝓘(ℝ)).prod boundaryModel) boundaryModel ∞
        (fun w : ℝ × S => (step W a w.1 (actualInteriorRetraction q0 w.2) : S)) z :=
      interior_inclusion_contMDiff.contMDiffAt.comp z
        ((actualTimeStep_contMDiff W hW K hK hZero a (R z)).comp z hR)
    apply hStep.congr_of_eventuallyEq
    have hN : ∀ᶠ w : ℝ × S in 𝓝 z, w.2 ∈ boundaryModel.interior S :=
      continuous_snd.continuousAt.eventually
        ((boundaryModel.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hi)
    filter_upwards [hN] with w hw
    simp [actualOriginalStep,actualInteriorRetraction,hw]
  · have hClosed : IsClosed ((Subtype.val : SurfaceInterior S → S) '' K) :=
      (hK.image continuous_subtype_val).isClosed
    have hOff : z.2 ∉ (Subtype.val : SurfaceInterior S → S) '' K := by
      rintro ⟨q,hq,hqEq⟩
      exact hi (hqEq ▸ q.property)
    have hN : ∀ᶠ w : ℝ × S in 𝓝 z, w.2 ∉ (Subtype.val : SurfaceInterior S → S) '' K :=
      continuous_snd.continuousAt.eventually (hClosed.isOpen_compl.mem_nhds hOff)
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [hN] with w hw
    exact actualOriginalStep_off_support W hW K hK hZero a w.1 w.2 hw

 theorem actualOriginalStep_contMDiff (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) :
    ContMDiff boundaryModel boundaryModel ∞ (actualOriginalStep W a b) := by
  intro q
  have hInsert : ContMDiffAt boundaryModel ((𝓘(ℝ)).prod boundaryModel) ∞
      (fun x : S => (b,x)) q := contMDiffAt_const.prodMk contMDiffAt_id
  exact (actualOriginalTimeStep_contMDiff W hW K hK hZero a (b,q)).comp q hInsert

 theorem actualOriginalStep_inverse (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) (q : S) :
    actualOriginalStep W b a (actualOriginalStep W a b q) = q := by
  classical
  by_cases hi : q ∈ boundaryModel.interior S
  · let qI : SurfaceInterior S := ⟨q,hi⟩
    change actualOriginalStep W b a (actualOriginalStep W a b (qI : S)) = _
    rw [actualOriginalStep_interior,actualOriginalStep_interior]
    exact congrArg (Subtype.val : SurfaceInterior S → S)
      ((stepDiffeomorph W hW K hK hZero a b).left_inv qI)
  · simp [actualOriginalStep,hi]

/-- The whole ORIGINAL native diffeomorphism is the actual trajectory and its
actual reversed-clock inverse. No desired diffeomorphism is a field. -/
def actualOriginalStepDiffeomorph (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a b : ℝ) :
    Diffeomorph boundaryModel boundaryModel S S ∞ where
  toFun := actualOriginalStep W a b
  invFun := actualOriginalStep W b a
  left_inv := actualOriginalStep_inverse W hW K hK hZero a b
  right_inv := actualOriginalStep_inverse W hW K hK hZero b a
  contMDiff_toFun := actualOriginalStep_contMDiff W hW K hK hZero a b
  contMDiff_invFun := actualOriginalStep_contMDiff W hW K hK hZero b a

/-- The actual whole ORIGINAL step starts at identity at every original point. -/
theorem actualOriginalStep_self (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0) (a : ℝ) (q : S) :
    actualOriginalStep W a a q = q := by
  classical
  by_cases hi : q ∈ boundaryModel.interior S
  · let qI : SurfaceInterior S := ⟨q,hi⟩
    change actualOriginalStep W a a (qI : S) = _
    rw [actualOriginalStep_interior]
    exact congrArg (Subtype.val : SurfaceInterior S → S)
      ((compact_spatial_support_augmented_flow W hW K hK hZero).2.2.2.2.2.2.2.2 a qI)
  · simp [actualOriginalStep,hi]

@[simp] theorem nativeIdentity_coordinates (c e : OpenPartialHomeomorph S HalfPlane) :
    nativeMapCoordinates (id : S → S) c e =
      (boundaryModel.extendCoordChange c e : Plane → Plane) := by
  funext y
  rfl

@[simp] theorem nativeIdentity_coordinate_domain (c e : OpenPartialHomeomorph S HalfPlane) :
    nativeMapCoordinateDomain (id : S → S) c e =
      (boundaryModel.extendCoordChange c e).source := by
  ext y
  simp [nativeMapCoordinateDomain,ModelWithCorners.extendCoordChange,
    PartialEquiv.trans_source,OpenPartialHomeomorph.extend_source]

/-- Positivity at one actual original oriented source/target chart pair forces
positivity at every other pair covering the SAME physical point. -/
theorem nativeMap_positive_pair_change (F : S → S)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F) (o : OrientedAtlas S)
    (c c' e e' : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ o.charts) (hc' : c' ∈ o.charts) (he : e ∈ o.charts) (he' : e' ∈ o.charts)
    (q : S) (hq : q ∈ c.source) (hq' : q ∈ c'.source)
    (hFq : F q ∈ e.source) (hFq' : F q ∈ e'.source)
    (hpos : 0 < LinearMap.det (nativeCoordinateDerivative F c e (c.extend boundaryModel q)).toLinearMap) :
    0 < LinearMap.det (nativeCoordinateDerivative F c' e' (c'.extend boundaryModel q)).toLinearMap := by
  let V := F ⁻¹' (e.source ∩ e'.source)
  have hV : IsOpen V := (e.open_source.inter e'.open_source).preimage hF.continuous
  let b := c'.restrOpen V hV
  have hb : b ∈ IsManifold.maximalAtlas boundaryModel ∞ S :=
    nativeRestrictChart_maximal c' (o.smooth hc') V hV
  have hqb : q ∈ b.source := ⟨hq',hFq,hFq'⟩
  have hWithin : b.source ⊆ F ⁻¹' e.source := fun x hx => hx.2.1
  have hy : b.extend boundaryModel q ∈ (boundaryModel.extendCoordChange b c).source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨q,⟨hqb,hq⟩,rfl⟩
  have hyId : b.extend boundaryModel q ∈ nativeMapCoordinateDomain (id : S → S) b c := by
    simpa only [nativeIdentity_coordinate_domain] using hy
  have hTransition : transitionDerivative b c (b.extend boundaryModel q) =
      transitionDerivative c' c (b.extend boundaryModel q) := by
    simpa only [nativeIdentity_coordinates,nativeIdentity_coordinate_domain,transitionDerivative,b] using
      nativeRestrictChart_coordinate_derivative (id : S → S) contMDiff_id c' c
        (o.smooth hc') (o.smooth hc) V hV _ hyId
  have hyOrig : b.extend boundaryModel q ∈ (boundaryModel.extendCoordChange c' c).source := by
    have hDom := nativeRestrictChart_coordinate_domain_subset (id : S → S) c' c V hV hyId
    simpa only [nativeIdentity_coordinate_domain] using hDom
  have hTransitionPositive : 0 < LinearMap.det (transitionDerivative b c (b.extend boundaryModel q)).toLinearMap := by
    rw [hTransition]
    exact o.positive c' hc' c hc _ hyOrig
  have hImage : (boundaryModel.extendCoordChange b c) (b.extend boundaryModel q) =
      c.extend boundaryModel q := by
    change (c.extend boundaryModel) ((b.extend boundaryModel).symm (b.extend boundaryModel q)) = _
    rw [b.extend_left_inv hqb]
  have hpB : 0 < LinearMap.det (nativeCoordinateDerivative F b e (b.extend boundaryModel q)).toLinearMap := by
    rw [nativeCoordinateDerivative_prechart F hF b c e hb (o.smooth hc) (o.smooth he) hWithin _ hy,hImage]
    change 0 < LinearMap.det ((nativeCoordinateDerivative F c e (c.extend boundaryModel q)).toLinearMap.comp
      (transitionDerivative b c (b.extend boundaryModel q)).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos hpos hTransitionPositive
  have hyB : b.extend boundaryModel q ∈ nativeMapCoordinateDomain F b e' := by
    refine ⟨(b.extend boundaryModel).map_source (by simpa using hqb),?_⟩
    change F ((b.extend boundaryModel).symm (b.extend boundaryModel q)) ∈ e'.source
    rw [b.extend_left_inv hqb]
    exact hFq'
  have hyTarget : e.extend boundaryModel (F q) ∈ (boundaryModel.extendCoordChange e e').source := by
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨F q,⟨hFq,hFq'⟩,rfl⟩
  have hBImage : nativeMapCoordinates F b e (b.extend boundaryModel q) = e.extend boundaryModel (F q) := by
    change (e.extend boundaryModel) (F ((b.extend boundaryModel).symm (b.extend boundaryModel q))) = _
    rw [b.extend_left_inv hqb]
  have hpB' : 0 < LinearMap.det (nativeCoordinateDerivative F b e' (b.extend boundaryModel q)).toLinearMap := by
    rw [nativeCoordinateDerivative_postchart F hF b e e' hb (o.smooth he) (o.smooth he') hWithin _ hyB,hBImage]
    change 0 < LinearMap.det ((transitionDerivative e e' (e.extend boundaryModel (F q))).toLinearMap.comp
      (nativeCoordinateDerivative F b e (b.extend boundaryModel q)).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (o.positive e he e' he' _ hyTarget) hpB
  unfold nativeCoordinateDerivative at hpB'
  rw [nativeRestrictChart_coordinate_derivative F hF c' e' (o.smooth hc') (o.smooth he') V hV _ hyB] at hpB'
  exact hpB'

/-- Pointwise orientation positivity is independent of the actual covering pair. -/
def NativePositiveAt (o : OrientedAtlas S) (F : S → S) (q : S) : Prop :=
  ∃ c ∈ o.charts, ∃ e ∈ o.charts, q ∈ c.source ∧ F q ∈ e.source ∧
    0 < LinearMap.det (nativeCoordinateDerivative F c e (c.extend boundaryModel q)).toLinearMap

 theorem positiveNativeMap_iff_positiveAt (o : OrientedAtlas S) (F : S → S)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F) :
    PositiveNativeMap o o F ↔ ∀ q, NativePositiveAt o F q := by
  constructor
  · intro h q
    obtain ⟨c,hc,hqc⟩ := o.covers q
    obtain ⟨e,he,hqe⟩ := o.covers (F q)
    refine ⟨c,hc,e,he,hqc,hqe,h c hc e he _ ?_⟩
    refine ⟨(c.extend boundaryModel).map_source (by simpa using hqc),?_⟩
    change F ((c.extend boundaryModel).symm (c.extend boundaryModel q)) ∈ e.source
    rw [c.extend_left_inv hqc]
    exact hqe
  · intro h c hc e he y hy
    let q := (c.extend boundaryModel).symm y
    have hqc : q ∈ c.source := by
      simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hy.1
    obtain ⟨c0,hc0,e0,he0,hqc0,hqe0,hpos0⟩ := h q
    have hp := nativeMap_positive_pair_change F hF o c0 c e0 e hc0 hc he0 he q
      hqc0 hqc hqe0 hy.2 hpos0
    simpa only [q,PartialEquiv.right_inv _ hy.1] using hp


/-- The actual product chart for clock and original native space. -/
abbrev nativeTimeChart (c : OpenPartialHomeomorph S HalfPlane) :=
  (OpenPartialHomeomorph.refl ℝ).prod c

abbrev nativeTimeModel := (𝓘(ℝ)).prod boundaryModel

 theorem nativeTimeChart_maximal (c : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    nativeTimeChart c ∈ IsManifold.maximalAtlas nativeTimeModel ∞ (ℝ × S) := by
  apply IsManifold.mem_maximalAtlas_prod _ hc
  simpa only [chartAt_self_eq] using
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ)) (n := ∞) (0 : ℝ))

/-- These are the actual extended product coordinates, not a supplied derivative. -/
def nativeTimeCoordinates (γ : ℝ × S → S) (c e : OpenPartialHomeomorph S HalfPlane) :
    ℝ × Plane → Plane :=
  (e.extend boundaryModel) ∘ γ ∘ ((nativeTimeChart c).extend nativeTimeModel).symm

def nativeTimeCoordinateDomain (γ : ℝ × S → S) (c e : OpenPartialHomeomorph S HalfPlane) :
    Set (ℝ × Plane) :=
  ((nativeTimeChart c).extend nativeTimeModel).target ∩
    ((nativeTimeChart c).extend nativeTimeModel).symm ⁻¹' (γ ⁻¹' e.source)

 theorem nativeTimeCoordinates_apply (γ : ℝ × S → S)
    (c e : OpenPartialHomeomorph S HalfPlane) (p : ℝ × Plane) :
    nativeTimeCoordinates γ c e p = e.extend boundaryModel (γ (p.1,(c.extend boundaryModel).symm p.2)) := rfl

 theorem nativeTimeCoordinateDomain_mem (γ : ℝ × S → S)
    (c e : OpenPartialHomeomorph S HalfPlane) (p : ℝ × Plane) :
    p ∈ nativeTimeCoordinateDomain γ c e ↔
      p.2 ∈ (c.extend boundaryModel).target ∧ γ (p.1,(c.extend boundaryModel).symm p.2) ∈ e.source := by
  simp [nativeTimeCoordinateDomain,nativeTimeChart,OpenPartialHomeomorph.extend_prod,
    PartialEquiv.prod_target,PartialEquiv.prod_coe_symm,OpenPartialHomeomorph.extend_target]

 theorem nativeTimeCoordinateDomain_uniqueDiffOn (γ : ℝ × S → S) (hγ : Continuous γ)
    (c e : OpenPartialHomeomorph S HalfPlane) :
    UniqueDiffOn ℝ (nativeTimeCoordinateDomain γ c e) := by
  let b := nativeTimeChart c
  let V := γ ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage hγ
  have hTarget : (b.restrOpen V hV).target = b.target ∩ b.symm ⁻¹' V := rfl
  have hDomain : nativeTimeCoordinateDomain γ c e =
      ((b.restrOpen V hV).extend nativeTimeModel).target := by
    ext p
    simp [nativeTimeCoordinateDomain,b,OpenPartialHomeomorph.extend_target,
      OpenPartialHomeomorph.extend_coe_symm,hTarget,V,and_assoc,and_left_comm,and_comm]
  rw [hDomain,OpenPartialHomeomorph.extend_target]
  exact nativeTimeModel.uniqueDiffOn_preimage (b.restrOpen V hV).open_target

 theorem nativeTimeCoordinates_contDiffOn (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ)
    (c e : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContDiffOn ℝ ∞ (nativeTimeCoordinates γ c e) (nativeTimeCoordinateDomain γ c e) := by
  have hInv : ContMDiffOn (𝓘(ℝ,ℝ × Plane)) nativeTimeModel ∞
      ((nativeTimeChart c).extend nativeTimeModel).symm
      ((nativeTimeChart c).extend nativeTimeModel).target := by
    simpa only [OpenPartialHomeomorph.extend_target'] using
      contMDiffOn_extend_symm (nativeTimeChart_maximal c hc)
  apply contMDiffOn_iff_contDiffOn.mp
  exact (e.contMDiffOn_extend he).comp
    (hγ.comp_contMDiffOn (hInv.mono inter_subset_left)) (fun p hp => hp.2)

/-- Restricting the actual joint differential to the spatial tangent direction
is exactly the within-domain derivative of the actual fixed-time map. -/
theorem nativeTimeCoordinateDerivative_slice (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ)
    (c e : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (t : ℝ) (y : Plane)
    (hy : y ∈ nativeMapCoordinateDomain (fun x => γ (t,x)) c e) :
    nativeCoordinateDerivative (fun x => γ (t,x)) c e y =
      (fderivWithin ℝ (nativeTimeCoordinates γ c e) (nativeTimeCoordinateDomain γ c e) (t,y)).comp
        (ContinuousLinearMap.inr ℝ ℝ Plane) := by
  have hMaps : MapsTo (fun z : Plane => (t,z))
      (nativeMapCoordinateDomain (fun x => γ (t,x)) c e) (nativeTimeCoordinateDomain γ c e) := by
    intro z hz
    exact (nativeTimeCoordinateDomain_mem γ c e (t,z)).mpr hz
  have hSlice : ContMDiff boundaryModel boundaryModel ∞ (fun x => γ (t,x)) := by
    intro x
    have hi : ContMDiffAt boundaryModel nativeTimeModel ∞ (fun z : S => (t,z)) x :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact (hγ (t,x)).comp x hi
  have hUnique := nativeMapCoordinateDomain_uniqueDiffOn _ hSlice.continuous c e y hy
  have hD := (nativeTimeCoordinates_contDiffOn γ hγ c e hc he).differentiableOn (by simp)
    (t,y) (hMaps hy)
  have hEq : nativeMapCoordinates (fun x => γ (t,x)) c e =
      (nativeTimeCoordinates γ c e) ∘ (fun z : Plane => (t,z)) := by
    funext z
    rfl
  unfold nativeCoordinateDerivative
  rw [hEq,fderivWithin_comp y hD (hasFDerivAt_prodMk_right t y).differentiableAt.differentiableWithinAt
    hMaps hUnique]
  rw [(hasFDerivAt_prodMk_right t y).hasFDerivWithinAt.fderivWithin hUnique]

/-- The actual spatial determinant of the joint native coordinate derivative is
continuous on its whole exact product overlap, including original boundary. -/
theorem nativeTimeSpatialDet_continuousOn (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ)
    (c e : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) :
    ContinuousOn (fun p => LinearMap.det
      ((fderivWithin ℝ (nativeTimeCoordinates γ c e) (nativeTimeCoordinateDomain γ c e) p).comp
        (ContinuousLinearMap.inr ℝ ℝ Plane)).toLinearMap) (nativeTimeCoordinateDomain γ c e) := by
  apply planeDet_continuous.comp_continuousOn
  exact ((nativeTimeCoordinates_contDiffOn γ hγ c e hc he).continuousOn_fderivWithin
    (nativeTimeCoordinateDomain_uniqueDiffOn γ hγ.continuous c e) (by simp)).clm_comp continuousOn_const

/-- At a fixed physical point the actual coordinate determinant varies
continuously with time while its fixed target chart covers the trajectory. -/
theorem nativeTimeSpatialDet_continuousAt (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ)
    (c e : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (q : S) (hqc : q ∈ c.source) (t : ℝ) (hqt : γ (t,q) ∈ e.source) :
    ContinuousAt (fun s => LinearMap.det
      ((fderivWithin ℝ (nativeTimeCoordinates γ c e) (nativeTimeCoordinateDomain γ c e)
        (s,c.extend boundaryModel q)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)).toLinearMap) t := by
  let V := {s : ℝ | γ (s,q) ∈ e.source}
  have hPath : Continuous (fun s : ℝ => γ (s,q)) :=
    hγ.continuous.comp (continuous_id.prodMk continuous_const)
  have hV : IsOpen V := e.open_source.preimage hPath
  have hMaps : MapsTo (fun s : ℝ => (s,c.extend boundaryModel q)) V (nativeTimeCoordinateDomain γ c e) := by
    intro s hs
    apply (nativeTimeCoordinateDomain_mem γ c e _).mpr
    refine ⟨(c.extend boundaryModel).map_source (by simpa using hqc),?_⟩
    rw [c.extend_left_inv hqc]
    exact hs
  exact ((nativeTimeSpatialDet_continuousOn γ hγ c e hc he).comp
    (continuous_id.prodMk continuous_const).continuousOn hMaps).continuousAt (hV.mem_nhds hqt)

 theorem nativeTimeSlice_contMDiff (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ) (t : ℝ) :
    ContMDiff boundaryModel boundaryModel ∞ (fun x => γ (t,x)) := by
  intro x
  have hi : ContMDiffAt boundaryModel nativeTimeModel ∞ (fun z : S => (t,z)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact (hγ (t,x)).comp x hi

/-- The actual slice determinant is locally continuous, with its changing exact
native overlap domain. Only a genuine fixed covering chart pair is used. -/
theorem nativeTimeSliceDet_continuousAt (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ)
    (c e : OpenPartialHomeomorph S HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (q : S) (hqc : q ∈ c.source) (t : ℝ) (hqt : γ (t,q) ∈ e.source) :
    ContinuousAt (fun s => LinearMap.det
      (nativeCoordinateDerivative (fun x => γ (s,x)) c e (c.extend boundaryModel q)).toLinearMap) t := by
  apply (nativeTimeSpatialDet_continuousAt γ hγ c e hc he q hqc t hqt).congr
  have hPath : Continuous (fun s : ℝ => γ (s,q)) :=
    hγ.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [(e.open_source.preimage hPath).mem_nhds hqt] with s hs
  have hy : c.extend boundaryModel q ∈ nativeMapCoordinateDomain (fun x => γ (s,x)) c e := by
    refine ⟨(c.extend boundaryModel).map_source (by simpa using hqc),?_⟩
    change γ (s,(c.extend boundaryModel).symm (c.extend boundaryModel q)) ∈ e.source
    rw [c.extend_left_inv hqc]
    exact hs
  rw [nativeTimeCoordinateDerivative_slice γ hγ c e hc he s _ hy]

/-- An actual smooth identity-start isotopy whose every actual slice has full
native rank preserves the ORIGINAL oriented atlas on the entire surface. -/
theorem nativeIdentityStartIsotopy_positive (γ : ℝ × S → S)
    (hγ : ContMDiff nativeTimeModel boundaryModel ∞ γ)
    (hRank : ∀ t q, Injective (mfderiv boundaryModel boundaryModel (fun x => γ (t,x)) q))
    (o : OrientedAtlas S) (a : ℝ) (hStart : ∀ q, γ (a,q) = q) (b : ℝ) :
    PositiveNativeMap o o (fun q => γ (b,q)) := by
  have hSlice := nativeTimeSlice_contMDiff γ hγ
  rw [positiveNativeMap_iff_positiveAt o _ (hSlice b)]
  intro q
  let P : Set ℝ := {t | NativePositiveAt o (fun x => γ (t,x)) q}
  have hOpen : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨c,hc,e,he,hqc,hqt,hpos⟩ := ht
    let D : ℝ → ℝ := fun s => LinearMap.det
      (nativeCoordinateDerivative (fun x => γ (s,x)) c e (c.extend boundaryModel q)).toLinearMap
    have hD : ContinuousAt D t :=
      nativeTimeSliceDet_continuousAt γ hγ c e (o.smooth hc) (o.smooth he) q hqc t hqt
    have hPath : Continuous (fun s : ℝ => γ (s,q)) :=
      hγ.continuous.comp (continuous_id.prodMk continuous_const)
    have hTarget : {s : ℝ | γ (s,q) ∈ e.source} ∈ 𝓝 t :=
      (e.open_source.preimage hPath).mem_nhds hqt
    have hPositive : {s : ℝ | 0 < D s} ∈ 𝓝 t :=
      hD.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
    apply mem_of_superset (inter_mem hTarget hPositive)
    intro s hs
    exact ⟨c,hc,e,he,hqc,hs.1,hs.2⟩
  have hOpenNeg : IsOpen Pᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨c,hc,hqc⟩ := o.covers q
    obtain ⟨e,he,hqt⟩ := o.covers (γ (t,q))
    let D : ℝ → ℝ := fun s => LinearMap.det
      (nativeCoordinateDerivative (fun x => γ (s,x)) c e (c.extend boundaryModel q)).toLinearMap
    have hy : c.extend boundaryModel q ∈ nativeMapCoordinateDomain (fun x => γ (t,x)) c e := by
      refine ⟨(c.extend boundaryModel).map_source (by simpa using hqc),?_⟩
      change γ (t,(c.extend boundaryModel).symm (c.extend boundaryModel q)) ∈ e.source
      rw [c.extend_left_inv hqc]
      exact hqt
    have hNe : D t ≠ 0 := nativeMapCoordinates_det_ne_zero _ (hSlice t) (hRank t)
      c e (o.smooth hc) (o.smooth he) _ hy
    have hNotPos : ¬0 < D t := by
      intro hp
      exact ht ⟨c,hc,e,he,hqc,hqt,hp⟩
    have hNeg : D t < 0 := lt_of_le_of_ne (le_of_not_gt hNotPos) hNe
    have hD : ContinuousAt D t :=
      nativeTimeSliceDet_continuousAt γ hγ c e (o.smooth hc) (o.smooth he) q hqc t hqt
    have hPath : Continuous (fun s : ℝ => γ (s,q)) :=
      hγ.continuous.comp (continuous_id.prodMk continuous_const)
    have hTarget : {s : ℝ | γ (s,q) ∈ e.source} ∈ 𝓝 t :=
      (e.open_source.preimage hPath).mem_nhds hqt
    have hNegative : {s : ℝ | D s < 0} ∈ 𝓝 t :=
      hD.preimage_mem_nhds (isOpen_Iio.mem_nhds hNeg)
    apply mem_of_superset (inter_mem hTarget hNegative)
    intro s hs hPs
    obtain ⟨c0,hc0,e0,he0,hqc0,hqs0,hpos0⟩ := hPs
    have hPos : 0 < D s := nativeMap_positive_pair_change _ (hSlice s) o c0 c e0 e
      hc0 hc he0 he q hqc0 hqc hqs0 hs.1 hpos0
    exact (not_lt_of_ge (le_of_lt hs.2)) hPos
  have hInitial : a ∈ P := by
    obtain ⟨c,hc,hqc⟩ := o.covers q
    have hFun : (fun x => γ (a,x)) = id := funext hStart
    refine ⟨c,hc,c,hc,hqc,?_,?_⟩
    · change γ (a,q) ∈ c.source
      rw [hStart q]
      exact hqc
    · rw [hFun]
      change 0 < LinearMap.det (fderivWithin ℝ (nativeMapCoordinates (id : S → S) c c)
        (nativeMapCoordinateDomain (id : S → S) c c) (c.extend boundaryModel q)).toLinearMap
      rw [nativeIdentity_coordinates,nativeIdentity_coordinate_domain]
      apply o.positive c hc c hc
      rw [← OpenPartialHomeomorph.extend_image_source_inter]
      exact ⟨q,⟨hqc,hqc⟩,rfl⟩
  have hAll : P = univ := (show IsClopen P from ⟨isOpen_compl_iff.mp hOpenNeg,hOpen⟩).eq_univ ⟨a,hInitial⟩
  have hb : b ∈ P := by rw [hAll]; trivial
  exact hb

/-- The SAME compactly supported trajectory, extended by actual original-boundary
identity, is positive for the supplied ORIGINAL atlas at every two clocks. -/
theorem actualOriginalStep_positive (W : SpatialSection (S := S))
    (hW : ContMDiff augModel augModel.tangent ∞
      (fun z => (⟨z,clockField W z⟩ : TangentBundle augModel (ℝ × SurfaceInterior S))))
    (K : Set (SurfaceInterior S)) (hK : IsCompact K)
    (hZero : ∀ t : ℝ, ∀ q ∉ K, W (t,q) = 0)
    (o : OrientedAtlas S) (a b : ℝ) :
    PositiveNativeMap o o (actualOriginalStep W a b) := by
  apply nativeIdentityStartIsotopy_positive (fun p : ℝ × S => actualOriginalStep W a p.1 p.2)
    (actualOriginalTimeStep_contMDiff W hW K hK hZero a) _ o a
    (actualOriginalStep_self W hW K hK hZero a) b
  intro t q
  exact ((actualOriginalStepDiffeomorph W hW K hK hZero a t).isInvertible_mfderiv (x := q) (by simp)).injective

section NativePositiveComposition
variable {X : Type*} {Y : Type*} {Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y] [ChartedSpace HalfPlane Z]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] [IsManifold boundaryModel ∞ Z]

/-- The actual native coordinate chain rule at any genuine three-chart overlap.
The source restriction is internal to the proof and changes no derivative. -/
theorem nativeCoordinateDerivative_comp_at (F : X → Y) (G : Y → Z)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hG : ContMDiff boundaryModel boundaryModel ∞ G)
    (c : OpenPartialHomeomorph X HalfPlane) (d : OpenPartialHomeomorph Y HalfPlane)
    (e : OpenPartialHomeomorph Z HalfPlane)
    (hc : c ∈ IsManifold.maximalAtlas boundaryModel ∞ X)
    (hd : d ∈ IsManifold.maximalAtlas boundaryModel ∞ Y)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ Z)
    (y : Plane) (hy : y ∈ nativeMapCoordinateDomain F c d)
    (hTarget : G (F ((c.extend boundaryModel).symm y)) ∈ e.source) :
    nativeCoordinateDerivative (G ∘ F) c e y =
      (nativeCoordinateDerivative G d e (nativeMapCoordinates F c d y)).comp
        (nativeCoordinateDerivative F c d y) := by
  let q := (c.extend boundaryModel).symm y
  have hqc : q ∈ c.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (c.extend boundaryModel).map_target hy.1
  let V := (G ∘ F) ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage (hG.continuous.comp hF.continuous)
  let b := c.restrOpen V hV
  have hb := nativeRestrictChart_maximal c hc V hV
  have hqb : q ∈ b.source := ⟨hqc,hTarget⟩
  have hby : b.extend boundaryModel q = y := by
    change (c.extend boundaryModel) ((c.extend boundaryModel).symm y) = y
    exact PartialEquiv.right_inv _ hy.1
  have hyb : y ∈ nativeMapCoordinateDomain F b d := by
    refine ⟨?_,hy.2⟩
    rw [← hby]
    exact (b.extend boundaryModel).map_source (by simpa using hqb)
  have hybGF : y ∈ nativeMapCoordinateDomain (G ∘ F) b e := ⟨hyb.1,hTarget⟩
  have hWithin : b.source ⊆ (G ∘ F) ⁻¹' e.source := fun x hx => hx.2
  have hChain := compatibleNativeCoordinateDerivative (G ∘ F) G F (hG.comp hF) hG hF
    (fun x => rfl) b d e hb hd he hWithin y hyb
  have hDG := nativeRestrictChart_coordinate_derivative (G ∘ F) (hG.comp hF) c e hc he V hV y hybGF
  have hDF := nativeRestrictChart_coordinate_derivative F hF c d hc hd V hV y hyb
  unfold nativeCoordinateDerivative at hChain ⊢
  rw [hDG,hDF] at hChain
  exact hChain

 theorem positiveNativeMap_comp (F : X → Y) (G : Y → Z)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hG : ContMDiff boundaryModel boundaryModel ∞ G)
    (oX : OrientedAtlas X) (oY : OrientedAtlas Y) (oZ : OrientedAtlas Z)
    (hpF : PositiveNativeMap oX oY F) (hpG : PositiveNativeMap oY oZ G) :
    PositiveNativeMap oX oZ (G ∘ F) := by
  intro c hc e he y hy
  obtain ⟨d,hd,hqd⟩ := oY.covers (F ((c.extend boundaryModel).symm y))
  have hyF : y ∈ nativeMapCoordinateDomain F c d := ⟨hy.1,hqd⟩
  have hyG : nativeMapCoordinates F c d y ∈ nativeMapCoordinateDomain G d e := by
    refine ⟨(d.extend boundaryModel).map_source (by simpa using hqd),?_⟩
    change G ((d.extend boundaryModel).symm (d.extend boundaryModel (F ((c.extend boundaryModel).symm y)))) ∈ e.source
    rw [d.extend_left_inv hqd]
    exact hy.2
  change 0 < LinearMap.det (nativeCoordinateDerivative (G ∘ F) c e y).toLinearMap
  rw [nativeCoordinateDerivative_comp_at F G hF hG c d e (oX.smooth hc) (oY.smooth hd) (oZ.smooth he) y hyF hy.2]
  change 0 < LinearMap.det ((nativeCoordinateDerivative G d e (nativeMapCoordinates F c d y)).toLinearMap.comp
    (nativeCoordinateDerivative F c d y).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (hpG d hd e he _ hyG) (hpF c hc d hd y hyF)

/-- Positivity of actual coevaluations compares existing orientations. No target
orientation is transported afresh and no desired selector is supplied. -/
theorem compatibleNativeCoevaluations_positive (jX : X → Z) (jY : Y → Z) (F : X → Y)
    (hX : ContMDiff boundaryModel boundaryModel ∞ jX)
    (hY : ContMDiff boundaryModel boundaryModel ∞ jY)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (oX : OrientedAtlas X) (oY : OrientedAtlas Y) (oZ : OrientedAtlas Z)
    (hpX : PositiveNativeMap oX oZ jX) (hpY : PositiveNativeMap oY oZ jY)
    (hIdentity : ∀ x, jY (F x) = jX x) : PositiveNativeMap oX oY F := by
  intro c hc d hd y hy
  obtain ⟨e,he,hqe⟩ := oZ.covers (jX ((c.extend boundaryModel).symm y))
  have hTarget : jY (F ((c.extend boundaryModel).symm y)) ∈ e.source := by rw [hIdentity]; exact hqe
  have hFun : jY ∘ F = jX := funext hIdentity
  have hChain := nativeCoordinateDerivative_comp_at F jY hF hY c d e
    (oX.smooth hc) (oY.smooth hd) (oZ.smooth he) y hy hTarget
  rw [hFun] at hChain
  have hyX : y ∈ nativeMapCoordinateDomain jX c e := ⟨hy.1,hqe⟩
  have hyY : nativeMapCoordinates F c d y ∈ nativeMapCoordinateDomain jY d e := by
    refine ⟨(d.extend boundaryModel).map_source (by simpa using hy.2),?_⟩
    change jY ((d.extend boundaryModel).symm (d.extend boundaryModel (F ((c.extend boundaryModel).symm y)))) ∈ e.source
    rw [d.extend_left_inv hy.2]
    exact hTarget
  have hPos := hpX c hc e he y hyX
  change 0 < LinearMap.det (nativeCoordinateDerivative jX c e y).toLinearMap at hPos
  rw [hChain] at hPos
  change 0 < LinearMap.det ((nativeCoordinateDerivative jY d e (nativeMapCoordinates F c d y)).toLinearMap.comp
    (nativeCoordinateDerivative F c d y).toLinearMap) at hPos
  rw [LinearMap.det_comp] at hPos
  exact (mul_pos_iff_of_pos_left (hpY d hd e he _ hyY)).mp hPos

 theorem positiveNativeMap_id (o : OrientedAtlas X) : PositiveNativeMap o o (id : X → X) := by
  intro c hc e he y hy
  have hDomain : nativeMapCoordinateDomain (id : X → X) c e =
      (boundaryModel.extendCoordChange c e).source := by
    ext z
    simp [nativeMapCoordinateDomain,ModelWithCorners.extendCoordChange,PartialEquiv.trans_source]
  have hCoords : nativeMapCoordinates (id : X → X) c e =
      (boundaryModel.extendCoordChange c e : Plane → Plane) := by funext z; rfl
  rw [hDomain] at hy
  simpa only [hDomain,hCoords,transitionDerivative] using o.positive c hc e he y hy

 theorem positiveNativeMap_diffeomorph_symm (d : Diffeomorph boundaryModel boundaryModel X Y ∞)
    (oX : OrientedAtlas X) (oY : OrientedAtlas Y) (hd : PositiveNativeMap oX oY d) :
    PositiveNativeMap oY oX d.symm := by
  exact compatibleNativeCoevaluations_positive (id : Y → Y) d d.symm contMDiff_id
    d.contMDiff d.symm.contMDiff oY oX oY (positiveNativeMap_id oY) hd (fun q => d.apply_symm_apply q)

end NativePositiveComposition

/-- The endpoint's ORIGINAL physical coevaluation is the SAME actual whole
trajectory, on every point of the actual upper sublevel. -/
theorem CriticalTuple.endpoint_original_coevaluation (A : CriticalTuple f hb p Upper)
    (q : A.upper.Carrier) :
    letI := A.upper.charts
    letI := A.roundedCharts
    (A.endpoint q : S) = actualOriginalStep A.field 0 1 (q : S) := by
  letI := A.upper.charts
  letI := A.roundedCharts
  let qI : SurfaceInterior S := sublevelToInterior f hb A.upper.value A.upper.lt_one q
  change (step A.field 0 1 qI : S) = actualOriginalStep A.field 0 1 (qI : S)
  rw [actualOriginalStep_interior]

/-- The actual native endpoint preserves the EXISTING ORIGINAL-induced upper
and Rounded orientations, using the SAME positive whole original flow. -/
theorem CriticalTuple.endpoint_positive (A : CriticalTuple f hb p Upper) (o : OrientedAtlas S) :
    letI := A.upper.charts
    letI := A.roundedCharts
    PositiveNativeMap (A.upper.orientedAtlas o) (A.roundedOrientedAtlas o) A.endpoint := by
  letI : ChartedSpace HalfPlane A.upper.Carrier := A.upper.charts
  letI : ChartedSpace HalfPlane A.Rounded := A.roundedCharts
  letI : IsManifold boundaryModel ∞ A.upper.Carrier :=
    native_sublevel_isManifold f hb A.upper.value A.upper.lt_one A.upper.regular
  letI : IsManifold boundaryModel ∞ A.Rounded := A.rounded_isManifold
  let hr := roundedScalar f A.modification
  have hbr : ∀ q : S, boundaryModel.IsBoundaryPoint q → hr q = 1 :=
    rounded_boundary f A.modification p A.index A.chart A.epsilon A.radius A.localTimeMap A.modificationProof hb
  have har : f (p : S) - A.epsilon < 1 :=
    (signed_chart_lower_regular f p A.index A.chart A.epsilon A.radius A.signed).1
  have hrr : ∀ q : S, hr q = f (p : S) - A.epsilon → ¬IsCritical hr q :=
    rounded_lower_regular f A.modification p A.index A.chart A.epsilon A.radius A.localTimeMap A.modificationProof
  let jU : A.upper.Carrier → S := Subtype.val
  let jR : A.Rounded → S := Subtype.val
  let T : S → S := actualOriginalStep A.field 0 1
  have hU : ContMDiff boundaryModel boundaryModel ∞ jU :=
    native_sublevel_original_inclusion_contMDiff f hb A.upper.value A.upper.lt_one A.upper.regular
  have hR : ContMDiff boundaryModel boundaryModel ∞ jR :=
    native_sublevel_original_inclusion_contMDiff hr hbr _ har hrr
  have hT : ContMDiff boundaryModel boundaryModel ∞ T :=
    actualOriginalStep_contMDiff A.field A.smoothField A.spatialCompact A.spatialCompact_compact A.zero_off_support 0 1
  have hpT : PositiveNativeMap o o T :=
    actualOriginalStep_positive A.field A.smoothField A.spatialCompact A.spatialCompact_compact A.zero_off_support o 0 1
  have hpU : PositiveNativeMap (A.upper.orientedAtlas o) o jU := A.upper.original_inclusion_positive o
  have hpR : PositiveNativeMap (A.roundedOrientedAtlas o) o jR := A.rounded_original_inclusion_positive o
  have hpTU := @positiveNativeMap_comp A.upper.Carrier S S
    inferInstance inferInstance inferInstance A.upper.charts inferInstance inferInstance
    (native_sublevel_isManifold f hb A.upper.value A.upper.lt_one A.upper.regular) inferInstance inferInstance
    jU T hU hT (A.upper.orientedAtlas o) o o hpU hpT
  have hTU : ContMDiff boundaryModel boundaryModel ∞ (T ∘ jU) := by
    intro q
    exact (hT (jU q)).comp q (hU q)
  exact @compatibleNativeCoevaluations_positive A.upper.Carrier A.Rounded S
    inferInstance inferInstance inferInstance A.upper.charts A.roundedCharts inferInstance
    (native_sublevel_isManifold f hb A.upper.value A.upper.lt_one A.upper.regular) A.rounded_isManifold inferInstance
    (T ∘ jU) jR A.endpoint hTU hR A.endpoint.contMDiff
    (A.upper.orientedAtlas o) (A.roundedOrientedAtlas o) o hpTU hpR
    (A.endpoint_original_coevaluation)

/-- The actual reversed endpoint also preserves those SAME existing orientations. -/
theorem CriticalTuple.endpoint_symm_positive (A : CriticalTuple f hb p Upper) (o : OrientedAtlas S) :
    letI := A.upper.charts
    letI := A.roundedCharts
    PositiveNativeMap (A.roundedOrientedAtlas o) (A.upper.orientedAtlas o) A.endpoint.symm := by
  letI : ChartedSpace HalfPlane A.upper.Carrier := A.upper.charts
  letI : ChartedSpace HalfPlane A.Rounded := A.roundedCharts
  letI : IsManifold boundaryModel ∞ A.upper.Carrier :=
    native_sublevel_isManifold f hb A.upper.value A.upper.lt_one A.upper.regular
  letI : IsManifold boundaryModel ∞ A.Rounded := A.rounded_isManifold
  exact @positiveNativeMap_diffeomorph_symm A.upper.Carrier A.Rounded
    inferInstance inferInstance A.upper.charts A.roundedCharts
    (native_sublevel_isManifold f hb A.upper.value A.upper.lt_one A.upper.regular) A.rounded_isManifold
    A.endpoint (A.upper.orientedAtlas o) (A.roundedOrientedAtlas o) (A.endpoint_positive o)

/-- The actual whole canonical quotient-to-upper endpoint is positive for its
already computed quotient and upper native oriented subatlases. -/
theorem SingleCriticalAssembly.wholeUpperNative_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.quotientCharts
    letI := A.tuple.upper.charts
    PositiveNativeMap (A.quotientOrientedAtlas o) (A.tuple.upper.orientedAtlas o) A.wholeUpperNativeDiffeomorph := by
  letI : ChartedSpace HalfPlane A.PaddedQuotient := A.quotientCharts
  letI : ChartedSpace HalfPlane A.tuple.Rounded := A.tuple.roundedCharts
  letI : ChartedSpace HalfPlane A.tuple.upper.Carrier := A.tuple.upper.charts
  letI : IsManifold boundaryModel ∞ A.PaddedQuotient := A.quotient_isManifold
  letI : IsManifold boundaryModel ∞ A.tuple.Rounded := A.tuple.rounded_isManifold
  letI : IsManifold boundaryModel ∞ A.tuple.upper.Carrier :=
    native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular
  exact @positiveNativeMap_comp A.PaddedQuotient A.tuple.Rounded A.tuple.upper.Carrier
    inferInstance inferInstance inferInstance A.quotientCharts A.tuple.roundedCharts A.tuple.upper.charts
    A.quotient_isManifold A.tuple.rounded_isManifold
    (native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular)
    A.foldNativeDiffeomorph A.tuple.endpoint.symm A.foldNativeDiffeomorph.contMDiff A.tuple.endpoint.symm.contMDiff
    (A.quotientOrientedAtlas o) (A.tuple.roundedOrientedAtlas o) (A.tuple.upper.orientedAtlas o)
    (A.foldNative_positive o) (A.tuple.endpoint_symm_positive o)

 theorem SingleCriticalAssembly.wholeUpperNative_symm_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.quotientCharts
    letI := A.tuple.upper.charts
    PositiveNativeMap (A.tuple.upper.orientedAtlas o) (A.quotientOrientedAtlas o) A.wholeUpperNativeDiffeomorph.symm := by
  letI : ChartedSpace HalfPlane A.PaddedQuotient := A.quotientCharts
  letI : ChartedSpace HalfPlane A.tuple.upper.Carrier := A.tuple.upper.charts
  letI : IsManifold boundaryModel ∞ A.PaddedQuotient := A.quotient_isManifold
  letI : IsManifold boundaryModel ∞ A.tuple.upper.Carrier :=
    native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular
  exact @positiveNativeMap_diffeomorph_symm A.PaddedQuotient A.tuple.upper.Carrier
    inferInstance inferInstance A.quotientCharts A.tuple.upper.charts A.quotient_isManifold
    (native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular)
    A.wholeUpperNativeDiffeomorph (A.quotientOrientedAtlas o) (A.tuple.upper.orientedAtlas o)
    (A.wholeUpperNative_positive o)

/-- Literal collar clock coordinates in the order (OLD inward time, arc y). -/
def trueArcClockAmbient (ε : ℝ) (i : Fin 2) (z : Plane) : Plane :=
  pairPlaneEquiv (σ i * Real.sqrt (ε + ε * z 1 ^ 2 + z 0),Real.sqrt ε * z 1)

 theorem trueArcClockAmbient_zero (ε : ℝ) (i : Fin 2) (y : J) :
    trueArcClockAmbient ε i (pairPlaneEquiv (0,(y : ℝ))) = arcCoord ε i y := by
  simp [trueArcClockAmbient,arcCoord]

/-- Actual physical collar, with no alternate attaching curve. -/
theorem trueArcClockAmbient_physical (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε : ℝ) (i : Fin 2) (z : J × CTime ε) :
    (ψ.symm (trueArcClockAmbient ε i (pairPlaneEquiv ((z.2 : ℝ),(z.1 : ℝ)))) : S) = arcCollar ψ ε i z := by
  simp [trueArcClockAmbient,arcCollar]

 theorem trueArcClockAmbient_derivative (ε : ℝ) (i : Fin 2) (z : Plane)
    (hRad : 0 < ε + ε * z 1 ^ 2 + z 0) :
    ContDiffAt ℝ ∞ (trueArcClockAmbient ε i) z ∧
      fderiv ℝ (trueArcClockAmbient ε i) z =
        pairPlaneEquiv.toContinuousLinearMap.comp
          (((σ i / (2 * Real.sqrt (ε + ε * z 1 ^ 2 + z 0))) •
            ((2 * ε * z 1) • coordinateCovector 1 + coordinateCovector 0)).prod
            (Real.sqrt ε • coordinateCovector 1)) := by
  have h0 : ContDiffAt ℝ ∞ (fun p : Plane => p 0) z := (coordinateCovector 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun p : Plane => p 1) z := (coordinateCovector 1).contDiff.contDiffAt
  have hRC : ContDiffAt ℝ ∞ (fun p : Plane => ε + ε * p 1 ^ 2 + p 0) z :=
    (contDiffAt_const.add (contDiffAt_const.mul (h1.pow 2))).add h0
  have hRootC := (Real.contDiffAt_sqrt hRad.ne').comp z hRC
  have hC : ContDiffAt ℝ ∞ (trueArcClockAmbient ε i) z :=
    pairPlaneEquiv.contDiff.contDiffAt.comp z ((contDiffAt_const.mul hRootC).prodMk (contDiffAt_const.mul h1))
  have hSquare := ((coordinateCovector 1).hasFDerivAt (x := z)).pow 2
  have hR := ((hasFDerivAt_const ε z).add (hSquare.const_mul ε)).add
    ((coordinateCovector 0).hasFDerivAt (x := z))
  have hRoot := (Real.hasDerivAt_sqrt hRad.ne').comp_hasFDerivAt z hR
  have hX := hRoot.const_mul (σ i)
  have hY := ((coordinateCovector 1).hasFDerivAt (x := z)).const_mul (Real.sqrt ε)
  have he := pairPlaneEquiv.hasFDerivAt.comp z (hX.prodMk hY)
  refine ⟨hC,?_⟩
  change fderiv ℝ (fun p : Plane => pairPlaneEquiv
    (σ i * Real.sqrt (ε + ε * p 1 ^ 2 + p 0),Real.sqrt ε * p 1)) z = _
  simpa [Function.comp_def,coordinateCovector,div_eq_mul_inv,smul_smul,mul_assoc,mul_left_comm,mul_comm] using he.fderiv
 theorem trueArcClockAmbient_jacobian (ε : ℝ) (i : Fin 2) (z : Plane)
    (hRad : 0 < ε + ε * z 1 ^ 2 + z 0) :
    planeJacobian (trueArcClockAmbient ε i) z =
      σ i * Real.sqrt ε / (2 * Real.sqrt (ε + ε * z 1 ^ 2 + z 0)) := by
  rw [planeJacobian,(trueArcClockAmbient_derivative ε i z hRad).2]
  simp [planeLinearDet,coordinateCovector,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

 theorem trueArcClockAmbient_zero_jacobian (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : ℝ) :
    planeJacobian (trueArcClockAmbient ε i) (pairPlaneEquiv (0,y)) = σ i / (2 * Real.sqrt (1 + y ^ 2)) := by
  have hPos : 0 < ε + ε * y ^ 2 := by positivity
  have hFactor : ε + ε * y ^ 2 = ε * (1 + y ^ 2) := by ring
  rw [trueArcClockAmbient_jacobian ε i _ (by simpa using hPos)]
  simp only [pair_zero,pair_one,add_zero]
  rw [hFactor,Real.sqrt_mul hε.le]
  field_simp [(Real.sqrt_pos.mpr hε).ne']

 theorem planeLinearDet_eq_det (L : Plane →L[ℝ] Plane) : planeLinearDet L = LinearMap.det L.toLinearMap := by
  have hn : normalVector = pairPlaneEquiv (1,0) := by ext j; fin_cases j <;> simp [normalVector]
  have ht : tangentVector = pairPlaneEquiv (0,1) := by ext j; fin_cases j <;> simp [tangentVector]
  rw [det_eq_coordinate_formula,hn,ht]
  rfl

/-- This actual reflection changes the first (normal) argument to OLD outward,
while retaining the given full-J arc parameter as its second argument. -/
def trueArcOutwardJacobian (F : Plane → Plane) (y : ℝ) : ℝ :=
  planeLinearDet ((fderiv ℝ F (pairPlaneEquiv (0,y))).comp
    signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap)

 theorem trueArcClockAmbient_outward_jacobian (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (y : ℝ) :
    trueArcOutwardJacobian (trueArcClockAmbient ε i) y = -σ i / (2 * Real.sqrt (1 + y ^ 2)) := by
  have hRdet : LinearMap.det signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap = -1 := by
    change LinearMap.det signedCoreReflection.toLinearEquiv.toLinearMap = -1
    exact signedCoreReflection_det
  rw [trueArcOutwardJacobian,planeLinearDet_comp,
    planeLinearDet_eq_det signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap,hRdet]
  change planeJacobian (trueArcClockAmbient ε i) (pairPlaneEquiv (0,y)) * (-1) = _
  rw [trueArcClockAmbient_zero_jacobian ε hε]
  ring

/-- The actual original chart coordinates of the actual collar. -/
def trueArcOriginalCoordinates (e : OpenPartialHomeomorph S HalfPlane)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (i : Fin 2) : Plane → Plane :=
  orientedCoreCoordinates e ψ ∘ trueArcClockAmbient ε i

 theorem trueArcOriginalCoordinates_value (e : OpenPartialHomeomorph S HalfPlane)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (i : Fin 2) (y : J) :
    trueArcOriginalCoordinates e ψ ε i (pairPlaneEquiv (0,(y : ℝ))) =
      e.extend boundaryModel (ψ.symm (arcCoord ε i y) : S) := by
  rw [trueArcOriginalCoordinates,Function.comp_apply,trueArcClockAmbient_zero]
  rfl

/-- Actual derivative through the positive original core, at BOTH closed arc
endpoints as well as every point between them. -/
theorem trueArcOriginalCoordinates_outward_jacobian
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (hWithin : Uψ ψ ⊆ e.source)
    (i : Fin 2) (y : J) :
    trueArcOutwardJacobian (trueArcOriginalCoordinates e ψ ε i) (y : ℝ) =
      LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) (arcCoord ε i y)).toLinearMap *
        (-σ i / (2 * Real.sqrt (1 + (y : ℝ) ^ 2))) := by
  have hTarget := saddleOmega_chart_target f p ψ ε r hSigned i (arcCoord_mem_saddleOmega ε hSigned.2.1 i y)
  have hCoreD := ((orientedCoreCoordinates_contDiffOn f p 1 ψ r hSigned.1 e he hWithin).contDiffAt
    (ψ.open_target.mem_nhds hTarget)).differentiableAt (by simp)
  have hε := hSigned.2.1
  have hRad : 0 < ε + ε * (pairPlaneEquiv (0,(y : ℝ))) 1 ^ 2 + (pairPlaneEquiv (0,(y : ℝ))) 0 := by
    simp only [pair_zero,pair_one,add_zero]
    positivity
  have hLocalD := (trueArcClockAmbient_derivative ε i _ hRad).1.differentiableAt (by simp)
  unfold trueArcOutwardJacobian trueArcOriginalCoordinates
  rw [fderiv_comp _ (by simpa only [trueArcClockAmbient_zero] using hCoreD) hLocalD,
    ContinuousLinearMap.comp_assoc,planeLinearDet_comp,planeLinearDet_eq_det,trueArcClockAmbient_zero]
  change _ * trueArcOutwardJacobian (trueArcClockAmbient ε i) (y : ℝ) = _
  rw [trueArcClockAmbient_outward_jacobian ε hSigned.2.1]

/-- The two true attaching arcs carry opposite OLD boundary directions, in the
supplied original positive core: sigma0=-1 gives positive, sigma1=+1 negative. -/
theorem trueArcOriginalCoordinates_opposite_signs
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 1 ψ ε r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (hWithin : Uψ ψ ⊆ e.source)
    (hPositive : ∀ z ∈ ψ.target, 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) z).toLinearMap)
    (y : J) :
    0 < trueArcOutwardJacobian (trueArcOriginalCoordinates e ψ ε 0) (y : ℝ) ∧
      trueArcOutwardJacobian (trueArcOriginalCoordinates e ψ ε 1) (y : ℝ) < 0 := by
  have hDen : 0 < 2 * Real.sqrt (1 + (y : ℝ) ^ 2) := by positivity
  have hp0 := hPositive _ (saddleOmega_chart_target f p ψ ε r hSigned 0 (arcCoord_mem_saddleOmega ε hSigned.2.1 0 y))
  have hp1 := hPositive _ (saddleOmega_chart_target f p ψ ε r hSigned 1 (arcCoord_mem_saddleOmega ε hSigned.2.1 1 y))
  rw [trueArcOriginalCoordinates_outward_jacobian f p ψ ε r hSigned e he hWithin,
    trueArcOriginalCoordinates_outward_jacobian f p ψ ε r hSigned e he hWithin]
  simp only [σ,Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,ite_false,neg_neg]
  exact ⟨mul_pos hp0 (div_pos (by norm_num) hDen),mul_neg_of_pos_of_neg hp1 (div_neg_of_neg_of_pos (by norm_num) hDen)⟩

/-- Literal CCW tangent of the actual unit circle point in its proved plane. -/
def capCircleTangent (z : Circle) : Plane := pairPlaneEquiv (-γ z 1,γ z 0)

def capCircleAngle (z : Circle) (θ : ℝ) : Plane :=
  Real.cos θ • γ z + Real.sin θ • capCircleTangent z

/-- The angle curve is the actual group rotation through every actual circle point. -/
theorem capCircleAngle_actual_rotation (z : Circle) (θ : ℝ) :
    capCircleAngle z θ = γ (Circle.exp θ * z) := by
  ext j
  fin_cases j <;>
    simp [capCircleAngle,capCircleTangent,γ,
      KnotHolonomy.Family.KnotBoundaryTorus.circleCoordinates_eq_re_im,
      Circle.coe_mul,Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.mul_re,Complex.mul_im]
    <;> ring

/-- The actual cap annular clock and actual circle rotation, in order (clock, angle). -/
def capCircleClockAmbient (ε : ℝ) (z : Circle) (w : Plane) : Plane :=
  Real.sqrt (ε + w 0) • capCircleAngle z (w 1)

 theorem capCircleClockAmbient_zero (ε : ℝ) (z : Circle) :
    capCircleClockAmbient ε z 0 = Real.sqrt ε • γ z := by
  simp [capCircleClockAmbient,capCircleAngle]

 theorem capCircleClockAmbient_actual_annulus (ε : ℝ) (z : Circle) (θ : ℝ) (t : CTime ε) :
    capCircleClockAmbient ε z (pairPlaneEquiv ((t : ℝ),θ)) = capAnnularCoord ε (Circle.exp θ * z,t) := by
  simp only [capCircleClockAmbient,pair_zero,pair_one,capCircleAngle_actual_rotation,capAnnularCoord]

/-- Actual local infinity and actual two-column differential at every point of
whole UnitCircle. The circle curve is fixed above as actual rotation. -/
theorem capCircleClockAmbient_derivative (ε : ℝ) (hε : 0 < ε) (z : Circle) :
    ContDiffAt ℝ ∞ (capCircleClockAmbient ε z) 0 ∧
      fderiv ℝ (capCircleClockAmbient ε z) 0 =
        Real.sqrt ε • ((coordinateCovector 1).smulRight (capCircleTangent z)) +
          ((1 / (2 * Real.sqrt ε)) • coordinateCovector 0).smulRight (γ z) := by
  have h0 : ContDiffAt ℝ ∞ (fun w : Plane => w 0) 0 := (coordinateCovector 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : Plane => w 1) 0 := (coordinateCovector 1).contDiff.contDiffAt
  have hR : ContDiffAt ℝ ∞ (fun w : Plane => Real.sqrt (ε + w 0)) 0 :=
    (Real.contDiffAt_sqrt (by simpa using hε.ne')).comp 0 (contDiffAt_const.add h0)
  have hCosC := Real.contDiff_cos.contDiffAt.comp (0 : Plane) h1
  have hSinC := Real.contDiff_sin.contDiffAt.comp (0 : Plane) h1
  have hAngleC : ContDiffAt ℝ ∞ (fun w : Plane => capCircleAngle z (w 1)) 0 :=
    (hCosC.smul contDiffAt_const).add (hSinC.smul contDiffAt_const)
  have hC : ContDiffAt ℝ ∞ (capCircleClockAmbient ε z) 0 := hR.smul hAngleC
  have hRad := (hasFDerivAt_const ε (0 : Plane)).add ((coordinateCovector 0).hasFDerivAt (x := 0))
  have hRoot := (Real.hasDerivAt_sqrt (by simpa using hε.ne')).comp_hasFDerivAt (0 : Plane) hRad
  have hCos := ((coordinateCovector 1).hasFDerivAt (x := (0 : Plane))).cos
  have hSin := ((coordinateCovector 1).hasFDerivAt (x := (0 : Plane))).sin
  have hAngle := (hCos.smul_const (γ z)).add (hSin.smul_const (capCircleTangent z))
  have hD := hRoot.smul hAngle
  refine ⟨hC,?_⟩
  change fderiv ℝ (fun w : Plane => Real.sqrt (ε + w 0) •
    (Real.cos (w 1) • γ z + Real.sin (w 1) • capCircleTangent z)) 0 = _
  have hDf := hD.fderiv
  change fderiv ℝ (fun w : Plane => Real.sqrt (ε + w 0) •
    (Real.cos (w 1) • γ z + Real.sin (w 1) • capCircleTangent z)) 0 = _ at hDf
  simpa [coordinateCovector,div_eq_mul_inv] using hDf

 theorem capCircleClockAmbient_jacobian (ε : ℝ) (hε : 0 < ε) (z : Circle) :
    planeJacobian (capCircleClockAmbient ε z) 0 = 1 / 2 := by
  have hUnit : γ z 0 ^ 2 + γ z 1 ^ 2 = 1 := by
    have hN := plane_norm_squared (γ z)
    simpa only [gamma_norm,one_pow] using hN.symm
  rw [planeJacobian,(capCircleClockAmbient_derivative ε hε z).2]
  simp only [planeLinearDet,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,coordinateCovector,PiLp.proj_apply,PiLp.add_apply,
    PiLp.smul_apply,capCircleTangent,pair_zero,pair_one,smul_eq_mul]
  field_simp [(Real.sqrt_pos.mpr hε).ne']
  nlinarith

/-- First argument is OLD outward, so its clock sign is reversed. -/
def capOldOutwardJacobian (F : Plane → Plane) : ℝ :=
  planeLinearDet ((fderiv ℝ F 0).comp signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap)

 theorem capOldOutwardJacobian_eq_neg (F : Plane → Plane) :
    capOldOutwardJacobian F = -planeJacobian F 0 := by
  have hRdet : LinearMap.det signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap = -1 := by
    change LinearMap.det signedCoreReflection.toLinearEquiv.toLinearMap = -1
    exact signedCoreReflection_det
  rw [capOldOutwardJacobian,planeLinearDet_comp,
    planeLinearDet_eq_det signedCoreReflection.toContinuousLinearEquiv.toContinuousLinearMap,hRdet]
  change planeJacobian F 0 * (-1) = _
  ring

/-- Actual OLD is the nonnegative-clock annular side, at every whole circle point. -/
theorem capAnnular_old_iff (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (z : Circle × CTime ε) :
    f (circleCollar ψ ε z) ≤ f (p : S) - ε ↔ 0 ≤ (z.2 : ℝ) := by
  rw [(circleCollar_geometry f p ψ ε r hSigned).2.2.2.1 z]
  constructor <;> intro h <;> linarith

/-- The actual filling disk is the nonpositive-clock side in the same annulus. -/
theorem capAnnular_filling_side_iff (ε : ℝ) (hε : 0 < ε) (z : Circle × CTime ε) :
    ‖capAnnularCoord ε z‖ ^ 2 ≤ ε ↔ (z.2 : ℝ) ≤ 0 := by
  rw [capAnnularCoord_norm_sq ε hε]
  constructor <;> intro h <;> linarith

/-- Actual original coordinates of the same cap annulus and same whole circle. -/
def capOriginalCoordinates (e : OpenPartialHomeomorph S HalfPlane)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (z : Circle) : Plane → Plane :=
  orientedCoreCoordinates e ψ ∘ capCircleClockAmbient ε z

 theorem capOriginalCoordinates_value (e : OpenPartialHomeomorph S HalfPlane)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε : ℝ) (z : Circle) :
    capOriginalCoordinates e ψ ε z 0 = e.extend boundaryModel (ψ.symm (Real.sqrt ε • γ z) : S) := by
  rw [capOriginalCoordinates,Function.comp_apply,capCircleClockAmbient_zero]
  rfl

/-- The same whole physical circle has opposite OLD and filling-disk outward-first
orientations. The selected original core is used for both actual derivatives. -/
theorem capOriginalCoordinates_jacobians (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (hWithin : Uψ ψ ⊆ e.source)
    (z : Circle) :
    planeJacobian (capOriginalCoordinates e ψ ε z) 0 =
      LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) (Real.sqrt ε • γ z)).toLinearMap / 2 ∧
    capOldOutwardJacobian (capOriginalCoordinates e ψ ε z) =
      -LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) (Real.sqrt ε • γ z)).toLinearMap / 2 := by
  let t0 : CTime ε := ⟨0,by constructor <;> linarith [hSigned.2.1]⟩
  have hTarget : Real.sqrt ε • γ z ∈ ψ.target := by
    simpa only [capAnnularCoord,t0,add_zero] using capAnnularCoord_target f p ψ ε r hSigned (z,t0)
  have hCoreD := ((orientedCoreCoordinates_contDiffOn f p 2 ψ r hSigned.1 e he hWithin).contDiffAt
    (ψ.open_target.mem_nhds hTarget)).differentiableAt (by simp)
  have hLocalD := (capCircleClockAmbient_derivative ε hSigned.2.1 z).1.differentiableAt (by simp)
  have hJ : planeJacobian (capOriginalCoordinates e ψ ε z) 0 =
      LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) (Real.sqrt ε • γ z)).toLinearMap / 2 := by
    unfold planeJacobian capOriginalCoordinates
    rw [fderiv_comp _ (by simpa only [capCircleClockAmbient_zero] using hCoreD) hLocalD,
      planeLinearDet_comp,planeLinearDet_eq_det,capCircleClockAmbient_zero]
    change _ * planeJacobian (capCircleClockAmbient ε z) 0 = _
    rw [capCircleClockAmbient_jacobian ε hSigned.2.1 z]
    ring
  refine ⟨hJ,?_⟩
  rw [capOldOutwardJacobian_eq_neg,hJ]
  ring

/-- Whole-circle attaching direction is reversed: actual filling-disk boundary
positive and actual OLD exterior boundary negative for the SAME original core. -/
theorem capOriginalCoordinates_attaching_direction_inverse
    (f : Scalar (S := S)) (p : SurfaceInterior S)
    (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (ε r : ℝ)
    (hSigned : SignedChart f p 2 ψ ε r) (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S) (hWithin : Uψ ψ ⊆ e.source)
    (hPositive : ∀ w ∈ ψ.target, 0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e ψ) w).toLinearMap)
    (z : Circle) :
    0 < planeJacobian (capOriginalCoordinates e ψ ε z) 0 ∧
      capOldOutwardJacobian (capOriginalCoordinates e ψ ε z) < 0 := by
  let t0 : CTime ε := ⟨0,by constructor <;> linarith [hSigned.2.1]⟩
  have hTarget : Real.sqrt ε • γ z ∈ ψ.target := by
    simpa only [capAnnularCoord,t0,add_zero] using capAnnularCoord_target f p ψ ε r hSigned (z,t0)
  have hp := hPositive _ hTarget
  rw [(capOriginalCoordinates_jacobians f p ψ ε r hSigned e he hWithin z).1,
    (capOriginalCoordinates_jacobians f p ψ ε r hSigned e he hWithin z).2]
  exact ⟨div_pos hp (by norm_num),div_neg_of_neg_of_pos (neg_neg_of_pos hp) (by norm_num)⟩


/-- Public raw-input principal for the computed actual SAME one-step assembly. -/
theorem exists_actual_single_critical_assembly (f : Scalar (S := S))
    (hBC : RelativeBoundaryConditions f) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f))
    (Upper : ℝ) (hUpper : 0 < Upper) :
    Nonempty (SingleCriticalAssembly f hBC.1 p Upper) :=
  exists_singleCriticalAssembly f hBC p hp hFinite hValues Upper hUpper
/-- A genuine global minimum is an original critical point, via its actual
interior coordinate function and Fermat's theorem. -/
theorem isCritical_of_globalMin (f : Scalar (S := S)) (p : SurfaceInterior S)
    (hMin : ∀ q : S, f (p : S) ≤ f q) : IsCritical f (p : S) := by
  have hCenter : coordinateFunction f p (interiorChart p p) = f (p : S) := by
    change f ((interiorChart p).symm (interiorChart p p) : S) = _
    rw [(interiorChart p).left_inv (mem_chart_source Plane p)]
  have hLocal : IsLocalMin (coordinateFunction f p) (interiorChart p p) := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hCenter]
    exact hMin ((interiorChart p).symm y : S)
  exact (preferred_coordinateCritical_iff f.contMDiff p).mp hLocal.fderiv_eq_zero

/-- The actual SAME signed core at a global minimum has index0; neither lambda0
nor a chosen index is supplied to a production caller. -/
theorem signedCore_index_zero_of_globalMin (f : Scalar (S := S)) (p : SurfaceInterior S)
    (idx : Fin 3) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane) (r : ℝ)
    (hCore : SignedChartCore f p idx ψ r) (hMin : ∀ q : S, f (p : S) ≤ f q) : idx = 0 := by
  let z := pairPlaneEquiv (r,0)
  have hr : 0 < r := hCore.2.2.2.2.2.2.2.1
  have hzN : ‖z‖ ^ 2 = r ^ 2 := by simp [z,plane_norm_squared]
  have hz : z ∈ ψ.target := by
    apply hCore.2.2.2.2.2.2.2.2
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [norm_nonneg z]
  have hVal := hCore.2.2.2.2.2.2.1 (ψ.symm z) (ψ.map_target hz)
  rw [ψ.right_inv hz] at hVal
  have h := hMin (ψ.symm z : S)
  rw [hVal] at h
  fin_cases idx
  · rfl
  · simp [Q,z] at h
    nlinarith
  · simp [Q,z] at h
    nlinarith

/-- A real compact native Disk caller generates its original relative Morse
function and its actual minimum before calling the SAME whole factory. -/
theorem actual_compact_disk_birth_factory_caller (Upper : ℝ) (hUpper : 0 < Upper) :
    letI := StandardDiskManifold.diskChartedSpace
    letI : IsManifold boundaryModel ∞ StandardDiskManifold.Disk := StandardDiskManifold.disk_isManifold
    ∃ f : Scalar (S := StandardDiskManifold.Disk),
      ∃ hBC : RelativeBoundaryConditions f, ∃ hM : IsInteriorMorse f,
      ∃ hValues : InjOn f (criticalLocus f),
      ∃ p : SurfaceInterior StandardDiskManifold.Disk,
      ∃ hp : IsNondegenerateInteriorCriticalPoint f p,
      ∃ A : SingleCriticalAssembly f hBC.1 p Upper,
      ∃ h0 : A.tuple.index = 0, Nonempty (A.BirthDiskComponent h0) := by
  letI : ChartedSpace HalfPlane StandardDiskManifold.Disk := StandardDiskManifold.diskChartedSpace
  letI : IsManifold boundaryModel ∞ StandardDiskManifold.Disk := StandardDiskManifold.disk_isManifold
  obtain ⟨f,hBC,hM,hFinite,hValues⟩ := exists_relative_morse_distinct (S := StandardDiskManifold.Disk)
  have hCenterB : ¬boundaryModel.IsBoundaryPoint StandardDiskManifold.center := by
    rw [StandardDiskManifold.intrinsic_boundary_iff]
    norm_num [StandardDiskManifold.center]
  let centerI : SurfaceInterior StandardDiskManifold.Disk := ⟨StandardDiskManifold.center,
    (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr hCenterB⟩
  have hCenterLt := hBC.2.1 centerI
  obtain ⟨q,hq,hMin⟩ := (isCompact_univ : IsCompact (univ : Set StandardDiskManifold.Disk)).exists_isMinOn
    ⟨StandardDiskManifold.center,mem_univ _⟩ f.contMDiff.continuous.continuousOn
  have hqLt : f q < 1 := lt_of_le_of_lt (hMin (mem_univ StandardDiskManifold.center)) hCenterLt
  have hqB : ¬boundaryModel.IsBoundaryPoint q := by
    intro hqb
    rw [hBC.1 q hqb] at hqLt
    exact lt_irrefl 1 hqLt
  let p : SurfaceInterior StandardDiskManifold.Disk := ⟨q,(boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint q).mpr hqB⟩
  have hActualMin : ∀ x : StandardDiskManifold.Disk, f (p : StandardDiskManifold.Disk) ≤ f x :=
    fun x => hMin (mem_univ x)
  have hCritical := isCritical_of_globalMin f p hActualMin
  have hp := hM p hCritical
  obtain ⟨A⟩ := exists_actual_single_critical_assembly f hBC p hp hFinite hValues Upper hUpper
  have h0 := signedCore_index_zero_of_globalMin f p A.tuple.index A.tuple.chart A.tuple.radius A.tuple.core hActualMin
  exact ⟨f,hBC,hM,hValues,p,hp,A,h0,A.birthDiskComponent_nonempty h0⟩

/-- Whole compact production also has a caller with no selected Morse function
or critical tuple among its inputs; empty and disconnected surfaces are allowed. -/
theorem actual_compact_surface_one_step_factory_caller :
    ∃ f : Scalar (S := S), ∃ hBC : RelativeBoundaryConditions f,
      ∃ hM : IsInteriorMorse f, ∃ hFinite : (criticalLocus f).Finite,
        ∃ hValues : InjOn f (criticalLocus f),
          ∀ (p : SurfaceInterior S), IsNondegenerateInteriorCriticalPoint f p →
            ∀ Upper : ℝ, 0 < Upper → Nonempty (SingleCriticalAssembly f hBC.1 p Upper) := by
  obtain ⟨f,hBC,hM,hFinite,hValues⟩ := exists_relative_morse_distinct (S := S)
  exact ⟨f,hBC,hM,hFinite,hValues,fun p hp Upper hUpper =>
    exists_actual_single_critical_assembly f hBC p hp hFinite hValues Upper hUpper⟩

namespace Local

omit [CompactSpace S] in
/-- Conditional noncompact literal saddle receiver. The map is the literal tau
band and its native corner rank; the corrected atlas map is not substituted. -/
theorem local_saddle_cell_receiver (f M : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 1 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 1 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hSigned M Φ hMod
    (∀ z : Rect, (literalBandToRounded f M p ψ ε r hSigned Φ hMod z : S) = bandMap ψ ε z) ∧
      ContMDiff rectModel boundaryModel ∞ (literalBandToRounded f M p ψ ε r hSigned Φ hMod) ∧
      (∀ z : Rect, Injective (mfderiv rectModel boundaryModel (literalBandToRounded f M p ψ ε r hSigned Φ hMod) z)) ∧
      Topology.IsEmbedding (literalBandToRounded f M p ψ ε r hSigned Φ hMod) := by
  letI := nativeRoundedChartedSpace f hb p 1 ψ ε r hSigned M Φ hMod
  exact ⟨fun _ => rfl,literalBandToRounded_contMDiff f M hb p ψ ε r hSigned Φ hMod,
    literalBandToRounded_mfderiv_injective f M hb p ψ ε r hSigned Φ hMod,
    literalBandToRounded_isEmbedding f M hb p ψ ε r hSigned Φ hMod⟩

omit [CompactSpace S] in
 theorem local_birth_cell_receiver (f M : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 0 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 0 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hb p 0 ψ ε r hSigned M Φ hMod
    ContMDiff boundaryModel boundaryModel ∞ (birthDiskToRounded f M p ψ ε r hSigned Φ hMod) ∧
      (∀ d : StandardDiskManifold.Disk, Injective (mfderiv boundaryModel boundaryModel (birthDiskToRounded f M p ψ ε r hSigned Φ hMod) d)) ∧
      Topology.IsEmbedding (birthDiskToRounded f M p ψ ε r hSigned Φ hMod) := by
  letI := nativeRoundedChartedSpace f hb p 0 ψ ε r hSigned M Φ hMod
  exact ⟨birthDiskToRounded_contMDiff f M hb p ψ ε r hSigned Φ hMod,
    birthDiskToRounded_mfderiv_injective f M hb p ψ ε r hSigned Φ hMod,
    birthDiskToRounded_isEmbedding f M hb p ψ ε r hSigned Φ hMod⟩

omit [CompactSpace S] in
 theorem local_cap_cell_receiver (f M : Scalar (S := S))
    (hb : ∀ q : S, boundaryModel.IsBoundaryPoint q → f q = 1)
    (p : SurfaceInterior S) (ψ : OpenPartialHomeomorph (SurfaceInterior S) Plane)
    (ε r : ℝ) (hSigned : SignedChart f p 2 ψ ε r)
    (Φ : Time → OpenPartialHomeomorph (SurfaceInterior S) (SurfaceInterior S))
    (hMod : Modification f p 2 ψ ε r M Φ) :
    letI := nativeRoundedChartedSpace f hb p 2 ψ ε r hSigned M Φ hMod
    ContMDiff boundaryModel boundaryModel ∞ (capDiskToRounded f M p ψ ε r hSigned Φ hMod) ∧
      (∀ d : StandardDiskManifold.Disk, Injective (mfderiv boundaryModel boundaryModel (capDiskToRounded f M p ψ ε r hSigned Φ hMod) d)) ∧
      Topology.IsEmbedding (capDiskToRounded f M p ψ ε r hSigned Φ hMod) := by
  letI := nativeRoundedChartedSpace f hb p 2 ψ ε r hSigned M Φ hMod
  exact ⟨capDiskToRounded_contMDiff f M hb p ψ ε r hSigned Φ hMod,
    capDiskToRounded_mfderiv_injective f M hb p ψ ε r hSigned Φ hMod,
    capDiskToRounded_isEmbedding f M hb p ψ ε r hSigned Φ hMod⟩

end Local

/-- SAME assembly true arcs use the actual positive ORIGINAL core and both closed endpoints. -/
theorem SingleCriticalAssembly.trueArc_outward_opposite
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (hWithin : Uψ A.tuple.chart ⊆ e.source)
    (hPositive : ∀ z ∈ A.tuple.chart.target,
      0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e A.tuple.chart) z).toLinearMap)
    (y : J) :
    0 < trueArcOutwardJacobian (trueArcOriginalCoordinates e A.tuple.chart A.tuple.epsilon 0) (y : ℝ) ∧
      trueArcOutwardJacobian (trueArcOriginalCoordinates e A.tuple.chart A.tuple.epsilon 1) (y : ℝ) < 0 := by
  have hS : SignedChart f p 1 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h1] using A.tuple.signed
  exact trueArcOriginalCoordinates_opposite_signs f p A.tuple.chart A.tuple.epsilon
    A.tuple.radius hS e he hWithin hPositive y

/-- SAME assembly actual whole cap circle has inverse OLD and filling boundary directions. -/
theorem SingleCriticalAssembly.cap_attaching_direction_inverse
    (A : SingleCriticalAssembly f hb p Upper) (h2 : A.tuple.index = 2)
    (e : OpenPartialHomeomorph S HalfPlane)
    (he : e ∈ IsManifold.maximalAtlas boundaryModel ∞ S)
    (hWithin : Uψ A.tuple.chart ⊆ e.source)
    (hPositive : ∀ z ∈ A.tuple.chart.target,
      0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e A.tuple.chart) z).toLinearMap)
    (z : Circle) :
    0 < planeJacobian (capOriginalCoordinates e A.tuple.chart A.tuple.epsilon z) 0 ∧
      capOldOutwardJacobian (capOriginalCoordinates e A.tuple.chart A.tuple.epsilon z) < 0 := by
  have hS : SignedChart f p 2 A.tuple.chart A.tuple.epsilon A.tuple.radius := by
    simpa only [h2] using A.tuple.signed
  exact capOriginalCoordinates_attaching_direction_inverse f p A.tuple.chart A.tuple.epsilon
    A.tuple.radius hS e he hWithin hPositive z

/-- Outputs only: all atlases and maps are the actual computed SAME assembly objects.
The producer below takes ORIGINAL data, never this certificate as input. -/
structure OneStepOrientation (A : SingleCriticalAssembly f hb p Upper)
    (o : OrientedAtlas S) (e : OpenPartialHomeomorph S HalfPlane) : Prop where
  original_chart : e ∈ o.charts
  core_within : Uψ A.tuple.chart ⊆ e.source
  core_positive : ∀ z ∈ A.tuple.chart.target,
    0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e A.tuple.chart) z).toLinearMap
  lower_inclusion : letI := A.tuple.lower.charts
    PositiveNativeMap (A.tuple.lower.orientedAtlas o) o (Subtype.val : A.tuple.lower.Carrier → S)
  upper_inclusion : letI := A.tuple.upper.charts
    PositiveNativeMap (A.tuple.upper.orientedAtlas o) o (Subtype.val : A.tuple.upper.Carrier → S)
  rounded_inclusion : letI := A.tuple.roundedCharts
    PositiveNativeMap (A.tuple.roundedOrientedAtlas o) o (Subtype.val : A.tuple.Rounded → S)
  old_identity : letI := A.tuple.lower.charts
    letI := A.tuple.roundedCharts
    PositiveNativeMap (A.tuple.lower.orientedAtlas o) (A.tuple.roundedOrientedAtlas o) A.oldToRounded
  whole_original_flow : ∀ a b : ℝ, PositiveNativeMap o o (actualOriginalStep A.tuple.field a b)
  whole_fold : letI := A.quotientCharts
    letI := A.tuple.roundedCharts
    PositiveNativeMap (A.quotientOrientedAtlas o) (A.tuple.roundedOrientedAtlas o) A.foldNativeDiffeomorph
  whole_fold_inverse : letI := A.quotientCharts
    letI := A.tuple.roundedCharts
    PositiveNativeMap (A.tuple.roundedOrientedAtlas o) (A.quotientOrientedAtlas o) A.foldNativeDiffeomorph.symm
  whole_endpoint : letI := A.quotientCharts
    letI := A.tuple.upper.charts
    PositiveNativeMap (A.quotientOrientedAtlas o) (A.tuple.upper.orientedAtlas o) A.wholeUpperNativeDiffeomorph
  whole_endpoint_inverse : letI := A.quotientCharts
    letI := A.tuple.upper.charts
    PositiveNativeMap (A.tuple.upper.orientedAtlas o) (A.quotientOrientedAtlas o) A.wholeUpperNativeDiffeomorph.symm
  true_arcs : A.tuple.index = 1 → ∀ y : J,
    0 < trueArcOutwardJacobian (trueArcOriginalCoordinates e A.tuple.chart A.tuple.epsilon 0) (y : ℝ) ∧
      trueArcOutwardJacobian (trueArcOriginalCoordinates e A.tuple.chart A.tuple.epsilon 1) (y : ℝ) < 0
  cap_direction : A.tuple.index = 2 → ∀ z : Circle,
    0 < planeJacobian (capOriginalCoordinates e A.tuple.chart A.tuple.epsilon z) 0 ∧
      capOldOutwardJacobian (capOriginalCoordinates e A.tuple.chart A.tuple.epsilon z) < 0

/-- Proved output packaging for the actual SAME positive core and generated native atlases. -/
theorem SingleCriticalAssembly.oneStepOrientation
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S)
    (e : OpenPartialHomeomorph S HalfPlane) (he : e ∈ o.charts)
    (hWithin : Uψ A.tuple.chart ⊆ e.source)
    (hPositive : ∀ z ∈ A.tuple.chart.target,
      0 < LinearMap.det (fderiv ℝ (orientedCoreCoordinates e A.tuple.chart) z).toLinearMap) :
    OneStepOrientation A o e := by
  exact {
    original_chart := he
    core_within := hWithin
    core_positive := hPositive
    lower_inclusion := A.tuple.lower.original_inclusion_positive o
    upper_inclusion := A.tuple.upper.original_inclusion_positive o
    rounded_inclusion := A.tuple.rounded_original_inclusion_positive o
    old_identity := A.oldToRounded_positive o
    whole_original_flow := fun a b => actualOriginalStep_positive A.tuple.field A.tuple.smoothField
      A.tuple.spatialCompact A.tuple.spatialCompact_compact A.tuple.zero_off_support o a b
    whole_fold := A.foldNative_positive o
    whole_fold_inverse := A.foldNative_inverse_positive o
    whole_endpoint := A.wholeUpperNative_positive o
    whole_endpoint_inverse := A.wholeUpperNative_symm_positive o
    true_arcs := fun h1 y => A.trueArc_outward_opposite h1 e (o.smooth he) hWithin hPositive y
    cap_direction := fun h2 z => A.cap_attaching_direction_inverse h2 e (o.smooth he) hWithin hPositive z }

/-- Raw ORIGINAL oriented input selects a positive core BEFORE the SAME on-core
transport. Every orientation conclusion is then proved for that exact assembly. -/
theorem exists_actual_oriented_single_critical_assembly (o : OrientedAtlas S)
    (f : Scalar (S := S)) (hBC : RelativeBoundaryConditions f)
    (p : SurfaceInterior S) (hp : IsNondegenerateInteriorCriticalPoint f p)
    (hFinite : (criticalLocus f).Finite) (hValues : InjOn f (criticalLocus f))
    (Upper : ℝ) (hUpper : 0 < Upper) :
    ∃ (A : SingleCriticalAssembly f hBC.1 p Upper) (e : OpenPartialHomeomorph S HalfPlane),
      OneStepOrientation A o e := by
  obtain ⟨idx,ψ,r,e,he,hCore,hWithin,hPositive,hA⟩ :=
    exists_oriented_one_step_assembly o f hBC.1 p hp (hBC.2.1 p) hFinite hValues
  obtain ⟨A,hidx,hchart,hr⟩ := hA Upper hUpper
  refine ⟨A,e,A.oneStepOrientation o e he ?_ ?_⟩
  · simpa only [hchart] using hWithin
  · simpa only [hchart] using hPositive

section NativeEmbeddingEndpointComposition
variable {X : Type v} {Y : Type u} {Z : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace HalfPlane X] [ChartedSpace HalfPlane Y] [ChartedSpace HalfPlane Z]
  [IsManifold boundaryModel ∞ X] [IsManifold boundaryModel ∞ Y] [IsManifold boundaryModel ∞ Z]

/-- Actual native smooth embedding and rank compose with a proved whole endpoint diffeomorphism. -/
theorem nativeSmoothEmbedding_postdiffeomorph (F : X → Y)
    (hF : ContMDiff boundaryModel boundaryModel ∞ F)
    (hRank : ∀ q, Injective (mfderiv boundaryModel boundaryModel F q))
    (hEmbed : Topology.IsEmbedding F) (d : Diffeomorph boundaryModel boundaryModel Y Z ∞) :
    ContMDiff boundaryModel boundaryModel ∞ (d ∘ F) ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel (d ∘ F) q)) ∧
      Topology.IsEmbedding (d ∘ F) := by
  refine ⟨?_,?_,d.toHomeomorph.isEmbedding.comp hEmbed⟩
  · intro q
    exact (d.contMDiff (F q)).comp q (hF q)
  · intro q
    rw [mfderiv_comp q (d.contMDiff.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))]
    exact ((d.isInvertible_mfderiv (x := F q) (by simp)).injective).comp (hRank q)

end NativeEmbeddingEndpointComposition

/-- Actual OLD inclusion into the minimal physical quotient. -/
def SingleCriticalAssembly.oldToQuotient (A : SingleCriticalAssembly f hb p Upper)
    (q : A.tuple.lower.Carrier) : A.PaddedQuotient := by
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  exact A.foldNativeDiffeomorph.symm (A.oldToRounded q)

/-- Actual OLD inclusion followed by the same whole reverse flow endpoint. -/
def SingleCriticalAssembly.oldToUpper (A : SingleCriticalAssembly f hb p Upper)
    (q : A.tuple.lower.Carrier) : A.tuple.upper.Carrier := by
  letI := A.tuple.roundedCharts
  letI := A.tuple.upper.charts
  exact A.tuple.endpoint.symm (A.oldToRounded q)

/-- OLD-to-quotient is literally the original OLD branch, rather than another gluing map. -/
theorem SingleCriticalAssembly.oldToQuotient_classOf
    (A : SingleCriticalAssembly f hb p Upper) (q : A.tuple.lower.Carrier) :
    A.oldToQuotient q = SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ)
      (f (p : S) - A.tuple.epsilon) A.cell.eval (.inl q) :=
  A.foldHomeomorph_symm_physicalFold (.inl q)

 theorem SingleCriticalAssembly.oldToQuotient_nativeRegular
    (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.tuple.lower.charts
    letI := A.quotientCharts
    ContMDiff boundaryModel boundaryModel ∞ A.oldToQuotient ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel A.oldToQuotient q)) ∧
      Topology.IsEmbedding A.oldToQuotient := by
  letI := A.tuple.lower.charts
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  letI := native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular
  letI := A.tuple.rounded_isManifold
  letI := A.quotient_isManifold
  exact @nativeSmoothEmbedding_postdiffeomorph A.tuple.lower.Carrier A.tuple.Rounded A.PaddedQuotient
    inferInstance inferInstance inferInstance A.tuple.lower.charts A.tuple.roundedCharts A.quotientCharts
    (native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular)
    A.tuple.rounded_isManifold A.quotient_isManifold
    A.oldToRounded A.oldToRounded_nativeRegular.1 A.oldToRounded_nativeRegular.2.1
    A.oldToRounded_nativeRegular.2.2 A.foldNativeDiffeomorph.symm

 theorem SingleCriticalAssembly.oldToUpper_nativeRegular
    (A : SingleCriticalAssembly f hb p Upper) :
    letI := A.tuple.lower.charts
    letI := A.tuple.upper.charts
    ContMDiff boundaryModel boundaryModel ∞ A.oldToUpper ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel A.oldToUpper q)) ∧
      Topology.IsEmbedding A.oldToUpper := by
  letI := A.tuple.lower.charts
  letI := A.tuple.roundedCharts
  letI := A.tuple.upper.charts
  letI := native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular
  letI := A.tuple.rounded_isManifold
  letI := native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular
  exact @nativeSmoothEmbedding_postdiffeomorph A.tuple.lower.Carrier A.tuple.Rounded A.tuple.upper.Carrier
    inferInstance inferInstance inferInstance A.tuple.lower.charts A.tuple.roundedCharts A.tuple.upper.charts
    (native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular)
    A.tuple.rounded_isManifold
    (native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular)
    A.oldToRounded A.oldToRounded_nativeRegular.1 A.oldToRounded_nativeRegular.2.1
    A.oldToRounded_nativeRegular.2.2 A.tuple.endpoint.symm

 theorem SingleCriticalAssembly.oldToQuotient_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.tuple.lower.charts
    letI := A.quotientCharts
    PositiveNativeMap (A.tuple.lower.orientedAtlas o) (A.quotientOrientedAtlas o) A.oldToQuotient := by
  letI := A.tuple.lower.charts
  letI := A.tuple.roundedCharts
  letI := A.quotientCharts
  letI := native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular
  letI := A.tuple.rounded_isManifold
  letI := A.quotient_isManifold
  exact @positiveNativeMap_comp A.tuple.lower.Carrier A.tuple.Rounded A.PaddedQuotient
    inferInstance inferInstance inferInstance A.tuple.lower.charts A.tuple.roundedCharts A.quotientCharts
    (native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular)
    A.tuple.rounded_isManifold A.quotient_isManifold
    A.oldToRounded A.foldNativeDiffeomorph.symm A.oldToRounded_nativeRegular.1 A.foldNativeDiffeomorph.symm.contMDiff
    (A.tuple.lower.orientedAtlas o) (A.tuple.roundedOrientedAtlas o) (A.quotientOrientedAtlas o)
    (A.oldToRounded_positive o) (A.foldNative_inverse_positive o)

 theorem SingleCriticalAssembly.oldToUpper_positive
    (A : SingleCriticalAssembly f hb p Upper) (o : OrientedAtlas S) :
    letI := A.tuple.lower.charts
    letI := A.tuple.upper.charts
    PositiveNativeMap (A.tuple.lower.orientedAtlas o) (A.tuple.upper.orientedAtlas o) A.oldToUpper := by
  letI := A.tuple.lower.charts
  letI := A.tuple.roundedCharts
  letI := A.tuple.upper.charts
  letI := native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular
  letI := A.tuple.rounded_isManifold
  letI := native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular
  exact @positiveNativeMap_comp A.tuple.lower.Carrier A.tuple.Rounded A.tuple.upper.Carrier
    inferInstance inferInstance inferInstance A.tuple.lower.charts A.tuple.roundedCharts A.tuple.upper.charts
    (native_sublevel_isManifold f hb A.tuple.lower.value A.tuple.lower.lt_one A.tuple.lower.regular)
    A.tuple.rounded_isManifold
    (native_sublevel_isManifold f hb A.tuple.upper.value A.tuple.upper.lt_one A.tuple.upper.regular)
    A.oldToRounded A.tuple.endpoint.symm A.oldToRounded_nativeRegular.1 A.tuple.endpoint.symm.contMDiff
    (A.tuple.lower.orientedAtlas o) (A.tuple.roundedOrientedAtlas o) (A.tuple.upper.orientedAtlas o)
    (A.oldToRounded_positive o) (A.tuple.endpoint_symm_positive o)

/-- The actual reversed endpoint is the original complete step with reversed clocks. -/
theorem CriticalTuple.endpoint_symm_original_coevaluation (A : CriticalTuple f hb p Upper)
    (q : A.Rounded) : letI := A.upper.charts
    letI := A.roundedCharts
    (A.endpoint.symm q : S) = actualOriginalStep A.field 1 0 (q : S) := by
  letI := A.upper.charts
  letI := A.roundedCharts
  let hbr := rounded_boundary f A.modification p A.index A.chart A.epsilon A.radius
    A.localTimeMap A.modificationProof hb
  let qI : SurfaceInterior S := sublevelToInterior (roundedScalar f A.modification) hbr
    A.lower.value A.lower.lt_one q
  change (step A.field 1 0 qI : S) = actualOriginalStep A.field 1 0 (qI : S)
  rw [actualOriginalStep_interior]

/-- Original physical value of the generated OLD-to-upper map on every OLD point. -/
theorem SingleCriticalAssembly.oldToUpper_value
    (A : SingleCriticalAssembly f hb p Upper) (q : A.tuple.lower.Carrier) :
    (A.oldToUpper q : S) = actualOriginalStep A.tuple.field 1 0 (q : S) :=
  A.tuple.endpoint_symm_original_coevaluation (A.oldToRounded q)

/-- SAME physical overlap homotopy starts at every actual Omega point. -/
theorem SingleCriticalAssembly.saddlePhysicalFootHomotopy_zero
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2)
    (z : saddleOmega A.tuple.epsilon i) :
    (A.saddlePhysicalFootHomotopy h1 i (⟨0,by constructor <;> norm_num⟩,z) : S) =
      (A.tuple.chart.symm z : S) :=
  saddleOmegaPhysicalHomotopy_zero f p A.tuple.chart A.tuple.epsilon A.tuple.radius (A.tuple.signedSaddle h1) i z

/-- SAME physical overlap homotopy fixes the complete closed true attaching arc. -/
theorem SingleCriticalAssembly.saddlePhysicalFootHomotopy_fixes_arc
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2)
    (t : SaddleHomotopyTime) (y : J) :
    (A.saddlePhysicalFootHomotopy h1 i
      (t,⟨arcCoord A.tuple.epsilon i y,arcCoord_mem_saddleOmega A.tuple.epsilon A.tuple.signed.2.1 i y⟩) : S) =
        (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S) :=
  saddleOmegaPhysicalHomotopy_fixes_arc f p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i t y

/-- The final foot lies on the complete actual true attaching arc. -/
theorem SingleCriticalAssembly.saddlePhysicalFootHomotopy_one_in_arc
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2)
    (z : saddleOmega A.tuple.epsilon i) :
    ∃ y : J, (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S) =
      (A.saddlePhysicalFootHomotopy h1 i (⟨1,by constructor <;> norm_num⟩,z) : S) :=
  saddleOmegaPhysicalHomotopy_one_in_arc f p A.tuple.chart A.tuple.epsilon A.tuple.radius
    (A.tuple.signedSaddle h1) i z

/-- Every SAME closed OLD collar point has its actual ORIGINAL normal scalar value. -/
theorem SingleCriticalAssembly.trueOldCollar_f_value
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) (z : Rect) :
    f (A.trueOldCollar h1 i z : S) = A.tuple.lower.value -
      (uniformOldCollarTime A.tuple.epsilon A.tuple.signed.2.1 z.2 : ℝ) :=
  uniformOldCollar_f_value f p A.tuple.chart A.tuple.epsilon A.tuple.radius (A.tuple.signedSaddle h1) i z

/-- Complete one-step geometric OUTPUT certificate. Every map/type is fixed by
A; no desired cell, quotient, smooth atlas, collar or component is factory input. -/
structure OneStepGeometry (A : SingleCriticalAssembly f hb p Upper) : Prop where
  canonical_index : A.cell.index = A.tuple.index
  original_cell : A.cell.nativeRegular A.cell.eval
  rounded_cell : letI := A.tuple.roundedCharts
    A.cell.nativeRegular A.cellToRounded
  whole_cover : ∀ q : S,
    roundedScalar f A.tuple.modification q ≤ A.tuple.lower.value ↔
      f q ≤ A.tuple.lower.value ∨ q ∈ range A.cell.eval
  old_compact : CompactSpace A.tuple.lower.Carrier
  quotient_compact : CompactSpace A.PaddedQuotient
  quotient_t2 : T2Space A.PaddedQuotient
  fold_continuous : Continuous A.physicalFold
  fold_surjective : Surjective A.physicalFold
  fold_proper : IsProperMap A.physicalFold
  fold_quotient : IsQuotientMap A.physicalFold
  quotient_exact : ∀ x y : A.tuple.lower.Carrier ⊕ A.cell.Source,
    SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ) A.tuple.lower.value A.cell.eval x =
      SurfaceCriticalAttachmentTopology.classOf (f : S → ℝ) A.tuple.lower.value A.cell.eval y ↔
        A.physicalFold x = A.physicalFold y
  whole_fold_native : letI := A.quotientCharts
    letI := A.tuple.roundedCharts
    ContMDiff boundaryModel boundaryModel ∞ A.foldNativeDiffeomorph ∧
      ContMDiff boundaryModel boundaryModel ∞ A.foldNativeDiffeomorph.symm
  whole_endpoint_native : letI := A.quotientCharts
    letI := A.tuple.upper.charts
    ContMDiff boundaryModel boundaryModel ∞ A.wholeUpperNativeDiffeomorph ∧
      ContMDiff boundaryModel boundaryModel ∞ A.wholeUpperNativeDiffeomorph.symm
  old_to_rounded : letI := A.tuple.lower.charts
    letI := A.tuple.roundedCharts
    ContMDiff boundaryModel boundaryModel ∞ A.oldToRounded ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel A.oldToRounded q)) ∧
      Topology.IsEmbedding A.oldToRounded
  old_to_quotient : letI := A.tuple.lower.charts
    letI := A.quotientCharts
    ContMDiff boundaryModel boundaryModel ∞ A.oldToQuotient ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel A.oldToQuotient q)) ∧
      Topology.IsEmbedding A.oldToQuotient
  old_to_upper : letI := A.tuple.lower.charts
    letI := A.tuple.upper.charts
    ContMDiff boundaryModel boundaryModel ∞ A.oldToUpper ∧
      (∀ q, Injective (mfderiv boundaryModel boundaryModel A.oldToUpper q)) ∧
      Topology.IsEmbedding A.oldToUpper
  old_image_inverse : letI := A.tuple.lower.charts
    letI := A.oldImageCharts
    ContMDiff boundaryModel boundaryModel ∞ A.oldImageNativeDiffeomorph ∧
      ContMDiff boundaryModel boundaryModel ∞ A.oldImageNativeDiffeomorph.symm
  old_upper_original_value : ∀ q : A.tuple.lower.Carrier,
    (A.oldToUpper q : S) = actualOriginalStep A.tuple.field 1 0 (q : S)
  saddle_overlap : A.tuple.index = 1 →
    range A.cell.eval ∩ {q : S | f q ≤ A.tuple.lower.value} =
      imageψ A.tuple.chart (saddleOmega A.tuple.epsilon 0) ∪
        imageψ A.tuple.chart (saddleOmega A.tuple.epsilon 1)
  whole_omega_compact : ∀ i : Fin 2, IsCompact (saddleOmega A.tuple.epsilon i)
  whole_omega_convex : ∀ i : Fin 2, Convex ℝ (saddleOmega A.tuple.epsilon i)
  whole_omega_disjoint : Disjoint (saddleOmega A.tuple.epsilon 0) (saddleOmega A.tuple.epsilon 1)
  whole_omega_target : A.tuple.index = 1 → ∀ i : Fin 2, saddleOmega A.tuple.epsilon i ⊆ A.tuple.chart.target
  true_arcs : ∀ h1 : A.tuple.index = 1,
    letI := nativeOriginalLevelChartedSpace f hb A.tuple.lower.value A.tuple.lower_lt A.tuple.lower_regular
    ∃ arcs : Fin 2 → J → OriginalLevel f A.tuple.lower.value,
      (∀ i, ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (arcs i) ∧ Topology.IsEmbedding (arcs i) ∧
        ∀ y : J, (arcs i y : S) = (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S)) ∧
      Disjoint (range (arcs 0)) (range (arcs 1))
  foot_continuous : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2,
    Continuous (A.saddlePhysicalFootHomotopy h1 i)
  foot_zero : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ z : saddleOmega A.tuple.epsilon i,
    (A.saddlePhysicalFootHomotopy h1 i (⟨0,by constructor <;> norm_num⟩,z) : S) = (A.tuple.chart.symm z : S)
  foot_fixes_arc : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ t : SaddleHomotopyTime, ∀ y : J,
    (A.saddlePhysicalFootHomotopy h1 i
      (t,⟨arcCoord A.tuple.epsilon i y,arcCoord_mem_saddleOmega A.tuple.epsilon A.tuple.signed.2.1 i y⟩) : S) =
        (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S)
  foot_one_in_arc : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ z : saddleOmega A.tuple.epsilon i,
    ∃ y : J, (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S) =
      (A.saddlePhysicalFootHomotopy h1 i (⟨1,by constructor <;> norm_num⟩,z) : S)
  foot_one_original_level : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ z : saddleOmega A.tuple.epsilon i,
    f (A.saddlePhysicalFootHomotopy h1 i (⟨1,by constructor <;> norm_num⟩,z) : S) = A.tuple.lower.value
  collar_native : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2,
    letI := A.tuple.lower.charts
    ContMDiff rectModel boundaryModel ∞ (A.trueOldCollar h1 i) ∧
      (∀ z, Injective (mfderiv rectModel boundaryModel (A.trueOldCollar h1 i) z)) ∧
      Topology.IsEmbedding (A.trueOldCollar h1 i)
  collar_disjoint : ∀ h1 : A.tuple.index = 1,
    Disjoint (range (A.trueOldCollar h1 0)) (range (A.trueOldCollar h1 1))
  collar_normal_value : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ z : Rect,
    f (A.trueOldCollar h1 i z : S) = A.tuple.lower.value -
      (uniformOldCollarTime A.tuple.epsilon A.tuple.signed.2.1 z.2 : ℝ)
  collar_boundary : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ z : Rect,
    letI := A.tuple.lower.charts
    boundaryModel.IsBoundaryPoint (A.trueOldCollar h1 i z) ↔ z.2 = face 0
  collar_corner_inverse : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2,
    letI := A.trueOldCollarImageCharts h1 i
    ContMDiff rectModel rectModel ∞ (A.trueOldCollarNativeDiffeomorph h1 i) ∧
      ContMDiff rectModel rectModel ∞ (A.trueOldCollarNativeDiffeomorph h1 i).symm
  end_native_inverse : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2,
    letI := A.tuple.lower.charts
    letI : ChartedSpace HalfPlane (Old f p A.tuple.epsilon) := A.tuple.lower.charts
    ContMDiff SurfaceNativeBandProduct.bandModel boundaryModel ∞ (A.saddleEndNativeDiffeomorph h1 i) ∧
      ContMDiff boundaryModel SurfaceNativeBandProduct.bandModel ∞ (A.saddleEndNativeDiffeomorph h1 i).symm
  end_retained_piece : ∀ h1 : A.tuple.index = 1, ∀ i : Fin 2, ∀ z : EndTime A.tuple.epsilon × J,
    (endMap A.tuple.chart A.tuple.epsilon i z ∈ range (trimVal f p A.tuple.chart A.tuple.epsilon) ↔ 0 ≤ (z.1 : ℝ)) ∧
      (endMap A.tuple.chart A.tuple.epsilon i z ∈ range (bandMap A.tuple.chart A.tuple.epsilon) ↔ (z.1 : ℝ) ≤ 0)
  cap_true_circle : ∀ h2 : A.tuple.index = 2,
    letI := nativeOriginalLevelChartedSpace f hb A.tuple.lower.value A.tuple.lower_lt A.tuple.lower_regular
    ∃ circle : Circle → OriginalLevel f A.tuple.lower.value,
      ContMDiff (𝓡 1) 𝓘(ℝ) ∞ circle ∧ Topology.IsEmbedding circle ∧
      ∀ z : Circle, (circle z : S) = (A.tuple.chart.symm (Real.sqrt A.tuple.epsilon • γ z) : S) ∧
        diskMap A.tuple.chart (Real.sqrt A.tuple.epsilon) (StandardDiskManifold.boundaryCircle z) = (circle z : S)
  cap_annulus_inverse : ∀ h2 : A.tuple.index = 2,
    letI := A.tuple.roundedCharts
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) boundaryModel ∞ (A.capAnnularNativeDiffeomorph h2) ∧
      ContMDiff boundaryModel ((𝓡 1).prod 𝓘(ℝ)) ∞ (A.capAnnularNativeDiffeomorph h2).symm
  birth_disk_inverse : ∀ h0 : A.tuple.index = 0,
    letI := A.tuple.roundedCharts
    ContMDiff boundaryModel boundaryModel ∞ (A.birthDiskNativeDiffeomorph h0) ∧
      ContMDiff boundaryModel boundaryModel ∞ (A.birthDiskNativeDiffeomorph h0).symm
  birth_nonempty : ∀ h0 : A.tuple.index = 0, Nonempty (A.BirthDiskComponent h0)
  birth_compact : ∀ h0 : A.tuple.index = 0, CompactSpace (A.BirthDiskComponent h0)
  birth_clopen : ∀ h0 : A.tuple.index = 0, IsClopen (A.birthDiskSet h0)
  birth_connected : ∀ h0 : A.tuple.index = 0, IsConnected (A.birthDiskSet h0)
  birth_component : ∀ h0 : A.tuple.index = 0, ∀ q : A.BirthDiskComponent h0,
    connectedComponent q.val = A.birthDiskSet h0
  birth_actual_value : ∀ h0 : A.tuple.index = 0, ∀ d : StandardDiskManifold.Disk,
    letI := A.tuple.roundedCharts
    (((A.birthDiskNativeDiffeomorph h0 d).val : A.tuple.Rounded) : S) =
      diskMap A.tuple.chart (Real.sqrt (2 * A.tuple.epsilon)) d

/-- All complete one-step conclusions are proved from the actual generated assembly. -/
theorem SingleCriticalAssembly.oneStepGeometry (A : SingleCriticalAssembly f hb p Upper) :
    OneStepGeometry A := by
  exact {
    canonical_index := A.cell_index
    original_cell := A.cell_original_nativeRegular
    rounded_cell := A.cellToRounded_nativeRegular
    whole_cover := A.whole_cover
    old_compact := A.lower_compact
    quotient_compact := A.paddedQuotient_compact
    quotient_t2 := A.paddedQuotient_t2
    fold_continuous := A.physicalFold_continuous
    fold_surjective := A.physicalFold_surjective
    fold_proper := A.physicalFold_isProperMap
    fold_quotient := A.physicalFold_isQuotientMap
    quotient_exact := A.classOf_eq_iff_physicalFold
    whole_fold_native := by
      letI := A.quotientCharts
      letI := A.tuple.roundedCharts
      exact ⟨A.foldNativeDiffeomorph.contMDiff,A.foldNativeDiffeomorph.symm.contMDiff⟩
    whole_endpoint_native := by
      letI := A.quotientCharts
      letI := A.tuple.upper.charts
      exact ⟨A.wholeUpperNativeDiffeomorph.contMDiff,A.wholeUpperNativeDiffeomorph.symm.contMDiff⟩
    old_to_rounded := A.oldToRounded_nativeRegular
    old_to_quotient := A.oldToQuotient_nativeRegular
    old_to_upper := A.oldToUpper_nativeRegular
    old_image_inverse := by
      letI := A.tuple.lower.charts
      letI := A.oldImageCharts
      exact ⟨A.oldImageNativeDiffeomorph.contMDiff,A.oldImageNativeDiffeomorph.symm.contMDiff⟩
    old_upper_original_value := A.oldToUpper_value
    saddle_overlap := A.cell_old_whole_overlap
    whole_omega_compact := saddleOmega_isCompact A.tuple.epsilon A.tuple.signed.2.1
    whole_omega_convex := saddleOmega_convex A.tuple.epsilon A.tuple.signed.2.1
    whole_omega_disjoint := saddleOmega_disjoint A.tuple.epsilon A.tuple.signed.2.1
    whole_omega_target := fun h1 i => saddleOmega_chart_target f p A.tuple.chart A.tuple.epsilon
      A.tuple.radius (A.tuple.signedSaddle h1) i
    true_arcs := A.exists_trueAttachingArcs
    foot_continuous := A.saddlePhysicalFootHomotopy_continuous
    foot_zero := A.saddlePhysicalFootHomotopy_zero
    foot_fixes_arc := A.saddlePhysicalFootHomotopy_fixes_arc
    foot_one_in_arc := A.saddlePhysicalFootHomotopy_one_in_arc
    foot_one_original_level := A.saddlePhysicalFootHomotopy_one_f_value
    collar_native := A.trueOldCollar_nativeRegular
    collar_disjoint := A.trueOldCollar_disjoint
    collar_normal_value := A.trueOldCollar_f_value
    collar_boundary := A.trueOldCollar_boundary_iff
    collar_corner_inverse := by
      intro h1 i
      letI := A.trueOldCollarImageCharts h1 i
      exact ⟨(A.trueOldCollarNativeDiffeomorph h1 i).contMDiff,
        (A.trueOldCollarNativeDiffeomorph h1 i).symm.contMDiff⟩
    end_native_inverse := by
      intro h1 i
      letI := A.tuple.lower.charts
      letI : ChartedSpace HalfPlane (Old f p A.tuple.epsilon) := A.tuple.lower.charts
      exact ⟨(A.saddleEndNativeDiffeomorph h1 i).contMDiff,
        (A.saddleEndNativeDiffeomorph h1 i).symm.contMDiff⟩
    end_retained_piece := A.saddleEnd_piece_iff
    cap_true_circle := A.exists_trueAttachingCircle
    cap_annulus_inverse := by
      intro h2
      letI := A.tuple.roundedCharts
      exact ⟨(A.capAnnularNativeDiffeomorph h2).contMDiff,
        (A.capAnnularNativeDiffeomorph h2).symm.contMDiff⟩
    birth_disk_inverse := by
      intro h0
      letI := A.tuple.roundedCharts
      exact ⟨(A.birthDiskNativeDiffeomorph h0).contMDiff,
        (A.birthDiskNativeDiffeomorph h0).symm.contMDiff⟩
    birth_nonempty := A.birthDiskComponent_nonempty
    birth_compact := A.birthDiskComponent_compact
    birth_clopen := A.birthDiskSet_isClopen
    birth_connected := A.birthDiskSet_isConnected
    birth_component := A.birthDiskSet_eq_connectedComponent
    birth_actual_value := A.birthDiskNativeDiffeomorph_value }

/-- Complete actual raw principal; all one-step012 geometry is generated, not assumed. -/
theorem exists_complete_actual_single_critical_assembly (f : Scalar (S := S))
    (hBC : RelativeBoundaryConditions f) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) (Upper : ℝ) (hUpper : 0 < Upper) :
    ∃ A : SingleCriticalAssembly f hBC.1 p Upper, OneStepGeometry A := by
  obtain ⟨A⟩ := exists_actual_single_critical_assembly f hBC p hp hFinite hValues Upper hUpper
  exact ⟨A,A.oneStepGeometry⟩

/-- Complete oriented OUTPUT of the same physical assembly and endpoint maps. -/
def FullOrientedOneStep (A : SingleCriticalAssembly f hb p Upper)
    (o : OrientedAtlas S) (e : OpenPartialHomeomorph S HalfPlane) : Prop :=
  OneStepGeometry A ∧ OneStepOrientation A o e ∧
    (letI := A.tuple.lower.charts
     letI := A.quotientCharts
     PositiveNativeMap (A.tuple.lower.orientedAtlas o) (A.quotientOrientedAtlas o) A.oldToQuotient) ∧
    (letI := A.tuple.lower.charts
     letI := A.tuple.upper.charts
     PositiveNativeMap (A.tuple.lower.orientedAtlas o) (A.tuple.upper.orientedAtlas o) A.oldToUpper)

/-- ORIGINAL atlas → positive core BEFORE SAME transport → complete SAME geometry,
computed native orientations, whole maps and true attaching directions. -/
theorem exists_complete_actual_oriented_single_critical_assembly (o : OrientedAtlas S)
    (f : Scalar (S := S)) (hBC : RelativeBoundaryConditions f) (p : SurfaceInterior S)
    (hp : IsNondegenerateInteriorCriticalPoint f p) (hFinite : (criticalLocus f).Finite)
    (hValues : InjOn f (criticalLocus f)) (Upper : ℝ) (hUpper : 0 < Upper) :
    ∃ (A : SingleCriticalAssembly f hBC.1 p Upper) (e : OpenPartialHomeomorph S HalfPlane),
      FullOrientedOneStep A o e := by
  obtain ⟨A,e,hO⟩ := exists_actual_oriented_single_critical_assembly o f hBC p hp hFinite hValues Upper hUpper
  exact ⟨A,e,A.oneStepGeometry,hO,A.oldToQuotient_positive o,A.oldToUpper_positive o⟩

/-- Actual generated compact surface caller consumes the complete one-step principal. -/
theorem actual_compact_surface_complete_factory_caller :
    ∃ f : Scalar (S := S), ∃ hBC : RelativeBoundaryConditions f,
      ∃ hM : IsInteriorMorse f, ∃ hFinite : (criticalLocus f).Finite,
        ∃ hValues : InjOn f (criticalLocus f),
          ∀ (p : SurfaceInterior S), IsNondegenerateInteriorCriticalPoint f p →
            ∀ Upper : ℝ, 0 < Upper → ∃ A : SingleCriticalAssembly f hBC.1 p Upper, OneStepGeometry A := by
  obtain ⟨f,hBC,hM,hFinite,hValues⟩ := exists_relative_morse_distinct (S := S)
  exact ⟨f,hBC,hM,hFinite,hValues,fun p hp Upper hUpper =>
    exists_complete_actual_single_critical_assembly f hBC p hp hFinite hValues Upper hUpper⟩

/-- Actual compact disk birth caller consumes complete geometry for its proved index-zero assembly. -/
theorem actual_compact_disk_complete_birth_factory_caller (Upper : ℝ) (hUpper : 0 < Upper) :
    letI := StandardDiskManifold.diskChartedSpace
    letI : IsManifold boundaryModel ∞ StandardDiskManifold.Disk := StandardDiskManifold.disk_isManifold
    ∃ f : Scalar (S := StandardDiskManifold.Disk),
      ∃ hBC : RelativeBoundaryConditions f, ∃ hM : IsInteriorMorse f,
      ∃ hValues : InjOn f (criticalLocus f),
      ∃ p : SurfaceInterior StandardDiskManifold.Disk,
      ∃ hp : IsNondegenerateInteriorCriticalPoint f p,
      ∃ A : SingleCriticalAssembly f hBC.1 p Upper,
      ∃ h0 : A.tuple.index = 0, OneStepGeometry A ∧ Nonempty (A.BirthDiskComponent h0) := by
  letI : ChartedSpace HalfPlane StandardDiskManifold.Disk := StandardDiskManifold.diskChartedSpace
  letI : IsManifold boundaryModel ∞ StandardDiskManifold.Disk := StandardDiskManifold.disk_isManifold
  obtain ⟨f,hBC,hM,hValues,p,hp,A,h0,hNonempty⟩ := actual_compact_disk_birth_factory_caller Upper hUpper
  exact ⟨f,hBC,hM,hValues,p,hp,A,h0,A.oneStepGeometry,hNonempty⟩

/-- SAME collar inner face is the entire actual true attaching arc, including both endpoints. -/
theorem SingleCriticalAssembly.trueOldCollar_inner_trueArc
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) (y : J) :
    (A.trueOldCollar h1 i (y,face 0) : S) = (A.tuple.chart.symm (arcCoord A.tuple.epsilon i y) : S) :=
  uniformOldCollar_trueArc A.tuple.chart A.tuple.epsilon A.tuple.signed.2.1 i y

/-- The entire SAME outer face has exactly the actual epsilon/4 ORIGINAL OLD depth. -/
theorem SingleCriticalAssembly.trueOldCollar_outer_f_value
    (A : SingleCriticalAssembly f hb p Upper) (h1 : A.tuple.index = 1) (i : Fin 2) (y : J) :
    f (A.trueOldCollar h1 i (y,face 1) : S) = A.tuple.lower.value - A.tuple.epsilon / 4 := by
  rw [A.trueOldCollar_f_value h1 i,uniformOldCollarTime_outer]

/-- Generated compact relative Morse data genuinely consumes the full ORIGINAL
oriented one-step factory, uniformly at every actual interior critical point. -/
theorem actual_compact_oriented_surface_complete_factory_caller (o : OrientedAtlas S) :
    ∃ f : Scalar (S := S), ∃ hBC : RelativeBoundaryConditions f,
      ∃ hM : IsInteriorMorse f, ∃ hFinite : (criticalLocus f).Finite,
        ∃ hValues : InjOn f (criticalLocus f),
          ∀ (p : SurfaceInterior S), IsNondegenerateInteriorCriticalPoint f p →
            ∀ Upper : ℝ, 0 < Upper →
              ∃ (A : SingleCriticalAssembly f hBC.1 p Upper) (e : OpenPartialHomeomorph S HalfPlane),
                FullOrientedOneStep A o e := by
  obtain ⟨f,hBC,hM,hFinite,hValues⟩ := exists_relative_morse_distinct (S := S)
  exact ⟨f,hBC,hM,hFinite,hValues,fun p hp Upper hUpper =>
    exists_complete_actual_oriented_single_critical_assembly o f hBC p hp hFinite hValues Upper hUpper⟩
end KnotHolonomy.Geometry.SurfaceMorseHandleAssembly
