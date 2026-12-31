import KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Topology.OpenPartialHomeomorph.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold Module Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam
attribute [local instance] Classical.propDecidable
attribute [local instance] CompletionNormalQuotientLocalRegularity.ambientFiberBundle

run_cmd do let e ← IO.getStderr; e.putStrLn "B150:BEGIN:NOT_PASS"; e.flush

def seamSurface : ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool),
    Circle × Completion.SeamTime d → Completion.Surface d :=
  fun {K} d side => if side then Completion.outerSurfaceSeam d else Completion.innerSurfaceSeam d

theorem seamSurface_full_value :
    @seamSurface = (fun (K : Representative) (d : ImmersedDisk K) (side : Bool) =>
      if side then Completion.outerSurfaceSeam d else Completion.innerSurfaceSeam d) := rfl

def seamDiskMap : ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.SeamTime d), Model 2 → Completion.Ambient d :=
  fun {K} d side p z => (if side then Completion.outerSeam d else Completion.innerSeam d)
    (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (p.1,z),p.2)

theorem seamDiskMap_full_value :
    @seamDiskMap = (fun (K : Representative) (d : ImmersedDisk K) (side : Bool)
      (p : Circle × Completion.SeamTime d) (z : Model 2) =>
      (if side then Completion.outerSeam d else Completion.innerSeam d)
        (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (p.1,z),p.2)) := rfl

theorem seamDiskMap_zero : ∀ {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.SeamTime d),
    seamDiskMap d side p 0 = Completion.surfaceMap d (seamSurface d side p) := by
  intro K d side p
  cases side <;> simp [seamDiskMap, seamSurface, ASDGeometry.endKnot,
    CompletionSurfaceSmoothEmbedding.surfaceMap_outer_seam,
    CompletionSurfaceSmoothEmbedding.surfaceMap_inner_seam]

def seamNormalAmbient : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      (Model 2) →L[ℝ] TangentSpace (𝓡 4) (Completion.surfaceMap d (seamSurface d side p)) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p => Eq.mp (congrArg
      (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x)
      (seamDiskMap_zero d side p))
      (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (seamDiskMap d side p) (0 : Model 2))

theorem seamNormalAmbient_full_value :
    @seamNormalAmbient = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p => Eq.mp (congrArg
        (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x)
        (seamDiskMap_zero d side p))
        (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (seamDiskMap d side p) (0 : Model 2))) := rfl

def seamNormalAmbientTotal : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool), (Circle × Completion.SeamTime d) × Model 2 →
      CompletionNormalQuotientTopology.AmbientTotal d :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side w => Bundle.TotalSpace.mk' (Model 4) (seamSurface d side w.1)
      (seamNormalAmbient d side w.1 w.2)

theorem seamNormalAmbientTotal_full_value :
    @seamNormalAmbientTotal = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side w => Bundle.TotalSpace.mk' (Model 4) (seamSurface d side w.1)
        (seamNormalAmbient d side w.1 w.2)) := rfl

def seamNormalLift : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      (Model 2) →L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p => (CompletionNormalQuotientTransport.completedTangentImage d
      (seamSurface d side p)).mkQL.comp (seamNormalAmbient d side p)

theorem seamNormalLift_full_value :
    @seamNormalLift = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p => (CompletionNormalQuotientTransport.completedTangentImage d
        (seamSurface d side p)).mkQL.comp (seamNormalAmbient d side p)) := rfl

def chartSeamLift : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d), Circle × Completion.SeamTime d →
      (Model 2) →L[ℝ] (Model 2) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side a p => (CompletionNormalQuotientLocalFactory.localProjection d a
      (seamSurface d side p)).comp (seamNormalAmbient d side p)

theorem chartSeamLift_full_value :
    @chartSeamLift = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side a p => (CompletionNormalQuotientLocalFactory.localProjection d a
        (seamSurface d side p)).comp (seamNormalAmbient d side p)) := rfl

def chartSeamInverse : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d), Circle × Completion.SeamTime d →
      (Model 2) →L[ℝ] (Model 2) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side a p => ContinuousLinearMap.inverse (chartSeamLift d side a p)

theorem chartSeamInverse_full_value :
    @chartSeamInverse = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side a p => ContinuousLinearMap.inverse (chartSeamLift d side a p)) := rfl

def chartSeamInner : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d), Circle × Completion.SeamTime d →
      Model 2 → Model 2 → ℝ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side a p u v => inner ℝ (chartSeamInverse d side a p u) (chartSeamInverse d side a p v)

theorem chartSeamInner_full_value :
    @chartSeamInner = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side a p u v => inner ℝ (chartSeamInverse d side a p u) (chartSeamInverse d side a p v)) := rfl


def positiveToSeam : ∀ {K : Representative} (d : ImmersedDisk K),
    Completion.PositiveTime → Completion.SeamTime d :=
  fun {K} d t => ⟨t.val, lt_trans (neg_lt_zero.mpr (globalCollarWidth_properties d).1) t.property⟩

theorem positiveToSeam_full_value :
    @positiveToSeam = (fun (K : Representative) (d : ImmersedDisk K) t =>
      ⟨t.val, lt_trans (neg_lt_zero.mpr (globalCollarWidth_properties d).1) t.property⟩) := rfl

theorem seamSurface_positive : ∀ {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : Circle × Completion.PositiveTime),
    seamSurface d side (p.1, positiveToSeam d p.2) =
      CompletionNativeEndNormalMetric.endSurface d side p := by
  intro K d side p
  have ht : ¬ (p.2 : ℝ) ≤ 0 := not_le_of_gt p.2.property
  cases side <;> simp [seamSurface, positiveToSeam,
    CompletionNativeEndNormalMetric.endSurface, Completion.outerSurfaceSeam,
    Completion.innerSurfaceSeam, Completion.outerOpenSurfaceEnd,
    Completion.innerOpenSurfaceEnd, Completion.positiveTimeToEndTime, ht]

theorem seamDiskMap_positive : ∀ {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : Circle × Completion.PositiveTime),
    seamDiskMap d side (p.1, positiveToSeam d p.2) =
      CompletionNativeEndNormalMetric.endDiskMap d side p := by
  intro K d side p
  have ht : ¬ (p.2 : ℝ) ≤ 0 := not_le_of_gt p.2.property
  funext z
  cases side <;> simp [seamDiskMap, positiveToSeam,
    CompletionNativeEndNormalMetric.endDiskMap, ASDGeometry.openEndMap,
    Completion.outerSeam, Completion.innerSeam, Completion.outerOpenEnd,
    Completion.innerOpenEnd, Completion.positiveTimeToEndTime, ht]

def closedEnds : ∀ {K : Representative} (d : ImmersedDisk K), Set (Completion.Surface d) :=
  fun {K} d => Set.range (Completion.surfaceEnd d)

theorem closedEnds_full_value :
    @closedEnds = (fun (K : Representative) (d : ImmersedDisk K) =>
      Set.range (Completion.surfaceEnd d)) := rfl

def seamDomain : ∀ {K : Representative} (d : ImmersedDisk K), Set (Completion.Surface d) :=
  fun {K} d => Set.range (Completion.outerSurfaceSeam d) ∪ Set.range (Completion.innerSurfaceSeam d)

theorem seamDomain_full_value :
    @seamDomain = (fun (K : Representative) (d : ImmersedDisk K) =>
      Set.range (Completion.outerSurfaceSeam d) ∪ Set.range (Completion.innerSurfaceSeam d)) := rfl

theorem seamDomain_open : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    IsOpen (seamDomain d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  exact G.outerSurfaceSeam_openEmbedding.isOpen_range.union
    G.innerSurfaceSeam_openEmbedding.isOpen_range

theorem seamParameter_exists : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ s : {s : Completion.Surface d // s ∈ seamDomain d},
      ∃ w : Bool × (Circle × Completion.SeamTime d), seamSurface d w.1 w.2 = s.val := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s
  rcases s.property with h | h
  · obtain ⟨p, hp⟩ := h
    exact ⟨(true, p), by simpa [seamSurface] using hp⟩
  · obtain ⟨p, hp⟩ := h
    exact ⟨(false, p), by simpa [seamSurface] using hp⟩

def seamParameter : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ s : {s : Completion.Surface d // s ∈ seamDomain d},
      Bool × (Circle × Completion.SeamTime d) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun s => Classical.choose (seamParameter_exists d s)

theorem seamParameter_full_value :
    @seamParameter = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun s => Classical.choose (seamParameter_exists d s)) := rfl

theorem seamParameter_spec : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ s : {s : Completion.Surface d // s ∈ seamDomain d},
      seamSurface d (seamParameter d s).1 (seamParameter d s).2 = s.val := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s
  exact Classical.choose_spec (seamParameter_exists d s)


open KnotHolonomy.ProofExecution20261113.CompletionAttachTopology
open KnotHolonomy.ProofExecution20261113.CompletionSeamTopology
section SeamDisjoint
variable {K : Representative} (d : ImmersedDisk K)

private theorem core_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x : M) (p : A × Completion.EndTime) :
    Completion.core A x = Completion.endMap A p ↔
      x = p.1.val ∧ p.2 = Completion.endTimeZero := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · cases h
    · rcases h with ⟨a, ha, hp⟩
      have hx : x = a.val := Sum.inl.inj ha
      have hp' : p = (a, Completion.endTimeZero) := Sum.inr.inj hp
      subst p
      exact ⟨hx, rfl⟩
    · rcases h with ⟨a, ha, _⟩; cases ha
  · rintro ⟨hx, ht⟩
    rcases p with ⟨a, t⟩
    dsimp at hx ht
    subst x; subst t
    exact Completion.core_eq_end_zero A a

private theorem end_eq_end_iff {M : Type} [TopologicalSpace M] (A : Set M)
    (x y : A × Completion.EndTime) :
    Completion.endMap A x = Completion.endMap A y ↔ x = y := by
  constructor
  · intro h
    rcases (seamSetoid_iff M A _ _).mp (Quotient.exact h) with h | h | h
    · exact Sum.inr.inj h
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
    · rcases h with ⟨a, hleft, hright⟩; cases hleft
  · rintro rfl; rfl
/-- Both literal source collar images are disjoint by the original collar squares. -/
private theorem source_collar_ranges_disjoint :
    Disjoint (range (restrictedOuterSourceCollar d)) (range (restrictedInnerSourceCollar d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have he := congrArg (globalProperTransform d) hb
  rw [globalProperTransform_inner_collar, globalProperTransform_outer_collar] at he
  exact (Set.disjoint_left.mp (global_collar_ranges_disjoint d))
    ⟨(K a.1, a.2), rfl⟩ ⟨(unknotRepresentative b.1, b.2), he⟩

private theorem actual_seam_ranges_disjoint :
    Disjoint (range (Completion.outerSurfaceSeam d)) (range (Completion.innerSurfaceSeam d)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  by_cases ha : (a.2 : ℝ) ≤ 0
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSurfaceSeam, dif_pos ha, Completion.innerSurfaceSeam, dif_pos hb] at hab
      have he := ((completion_core_embeddings d).2.1.injective hab)
      exact (Set.disjoint_left.mp (source_collar_ranges_disjoint d))
        ⟨(a.1, Completion.compactSeamTime d a.2 ha), rfl⟩
        ⟨(b.1, Completion.compactSeamTime d b.2 hb), he⟩
    · simp only [Completion.outerSurfaceSeam, dif_pos ha, Completion.innerSurfaceSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.SourceBoundary d)
        (Completion.innerSourceBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.core (Completion.SourceBoundary d)
          (restrictedOuterSourceCollar d (a.1, Completion.compactSeamTime d a.2 ha)) at hab
      have ht := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab.symm |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge hb)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
  · by_cases hb : (b.2 : ℝ) ≤ 0
    · simp only [Completion.outerSurfaceSeam, dif_neg ha, Completion.innerSurfaceSeam, dif_pos hb] at hab
      change Completion.core (Completion.SourceBoundary d)
          (restrictedInnerSourceCollar d (b.1, Completion.compactSeamTime d b.2 hb)) =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have ht := (core_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab |>.2
      have ht' := congrArg Subtype.val ht
      exact (not_le_of_gt (lt_of_not_ge ha)) (by simpa [Completion.endTimeZero] using le_of_eq ht')
    · simp only [Completion.outerSurfaceSeam, dif_neg ha, Completion.innerSurfaceSeam, dif_neg hb] at hab
      change Completion.endMap (Completion.SourceBoundary d)
          (Completion.innerSourceBoundary d b.1, ⟨(b.2 : ℝ), le_of_lt (lt_of_not_ge hb)⟩) =
        Completion.endMap (Completion.SourceBoundary d)
          (Completion.outerSourceBoundary d a.1, ⟨(a.2 : ℝ), le_of_lt (lt_of_not_ge ha)⟩) at hab
      have he := (end_eq_end_iff (Completion.SourceBoundary d) _ _).mp hab
      have hs := congrArg (fun p : Completion.SourceBoundary d × Completion.EndTime => p.1.val) he
      exact (Set.disjoint_left.mp (source_collar_ranges_disjoint d))
        ⟨(a.1, globalCollarTimeZero d), restrictedOuterSourceCollar_zero d a.1⟩
        ⟨(b.1, globalCollarTimeZero d), by
          simpa [Completion.outerSourceBoundary, Completion.innerSourceBoundary,
            restrictedInnerSourceCollar_zero] using hs⟩

end SeamDisjoint

theorem seam_ranges_disjoint : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    Disjoint (Set.range (seamSurface d true)) (Set.range (seamSurface d false)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  simpa [seamSurface] using actual_seam_ranges_disjoint d

theorem seamSurface_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ side : Bool, ContMDiff Completion.surfaceEndModel (𝓡 2) ∞ (seamSurface d side) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side
  cases side with
  | false => exact G.innerSurfaceSeam_immersion.contMDiff
  | true => exact G.outerSurfaceSeam_immersion.contMDiff

theorem seamDiskMap_uncurry_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ side : Bool, ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4) ∞
      (Function.uncurry (seamDiskMap d side)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side
  have hTube : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 3) ∞
      (fun w : (Circle × Completion.SeamTime d) × Model 2 =>
        KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (w.1.1, w.2)) :=
    (KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)).comp
      ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hInput : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel ∞
      (fun w : (Circle × Completion.SeamTime d) × Model 2 =>
        (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (w.1.1, w.2), w.1.2)) :=
    hTube.prodMk (contMDiff_snd.comp contMDiff_fst)
  cases side with
  | false => exact G.innerSeam_immersion.contMDiff.comp hInput
  | true => exact G.outerSeam_immersion.contMDiff.comp hInput

set_option backward.isDefEq.respectTransparency false

private def seamKnotTime {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.SeamTime d) :=
  (ASDGeometry.endKnot (K := K) side p.1, p.2)

private theorem seamKnotTime_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff Completion.surfaceEndModel Completion.ambientEndModel ∞ (seamKnotTime (K := K) d side) := by
  exact ((ASDGeometry.endKnot (K := K) side).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

private theorem surfaceMap_seamSurface {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : Circle × Completion.SeamTime d) :
    Completion.surfaceMap d (seamSurface d side p) =
      (if side then Completion.outerSeam d else Completion.innerSeam d) (seamKnotTime (K := K) d side p) := by
  cases side <;> simp [seamSurface, seamKnotTime, ASDGeometry.endKnot,
    CompletionSurfaceSmoothEmbedding.surfaceMap_outer_seam,
    CompletionSurfaceSmoothEmbedding.surfaceMap_inner_seam]

-- The algebraic splitting used below is a proved helper, not an extra input
-- to any public metric declaration. Its actual hypotheses must be discharged
-- by the native end differential and the actual completed tangent image.
private theorem splitQuotient_bijective
    {A B C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (f : A × B →ₗ[ℝ] C) (hf : Function.Bijective f) (S : Submodule ℝ C)
    (hS : ∀ c, c ∈ S ↔ ∃ a : A, f (a, 0) = c) :
    Function.Bijective (fun b : B => S.mkQ (f (0, b))) := by
  constructor
  · intro u v huv
    apply sub_eq_zero.mp
    change S.mkQ (f (0, u)) = S.mkQ (f (0, v)) at huv
    have hp : ((0 : A), u - v) = ((0 : A), u) - ((0 : A), v) := by simp
    have hq : S.mkQ (f (0, u - v)) = 0 := by
      calc
        S.mkQ (f (0, u - v)) = S.mkQ (f ((0, u) - (0, v))) :=
          congrArg (fun x : A × B => S.mkQ (f x)) hp
        _ = 0 := by simp only [map_sub, huv, sub_self]
    have hm : f (0, u - v) ∈ S := by
      exact (Submodule.Quotient.mk_eq_zero S).mp hq
    obtain ⟨a, ha⟩ := (hS _).mp hm
    have he : (a, (0 : B)) = (0, u - v) := hf.1 ha
    have hb := congrArg Prod.snd he
    simpa using hb.symm
  · intro q
    obtain ⟨c, rfl⟩ := S.mkQ_surjective q
    obtain ⟨⟨a, b⟩, rfl⟩ := hf.2 c
    have hs : f (a, 0) ∈ S := (hS _).mpr ⟨a, rfl⟩
    have hz : S.mkQ (f (a, 0)) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hs
    refine ⟨b, ?_⟩
    calc
      S.mkQ (f (0, b)) = S.mkQ (f (a, 0)) + S.mkQ (f (0, b)) := by rw [hz, zero_add]
      _ = S.mkQ (f (a, b)) := by rw [← map_add, ← map_add]; simp

private theorem chartSeamLift_smoothOn_of_total :
    ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
        ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞ (seamNormalAmbientTotal d side) →
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartSeamLift d side a)
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a ht
  have hv : ∀ v : Model 2,
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, Model 2) ∞
        (fun p => chartSeamLift d side a p v)
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
    intro v
    have hin : ContMDiffOn Completion.surfaceEndModel ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞
        (fun p => seamNormalAmbientTotal d side (p, v))
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
      (ht.comp (contMDiff_id.prodMk (contMDiff_const (c := v)))).contMDiffOn
    exact (contMDiff_snd.comp_contMDiffOn
      (CompletionNormalQuotientLocalRegularity.localProjectionTotal_smoothOn d a)).comp hin
      (fun _ hp => hp)
  have hc : ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, Fin 2 → Model 2) ∞
      (fun p i => chartSeamLift d side a p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
      ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    contMDiffOn_pi_space.mpr (fun i => hv ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i))
  exact (CompletionNormalVectorBundle.columnAssembly.toContinuousLinearMap.contMDiff.comp_contMDiffOn hc).congr
    (fun p _ => (CompletionNormalVectorBundle.columnAssembly_reconstruct (chartSeamLift d side a p)).symm)


private theorem seamSurfaceRange : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      LinearMap.range (mfderiv Completion.surfaceEndModel (𝓡 4)
        (((if side then Completion.outerSeam d else Completion.innerSeam d)) ∘ (seamKnotTime (K := K) d side)) p).toLinearMap =
        CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  let B := mfderiv Completion.surfaceEndModel (𝓡 2) (seamSurface d side) p
  have hi : Function.Injective B := by
    cases side with
    | false => exact G.innerSurfaceSeam_immersion.mfderiv_injective (by simp) p
    | true => exact G.outerSurfaceSeam_immersion.mfderiv_injective (by simp) p
  have hd : Module.finrank ℝ (TangentSpace Completion.surfaceEndModel p) =
      Module.finrank ℝ (TangentSpace (𝓡 2) (seamSurface d side p)) := by
    change Module.finrank ℝ (Model 1 × ℝ) = Module.finrank ℝ (Model 2)
    simp [Model, Module.finrank_prod, finrank_euclideanSpace_fin]
  have hb : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  have hs : Completion.surfaceMap d ∘ seamSurface d side =
      (if side then Completion.outerSeam d else Completion.innerSeam d) ∘ seamKnotTime (K := K) d side := by
    funext x
    exact surfaceMap_seamSurface d side x
  have h1 := mfderiv_comp p
    ((G.surfaceEmbedding.contMDiff (seamSurface d side p)).mdifferentiableAt (by simp))
    (((seamSurface_smooth d side) p).mdifferentiableAt (by simp))
  rw [hs] at h1
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨B w, ?_⟩
    exact (congrArg (fun f => f w) h1).symm
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hb z
    refine ⟨w, ?_⟩
    exact congrArg (fun f => f w) h1


private def seamTubeTime {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (w : (Circle × Completion.SeamTime d) × Model 2) : UnitS3 × Completion.SeamTime d :=
  (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side) (w.1.1, w.2), w.1.2)

private theorem seamTubeTime_smooth {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel ∞
      (seamTubeTime (K := K) d side) := by
  exact ((KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)).comp
    ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_fst)

private theorem seamTubeTime_mfderiv_apply {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.SeamTime d)
    (u : TangentSpace (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (p, 0)) :
    mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel
      (seamTubeTime (K := K) d side) (p, 0) u =
    (mfderiv KnotHolonomy.Family.KnotTubeMap.sourceModel (𝓡 3)
      (KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side))
      (p.1, 0) (u.1.1, u.2), u.1.2) := by
  let coord : (Circle × Completion.SeamTime d) × Model 2 → Circle × Model 2 :=
    fun w => (w.1.1, w.2)
  let clock : (Circle × Completion.SeamTime d) × Model 2 → Completion.SeamTime d :=
    fun w => w.1.2
  have hc : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      KnotHolonomy.Family.KnotTubeMap.sourceModel ∞ coord :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have ht : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, ℝ) ∞ clock :=
    contMDiff_snd.comp contMDiff_fst
  have htube := KnotHolonomy.Family.KnotTubeMap.tubeMap_contMDiff (ASDGeometry.endKnot (K := K) side)
  have hfirst := (htube.comp hc).mdifferentiableAt (x := (p, 0)) (by simp)
  have htime := ht.mdifferentiableAt (x := (p, 0)) (by simp)
  change mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel
    (fun w => (((KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side)) ∘ coord) w, clock w)) (p, 0) u = _
  rw [mfderiv_prodMk hfirst htime]
  change ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 3)
      ((KnotHolonomy.Family.KnotTubeMap.tubeMap (ASDGeometry.endKnot (K := K) side)) ∘ coord) (p, 0)) u,
    (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, ℝ) clock (p, 0)) u) = _
  apply Prod.ext
  · rw [mfderiv_comp (p, 0) ((htube (p.1, 0)).mdifferentiableAt (by simp))
      ((hc (p, 0)).mdifferentiableAt (by simp))]
    have hc1 := (contMDiff_fst.comp contMDiff_fst : ContMDiff
      (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 1) ∞
      (fun w : (Circle × Completion.SeamTime d) × Model 2 => w.1.1)).mdifferentiableAt (x := (p, 0)) (by simp)
    have hc2 := (contMDiff_snd : ContMDiff
      (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, Model 2) ∞
      (fun w : (Circle × Completion.SeamTime d) × Model 2 => w.2)).mdifferentiableAt (x := (p, 0)) (by simp)
    change (mfderiv KnotHolonomy.Family.KnotTubeMap.sourceModel (𝓡 3) _ (p.1, 0))
      ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) KnotHolonomy.Family.KnotTubeMap.sourceModel coord (p, 0)) u) = _
    congr 1
    change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) KnotHolonomy.Family.KnotTubeMap.sourceModel
      (fun w : (Circle × Completion.SeamTime d) × Model 2 =>
        (((Prod.fst : Circle × Completion.SeamTime d → Circle) ∘ Prod.fst) w, Prod.snd w)) (p, 0)) u = _
    rw [mfderiv_prodMk hc1 hc2]
    simp only [ContinuousLinearMap.prod_apply, mfderiv_snd]
    rw [mfderiv_comp (p, 0) (mdifferentiableAt_fst) (mdifferentiableAt_fst)]
    simp [mfderiv_fst]
    rfl
  · change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) 𝓘(ℝ, ℝ)
      ((Prod.snd : Circle × Completion.SeamTime d → Completion.SeamTime d) ∘ Prod.fst) (p, 0)) u = _
    rw [mfderiv_comp (p, 0) mdifferentiableAt_snd mdifferentiableAt_fst]
    simp only [mfderiv_fst, mfderiv_snd, ContinuousLinearMap.comp_apply]
    change u.1.2 = u.1.2
    rfl

private theorem seamDiskMap_uncurry_factor {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    Function.uncurry (seamDiskMap d side) = (if side then Completion.outerSeam d else Completion.innerSeam d) ∘ seamTubeTime (K := K) d side := rfl

private theorem seamTubeTime_mfderiv_injective {K : Representative} (d : ImmersedDisk K) (side : Bool)
    (p : Circle × Completion.SeamTime d) :
    Function.Injective (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) Completion.ambientEndModel
      (seamTubeTime (K := K) d side) (p, 0)) := by
  intro u v huv
  have ht := congrArg Prod.fst huv
  have hc := congrArg Prod.snd huv
  rw [seamTubeTime_mfderiv_apply, seamTubeTime_mfderiv_apply] at ht hc
  have hnormal := (KnotHolonomy.Family.KnotTubeMap.tubeMap_mfderiv_zero_bijective
    (ASDGeometry.endKnot (K := K) side) p.1).1 ht
  change ((u.1.1, u.1.2), u.2) = ((v.1.1, v.1.2), v.2)
  exact Prod.ext (Prod.ext (congrArg (fun x : Model 1 × Model 2 => x.1) hnormal) hc)
    (congrArg (fun x : Model 1 × Model 2 => x.2) hnormal)

private theorem seamDiskMap_total_mfderiv_bijective : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      Function.Bijective (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (seamDiskMap d side)) (p, 0)) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  have hs : ContMDiff Completion.ambientEndModel (𝓡 4) ∞ ((if side then Completion.outerSeam d else Completion.innerSeam d)) := by
    cases side with
    | false => exact G.innerSeam_immersion.contMDiff
    | true => exact G.outerSeam_immersion.contMDiff
  have hi : Function.Injective (mfderiv Completion.ambientEndModel (𝓡 4)
      ((if side then Completion.outerSeam d else Completion.innerSeam d)) (seamTubeTime (K := K) d side (p, 0))) := by
    cases side with
    | false => exact G.innerSeam_immersion.mfderiv_injective (by simp) _
    | true => exact G.outerSeam_immersion.mfderiv_injective (by simp) _
  have hc := mfderiv_comp (p, 0)
    ((hs (seamTubeTime (K := K) d side (p, 0))).mdifferentiableAt (by simp))
    (((seamTubeTime_smooth (K := K) d side) (p, 0)).mdifferentiableAt (by simp))
  rw [← seamDiskMap_uncurry_factor d side] at hc
  have hf : Function.Injective (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
      (Function.uncurry (seamDiskMap d side)) (p, 0)) := by
    rw [hc]
    exact hi.comp (seamTubeTime_mfderiv_injective d side p)
  have hd : Module.finrank ℝ (TangentSpace (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (p, (0 : Model 2))) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (seamDiskMap d side p 0)) := by
    change Module.finrank ℝ ((Model 1 × ℝ) × Model 2) = Module.finrank ℝ (Model 4)
    simp [Model, Module.finrank_prod, finrank_euclideanSpace_fin]
  exact ⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hf⟩

private theorem seamNormalAmbient_vertical : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (v : Model 2),
      mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (seamDiskMap d side)) (p, 0) (0, v) = seamNormalAmbient d side p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p v
  have hf := ((seamDiskMap_uncurry_smooth d side) (p, 0)).mdifferentiableAt (by simp)
  have h := mfderiv_prod_eq_add_apply (I := Completion.surfaceEndModel) (I' := 𝓘(ℝ, Model 2)) (I'' := 𝓡 4) (v := (0, v)) hf
  have hz : (mfderiv Completion.surfaceEndModel (𝓡 4)
      (fun q : Circle × Completion.SeamTime d => seamDiskMap d side q 0) p) 0 = 0 := map_zero _
  dsimp only [Function.uncurry, Prod.fst, Prod.snd] at h
  rw [hz, zero_add] at h
  change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
    (Function.uncurry (seamDiskMap d side)) (p, 0)) (0, v) =
    (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (seamDiskMap d side p) (0 : Model 2)) v at h
  change (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
    (Function.uncurry (seamDiskMap d side)) (p, 0)) (0, v) =
    (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (seamDiskMap d side p) (0 : Model 2)) v
  exact h

private theorem seamNormalAmbient_horizontal : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d)
      (a : TangentSpace Completion.surfaceEndModel p),
      mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (seamDiskMap d side)) (p, 0) (a, 0) =
      mfderiv Completion.surfaceEndModel (𝓡 4)
        (Completion.surfaceMap d ∘ seamSurface d side) p a := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p a
  have hf := ((seamDiskMap_uncurry_smooth d side) (p, 0)).mdifferentiableAt (by simp)
  have hs : (fun q : Circle × Completion.SeamTime d => seamDiskMap d side q 0) = Completion.surfaceMap d ∘ seamSurface d side := by
    funext q
    exact seamDiskMap_zero d side q
  have h := mfderiv_prod_eq_add_apply (I := Completion.surfaceEndModel) (I' := 𝓘(ℝ, Model 2)) (I'' := 𝓡 4) (v := (a, 0)) hf
  have hz : (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) (seamDiskMap d side p) (0 : Model 2)) 0 = 0 := map_zero _
  dsimp only [Function.uncurry, Prod.fst, Prod.snd] at h
  rw [hz, add_zero] at h
  rw [hs] at h
  exact h

private theorem seamNormalHorizontalRange : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) c,
      c ∈ CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p) ↔
        ∃ a : TangentSpace Completion.surfaceEndModel p,
          mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
            (Function.uncurry (seamDiskMap d side)) (p, 0) (a, 0) = c := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p c
  have hs : Completion.surfaceMap d ∘ seamSurface d side =
      (if side then Completion.outerSeam d else Completion.innerSeam d) ∘ seamKnotTime (K := K) d side := by
    funext x
    exact surfaceMap_seamSurface d side x
  rw [← seamSurfaceRange d side p]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩
  · rw [seamNormalAmbient_horizontal, hs]
    exact ha
  · rw [seamNormalAmbient_horizontal, hs] at ha
    exact ha

private theorem seamNormalLift_bijective_of_total : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      let D := mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (seamDiskMap d side)) (p, 0);
      Function.Bijective D →
      (∀ c, c ∈ CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p) ↔
        ∃ a : TangentSpace Completion.surfaceEndModel p, D (a, 0) = c) →
      Function.Bijective (seamNormalLift d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p hbij hrange
  have h := splitQuotient_bijective
    (mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
      (Function.uncurry (seamDiskMap d side)) (p, 0)).toLinearMap hbij
    (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)) hrange
  have heq : (fun v : Model 2 => seamNormalLift d side p v) =
      (fun v : Model 2 => (CompletionNormalQuotientTransport.completedTangentImage d
        (seamSurface d side p)).mkQ ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
          (Function.uncurry (seamDiskMap d side)) (p, 0)) (0, v))) := by
    funext v
    change (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)).mkQ
      (seamNormalAmbient d side p v) = _
    rw [seamNormalAmbient_vertical]
  change Function.Bijective (fun v : Model 2 =>
    (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)).mkQ
      ((mfderiv (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (seamDiskMap d side)) (p, 0)) (0, v))) at h
  rw [← heq] at h
  exact h

theorem seamNormalLift_bijective : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      Function.Bijective (seamNormalLift d side p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  exact seamNormalLift_bijective_of_total d side p (seamDiskMap_total_mfderiv_bijective d side p)
    (seamNormalHorizontalRange d side p)


def seamNormalFrame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      (Model 2) ≃L[ℝ] CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p =>
      letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p) :
        Set (TangentSpace (𝓡 4) (Completion.surfaceMap d (seamSurface d side p)))) :=
          (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)).closed_of_finiteDimensional
      (LinearEquiv.ofBijective (seamNormalLift d side p).toLinearMap
        (seamNormalLift_bijective d side p)).toContinuousLinearEquiv

theorem seamNormalFrame_full_value :
    @seamNormalFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p =>
        letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p) :
          Set (TangentSpace (𝓡 4) (Completion.surfaceMap d (seamSurface d side p)))) :=
            (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)).closed_of_finiteDimensional
        (LinearEquiv.ofBijective (seamNormalLift d side p).toLinearMap
          (seamNormalLift_bijective d side p)).toContinuousLinearEquiv) := rfl

def seamFiberInner : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d),
      CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p) →
      CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p) → ℝ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p u v => inner ℝ ((seamNormalFrame d side p).symm u) ((seamNormalFrame d side p).symm v)

theorem seamFiberInner_full_value :
    @seamFiberInner = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p u v => inner ℝ ((seamNormalFrame d side p).symm u) ((seamNormalFrame d side p).symm v)) := rfl

def chartSeamFrame : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (a : Completion.Surface d)
      (hp : seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
      (Model 2) ≃L[ℝ] (Model 2) :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    fun side p a hp => (seamNormalFrame d side p).trans
      (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp)

theorem chartSeamFrame_full_value :
    @chartSeamFrame = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      fun side p a hp => (seamNormalFrame d side p).trans
        (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp)) := rfl

theorem seamNormalFrame_apply : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (v : Model 2),
      seamNormalFrame d side p v = seamNormalLift d side p v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p v
  rfl

theorem seamFiberInner_native : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (u v : Model 2),
      seamFiberInner d side p (seamNormalFrame d side p u) (seamNormalFrame d side p v) = inner ℝ u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v
  simp [seamFiberInner]

theorem seamFiberInner_symmetric : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p)),
      seamFiberInner d side p u v = seamFiberInner d side p v u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v
  exact real_inner_comm _ _

theorem seamFiberInner_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (v : CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p)),
      v ≠ 0 → 0 < seamFiberInner d side p v v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p v hv
  apply real_inner_self_pos.mpr
  intro hzero
  apply hv
  exact (seamNormalFrame d side p).symm.injective (by simpa using hzero)

theorem seamFiberInner_add_left : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (u v w : CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p)),
      seamFiberInner d side p (u + v) w = seamFiberInner d side p u w + seamFiberInner d side p v w := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v w
  simp only [seamFiberInner, map_add, inner_add_left]

theorem seamFiberInner_smul_left : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (r : ℝ) (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d (seamSurface d side p)),
      seamFiberInner d side p (r • u) v = r * seamFiberInner d side p u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p r u v
  simp only [seamFiberInner, map_smul, real_inner_smul_left]

theorem seamFiberInner_chart_formula : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (a : Completion.Surface d)
      (hp : seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a) (u v : Model 2),
      seamFiberInner d side p
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp).symm u)
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp).symm v) =
      inner ℝ ((chartSeamFrame d side p a hp).symm u) ((chartSeamFrame d side p a hp).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p a hp u v
  rfl

theorem chartSeamLift_actual : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d) (p : Circle × Completion.SeamTime d)
      (hp : seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a),
      chartSeamLift d side a p = (chartSeamFrame d side p a hp).toContinuousLinearMap := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a p hp
  apply ContinuousLinearMap.ext
  intro v
  change (CompletionNormalQuotientLocalFactory.localProjection d a (seamSurface d side p))
      (seamNormalAmbient d side p v) =
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp)
      (seamNormalFrame d side p v)
  rw [seamNormalFrame_apply]
  change (CompletionNormalQuotientLocalFactory.localProjection d a (seamSurface d side p))
      (seamNormalAmbient d side p v) =
    (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp)
      ((CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)).mkQ
        (seamNormalAmbient d side p v))
  exact (CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ d a (seamSurface d side p) hp _).symm

theorem seamFiberInner_overlap : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (a b : Completion.Surface d)
      (ha : seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a)
      (hb : seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d b) (u v : Model 2),
      let T := CompletionNormalVectorBundle.rawTransition d a b (seamSurface d side p);
      inner ℝ ((chartSeamFrame d side p b hb).symm (T u)) ((chartSeamFrame d side p b hb).symm (T v)) =
        inner ℝ ((chartSeamFrame d side p a ha).symm u) ((chartSeamFrame d side p a ha).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p a b ha hb u v
  have htrans : ∀ x : Model 2,
      CompletionNormalVectorBundle.rawTransition d a b (seamSurface d side p) x =
        CompletionNormalQuotientLocalFactory.localFiberEquiv d b (seamSurface d side p) hb
          ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) ha).symm x) := by
    intro x
    have hq : (CompletionNormalQuotientTransport.completedTangentImage d (seamSurface d side p)).mkQ
        (CompletionNormalQuotientLocalFactory.localLift d a (seamSurface d side p) x) =
        (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) ha).symm x := by
      apply (CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) ha).injective
      rw [CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ,
        CompletionNormalQuotientLocalFactory.localProjection_lift d a (seamSurface d side p) ha]
      simp
    change CompletionNormalQuotientLocalFactory.localProjection d b (seamSurface d side p)
      (CompletionNormalQuotientLocalFactory.localLift d a (seamSurface d side p) x) = _
    rw [← CompletionNormalQuotientLocalFactory.localFiberEquiv_mkQ d b (seamSurface d side p) hb,
      hq]
  rw [htrans u, htrans v]
  simp [chartSeamFrame]

theorem chartSeamInner_actual : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d) (p : Circle × Completion.SeamTime d)
      (hp : seamSurface d side p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a) (u v : Model 2),
      chartSeamInner d side a p u v = seamFiberInner d side p
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp).symm u)
        ((CompletionNormalQuotientLocalFactory.localFiberEquiv d a (seamSurface d side p) hp).symm v) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a p hp u v
  rw [seamFiberInner_chart_formula d side p a hp]
  simp only [chartSeamInner, chartSeamInverse, chartSeamLift_actual d side a p hp,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe]

private theorem chartSeamInverse_smoothOn_of_lift : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartSeamLift d side a)
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) →
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartSeamInverse d side a)
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a hl p hp
  have hU : IsOpen ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage (seamSurface_smooth d side).continuous
  have hlp := hl.contMDiffAt (hU.mem_nhds hp)
  have hi : ContMDiffAt 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
      ContinuousLinearMap.inverse (chartSeamLift d side a p) := by
    rw [chartSeamLift_actual d side a p hp]
    exact (contDiffAt_map_inverse (chartSeamFrame d side p a hp)).contMDiffAt
  exact (hi.comp p hlp).contMDiffWithinAt

private theorem chartSeamInner_smoothOn_of_inverse : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartSeamInverse d side a)
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) →
      ∀ u v : Model 2, ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun p => chartSeamInner d side a p u v)
        ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a hi u v
  have hu := hi.clm_apply (contMDiff_const (c := u)).contMDiffOn
  have hv := hi.clm_apply (contMDiff_const (c := v)).contMDiffOn
  exact (((innerSL ℝ (E := Model 2)).contDiff.contMDiff.comp_contMDiffOn hu).clm_apply hv)

private def seamVerticalTangent {K : Representative} (d : ImmersedDisk K)
    (w : (Circle × Completion.SeamTime d) × Model 2) :
    TangentBundle (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((Circle × Completion.SeamTime d) × Model 2) :=
  ⟨(w.1, 0), (0, w.2)⟩

private theorem seamVerticalTangent_smooth {K : Representative} (d : ImmersedDisk K) :
    ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)).prod 𝓘(ℝ, (Model 1 × ℝ) × Model 2)) ∞
      (seamVerticalTangent d) := by
  have h0 : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 1 × ℝ)) ∞
      (fun w : (Circle × Completion.SeamTime d) × Model 2 =>
        (Bundle.zeroSection (Model 1 × ℝ) (TangentSpace Completion.surfaceEndModel)) w.1) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace Completion.surfaceEndModel)).comp contMDiff_fst
  have h1 : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞
      (fun w : (Circle × Completion.SeamTime d) × Model 2 =>
        (⟨(0 : Model 2), w.2⟩ : TangentBundle 𝓘(ℝ, Model 2) (Model 2))) := by
    have hf : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
        (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞
        (fun w : (Circle × Completion.SeamTime d) × Model 2 => ((0 : Model 2), w.2)) :=
      (contMDiff_const (c := (0 : Model 2))).prodMk contMDiff_snd
    have hf' : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
        𝓘(ℝ, Model 2 × Model 2) ∞
        (fun w : (Circle × Completion.SeamTime d) × Model 2 => ((0 : Model 2), w.2)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hf
    change ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      (𝓘(ℝ, Model 2).prod 𝓘(ℝ, Model 2)) ∞
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Model 2)).symm ∘
        (fun w : (Circle × Completion.SeamTime d) × Model 2 => ((0 : Model 2), w.2)))
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Model 2))).comp hf'
  change ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
    ((Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)).prod 𝓘(ℝ, (Model 1 × ℝ) × Model 2)) ∞
    ((equivTangentBundleProd Completion.surfaceEndModel (Circle × Completion.SeamTime d)
      𝓘(ℝ, Model 2) (Model 2)).symm ∘
      (fun w : (Circle × Completion.SeamTime d) × Model 2 =>
        ((Bundle.zeroSection (Model 1 × ℝ) (TangentSpace Completion.surfaceEndModel)) w.1,
        (⟨(0 : Model 2), w.2⟩ : TangentBundle 𝓘(ℝ, Model 2) (Model 2)))))
  exact contMDiff_equivTangentBundleProd_symm.comp (h0.prodMk h1)

theorem seamNormalAmbientTotal_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ side : Bool, ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((𝓡 2).prod 𝓘(ℝ, Model 4)) ∞ (seamNormalAmbientTotal d side) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side
  have ht : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun w => tangentMap (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
        (Function.uncurry (seamDiskMap d side)) (seamVerticalTangent d w)) :=
    ((seamDiskMap_uncurry_smooth d side).contMDiff_tangentMap (by simp)).comp (seamVerticalTangent_smooth d)
  have heq : ∀ w : (Circle × Completion.SeamTime d) × Model 2,
      Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d) (seamNormalAmbientTotal d side w) =
        tangentMap (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2)) (𝓡 4)
          (Function.uncurry (seamDiskMap d side)) (seamVerticalTangent d w) := by
    intro w
    apply Bundle.TotalSpace.ext
    · exact (seamDiskMap_zero d side w.1).symm
    · apply heq_of_eq
      exact (seamNormalAmbient_vertical d side w.1 w.2).symm
  have hlift : ContMDiff (Completion.surfaceEndModel.prod 𝓘(ℝ, Model 2))
      ((𝓡 4).prod 𝓘(ℝ, Model 4)) ∞
      (fun w => Bundle.Pullback.lift (CompletionNormalQuotientTopology.normalBaseMap d)
        (seamNormalAmbientTotal d side w)) := by
    convert ht using 1
    funext w
    exact heq w
  intro w
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨(seamSurface_smooth d side).contMDiffAt.comp w contMDiffAt_fst, ?_⟩
  exact (Bundle.contMDiffAt_totalSpace.mp (hlift w)).2

theorem chartSeamLift_smoothOn : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartSeamLift d side a) ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a
  exact chartSeamLift_smoothOn_of_total d side a (seamNormalAmbientTotal_smooth d side)

theorem chartSeamInverse_smoothOn : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, (Model 2) →L[ℝ] (Model 2)) ∞
        (chartSeamInverse d side a) ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a
  exact chartSeamInverse_smoothOn_of_lift d side a (chartSeamLift_smoothOn d side a)

theorem chartSeamInner_smoothOn : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    ∀ (side : Bool) (a : Completion.Surface d) (u v : Model 2),
      ContMDiffOn Completion.surfaceEndModel 𝓘(ℝ, ℝ) ∞
        (fun p => chartSeamInner d side a p u v) ((seamSurface d side) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side a u v
  exact chartSeamInner_smoothOn_of_inverse d side a (chartSeamInverse_smoothOn d side a) u v



universe u

private theorem source_boundary_cover {K : Representative} (d : ImmersedDisk K) :
    ∀ a : Completion.SourceBoundary d,
      a ∈ range (Completion.outerSourceBoundary d) ∨ a ∈ range (Completion.innerSourceBoundary d) := by
  intro a
  have ha := a.property
  change a.val ∈ (𝓡∂ 2).boundary (PuncturedSource d) at ha
  rw [← source_boundary_parametrizations] at ha
  rcases ha with ⟨s, hs⟩ | ⟨s, hs⟩
  · left; refine ⟨s, ?_⟩
    exact Subtype.ext hs
  · right; refine ⟨s, ?_⟩
    exact Subtype.ext hs

private def signedSeam {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (p : S × Completion.SeamTime d) : Completion.Attach M A :=
  if h : (p.2 : ℝ) ≤ 0 then
    Completion.core A (C (p.1, Completion.compactSeamTime d p.2 h))
  else Completion.endMap A (b p.1, ⟨(p.2 : ℝ), le_of_lt (lt_of_not_ge h)⟩)


private def seamEndTime {K : Representative} (d : ImmersedDisk K)
    (t : Completion.EndTime) : Completion.SeamTime d :=
  ⟨(t : ℝ), by
    have hw := (globalCollarWidth_properties d).1
    have ht := t.property
    change 0 ≤ (t : ℝ) at ht
    change -globalCollarWidth d < (t : ℝ)
    linarith⟩


private theorem signedSeam_end {K : Representative} (d : ImmersedDisk K)
    {S M : Type u} (A : Set M)
    (C : S × CollarTime (globalCollarWidth d) → M) (b : S → A)
    (hzero : ∀ s, C (s, globalCollarTimeZero d) = (b s).val)
    (p : S × Completion.EndTime) :
    signedSeam d A C b (p.1, seamEndTime d p.2) = Completion.endMap A (b p.1, p.2) := by
  by_cases ht : (p.2 : ℝ) = 0
  · have hz : p.2 = Completion.endTimeZero := Subtype.ext ht
    have hc : Completion.compactSeamTime d (seamEndTime d p.2) (by change (p.2 : ℝ) ≤ 0; rw [ht]) =
        globalCollarTimeZero d := Subtype.ext (by change -(p.2 : ℝ) = 0; rw [ht]; simp)
    have hp : ((seamEndTime d p.2 : Completion.SeamTime d) : ℝ) ≤ 0 := by
      change (p.2 : ℝ) ≤ 0
      rw [ht]
    rw [signedSeam, dite_eq_left hp, hc, hzero, Completion.core_eq_end_zero, hz]
  · have hp : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.property (Ne.symm ht)
    have hn : ¬ ((seamEndTime d p.2 : Completion.SeamTime d) : ℝ) ≤ 0 := by
      change ¬ (p.2 : ℝ) ≤ 0
      exact not_le_of_gt hp
    rw [signedSeam, dite_eq_right hn]
    rfl


private theorem outerSurface_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : Circle) (t : Completion.EndTime) :
    Completion.outerSurfaceSeam d (s, seamEndTime d t) =
      Completion.surfaceEnd d (Completion.outerSourceBoundary d s, t) := by
  change signedSeam d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.SourceBoundary d) (restrictedOuterSourceCollar d)
    (Completion.outerSourceBoundary d) (restrictedOuterSourceCollar_zero d) (s, t)

private theorem innerSurface_seam_end {K : Representative} (d : ImmersedDisk K)
    (s : Circle) (t : Completion.EndTime) :
    Completion.innerSurfaceSeam d (s, seamEndTime d t) =
      Completion.surfaceEnd d (Completion.innerSourceBoundary d s, t) := by
  change signedSeam d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (s, seamEndTime d t) = _
  exact signedSeam_end d (Completion.SourceBoundary d) (restrictedInnerSourceCollar d)
    (Completion.innerSourceBoundary d) (restrictedInnerSourceCollar_zero d) (s, t)

theorem closedEnds_closed : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    IsClosed (closedEnds d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  have h : IsClosed (Set.range (Sum.inr : Completion.SourceBoundary d × Completion.EndTime →
      Completion.Pieces (PuncturedSource d) (Completion.SourceBoundary d))) := by
    simpa only [Set.image_univ] using
      (isClosedMap_inr _ (isClosed_univ : IsClosed (Set.univ : Set (Completion.SourceBoundary d × Completion.EndTime))))
  have hc := attach_quotient_closed (PuncturedSource d) (Completion.SourceBoundary d)
    ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)) _ h
  rw [← Set.range_comp] at hc
  change IsClosed (Set.range (fun p : Completion.SourceBoundary d × Completion.EndTime =>
    Quotient.mk (Completion.seamSetoid (Completion.SourceBoundary d)) (Sum.inr p)))
  exact hc

theorem closedEnds_subset_seam : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    closedEnds d ⊆ seamDomain d := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  rintro x ⟨⟨a, t⟩, rfl⟩
  rcases source_boundary_cover d a with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact Or.inl ⟨(z, seamEndTime d t), outerSurface_seam_end d z t⟩
  · exact Or.inr ⟨(z, seamEndTime d t), innerSurface_seam_end d z t⟩

theorem normalCutoff_exists : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    letI := G.surfaceT2; letI := G.surfaceSecondCountable;
    letI := CompletionNormalFiberBundle.normalFiberBundle d;
    letI := CompletionNormalVectorBundle.normalVectorBundle d;
    ∃ f : C^∞⟮𝓡 2, Completion.Surface d; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ s in 𝓝ˢ (seamDomain d)ᶜ, f s = 0) ∧
      (∀ᶠ s in 𝓝ˢ (closedEnds d), f s = 1) ∧ ∀ s, f s ∈ Set.Icc 0 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI : LocallyCompactSpace (Completion.Surface d) := ChartedSpace.locallyCompactSpace (Model 2) (Completion.Surface d)
  letI : SigmaCompactSpace (Completion.Surface d) := sigmaCompactSpace_of_locallyCompact_secondCountable
  letI : ParacompactSpace (Completion.Surface d) := paracompact_of_locallyCompact_sigmaCompact
  letI : NormalSpace (Completion.Surface d) := NormalSpace.of_paracompactSpace_r1Space
  apply exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2) (seamDomain_open d).isClosed_compl (closedEnds_closed d)
  exact Set.disjoint_left.mpr (fun x hx hy => hx (closedEnds_subset_seam d hy))

def normalCutoff : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    letI := G.surfaceT2; letI := G.surfaceSecondCountable;
    letI := CompletionNormalFiberBundle.normalFiberBundle d;
    letI := CompletionNormalVectorBundle.normalVectorBundle d;
    C^∞⟮𝓡 2, Completion.Surface d; 𝓘(ℝ), ℝ⟯ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    letI := G.surfaceT2; letI := G.surfaceSecondCountable
    letI := CompletionNormalFiberBundle.normalFiberBundle d
    letI := CompletionNormalVectorBundle.normalVectorBundle d
    Classical.choose (normalCutoff_exists d)

theorem normalCutoff_full_value :
    @normalCutoff = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      letI := G.surfaceT2; letI := G.surfaceSecondCountable
      letI := CompletionNormalFiberBundle.normalFiberBundle d
      letI := CompletionNormalVectorBundle.normalVectorBundle d
      Classical.choose (normalCutoff_exists d)) := rfl

theorem normalCutoff_spec : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    letI := G.surfaceT2; letI := G.surfaceSecondCountable;
    letI := CompletionNormalFiberBundle.normalFiberBundle d;
    letI := CompletionNormalVectorBundle.normalVectorBundle d;
    (∀ᶠ s in 𝓝ˢ (seamDomain d)ᶜ, normalCutoff d s = 0) ∧
    (∀ᶠ s in 𝓝ˢ (closedEnds d), normalCutoff d s = 1) ∧
    ∀ s, normalCutoff d s ∈ Set.Icc 0 1 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  exact Classical.choose_spec (normalCutoff_exists d)

def seamInnerAt : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ s : Completion.Surface d, Q s → Q s → ℝ :=
  fun {K} d =>
    let G := CompletionGeometryAssembly.geometryData d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
    fun s u v => if hs : s ∈ seamDomain d then
      let w := seamParameter d ⟨s,hs⟩
      let e := seamParameter_spec d ⟨s,hs⟩
      seamFiberInner d w.1 w.2
        (Eq.mp (congrArg (fun z : Completion.Surface d => Q z) e.symm) u)
        (Eq.mp (congrArg (fun z : Completion.Surface d => Q z) e.symm) v)
    else 0

theorem seamInnerAt_full_value :
    @seamInnerAt = (fun (K : Representative) (d : ImmersedDisk K) =>
      let G := CompletionGeometryAssembly.geometryData d
      letI := G.ambientCharts; letI := G.ambientManifold
      letI := G.surfaceCharts; letI := G.surfaceManifold
      let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
      fun s u v => if hs : s ∈ seamDomain d then
        let w := seamParameter d ⟨s,hs⟩
        let e := seamParameter_spec d ⟨s,hs⟩
        seamFiberInner d w.1 w.2
          (Eq.mp (congrArg (fun z : Completion.Surface d => Q z) e.symm) u)
          (Eq.mp (congrArg (fun z : Completion.Surface d => Q z) e.symm) v)
      else 0) := rfl

theorem seamInnerAt_symmetric : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (s : Completion.Surface d) (u v : Q s), seamInnerAt d s u v = seamInnerAt d s v u := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s u v
  unfold seamInnerAt
  split
  · exact seamFiberInner_symmetric d _ _ _ _
  · rfl

private theorem fiber_cast_add {S : Type*} (Q : S → Type*) [∀ s, Add (Q s)]
    {s t : S} (e : s = t) (u v : Q s) :
    Eq.mp (congrArg Q e) (u + v) = Eq.mp (congrArg Q e) u + Eq.mp (congrArg Q e) v := by
  cases e
  rfl

private theorem fiber_cast_smul {S : Type*} (Q : S → Type*) [∀ s, SMul ℝ (Q s)]
    {s t : S} (e : s = t) (r : ℝ) (v : Q s) :
    Eq.mp (congrArg Q e) (r • v) = r • Eq.mp (congrArg Q e) v := by
  cases e
  rfl

theorem seamInnerAt_add_left : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (s : Completion.Surface d) (u v w : Q s), seamInnerAt d s (u+v) w = seamInnerAt d s u w + seamInnerAt d s v w := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s u v w
  unfold seamInnerAt
  split
  · rename_i hs
    dsimp only
    rw [fiber_cast_add _ (seamParameter_spec d ⟨s, hs⟩).symm]
    exact seamFiberInner_add_left d _ _ _ _ _
  · simp

theorem seamInnerAt_smul_left : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (s : Completion.Surface d) (r : ℝ) (u v : Q s), seamInnerAt d s (r • u) v = r * seamInnerAt d s u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s r u v
  unfold seamInnerAt
  split
  · rename_i hs
    dsimp only
    rw [fiber_cast_smul _ (seamParameter_spec d ⟨s, hs⟩).symm]
    exact seamFiberInner_smul_left d _ _ _ _ _
  · simp

private theorem seamSurface_parameter_injective {K : Representative} (d : ImmersedDisk K) :
    Function.Injective (fun w : Bool × (Circle × Completion.SeamTime d) => seamSurface d w.1 w.2) := by
  rintro ⟨a, p⟩ ⟨b, q⟩ h
  cases a <;> cases b
  · have hpq : p = q := (CompletionGeometryAssembly.geometryData d).innerSurfaceSeam_openEmbedding.injective h
    cases hpq; rfl
  · exact False.elim ((Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨q, rfl⟩ ⟨p, h⟩)
  · exact False.elim ((Set.disjoint_left.mp (seam_ranges_disjoint d)) ⟨p, rfl⟩ ⟨q, h.symm⟩)
  · have hpq : p = q := (CompletionGeometryAssembly.geometryData d).outerSurfaceSeam_openEmbedding.injective h
    cases hpq; rfl

theorem seamInnerAt_parameter : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (side : Bool) (p : Circle × Completion.SeamTime d) (u v : Q (seamSurface d side p)),
      seamInnerAt d (seamSurface d side p) u v = seamFiberInner d side p u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v
  have hs : seamSurface d side p ∈ seamDomain d := by
    cases side <;> simp [seamSurface, seamDomain]
  have hw : seamParameter d ⟨seamSurface d side p, hs⟩ = (side, p) :=
    seamSurface_parameter_injective d (seamParameter_spec d ⟨seamSurface d side p, hs⟩)
  unfold seamInnerAt
  simp only [dif_pos hs]
  have hg : ∀ (w : Bool × (Circle × Completion.SeamTime d))
      (e : seamSurface d w.1 w.2 = seamSurface d side p), w = (side, p) →
      seamFiberInner d w.1 w.2
        (Eq.mp (congrArg (fun z : Completion.Surface d =>
          CompletionNormalQuotientTransport.CompletedNormalFiber d z) e.symm) u)
        (Eq.mp (congrArg (fun z : Completion.Surface d =>
          CompletionNormalQuotientTransport.CompletedNormalFiber d z) e.symm) v) =
        seamFiberInner d side p u v := by
    intro w e he
    subst w
    rfl
  exact hg _ (seamParameter_spec d ⟨seamSurface d side p, hs⟩) hw

theorem seamInnerAt_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (s : Completion.Surface d), s ∈ seamDomain d → ∀ v : Q s, v ≠ 0 → 0 < seamInnerAt d s v v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro s hs v hv
  obtain ⟨⟨side, p⟩, hp⟩ := seamParameter_exists d ⟨s, hs⟩
  dsimp only at hp
  subst s
  rw [seamInnerAt_parameter]
  exact seamFiberInner_positive d side p v hv

theorem seamNormalLift_positive : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime),
      Eq.mp (congrArg (fun s : Completion.Surface d => (Model 2) →L[ℝ] Q s)
        (seamSurface_positive d side p))
        (seamNormalLift d side (p.1, positiveToSeam d p.2)) =
      CompletionNativeEndNormalMetric.endNormalLift d side p := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p
  let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d
  have hgeneric : ∀ (s t : Completion.Surface d) (e : s = t)
      (f g : Model 2 → Completion.Ambient d), f = g →
      ∀ (hf : f 0 = Completion.surfaceMap d s) (hg : g 0 = Completion.surfaceMap d t),
      Eq.mp (congrArg (fun z : Completion.Surface d => (Model 2) →L[ℝ] Q z) e)
        ((CompletionNormalQuotientTransport.completedTangentImage d s).mkQL.comp
          (Eq.mp (congrArg (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x) hf)
            (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) f 0))) =
      (CompletionNormalQuotientTransport.completedTangentImage d t).mkQL.comp
        (Eq.mp (congrArg (fun x : Completion.Ambient d => (Model 2) →L[ℝ] TangentSpace (𝓡 4) x) hg)
          (mfderiv 𝓘(ℝ, Model 2) (𝓡 4) g 0)) := by
    intro s t e f g hfg hf hg
    cases e
    subst g
    rfl
  exact hgeneric _ _ (seamSurface_positive d side p) _ _ (seamDiskMap_positive d side p)
    (seamDiskMap_zero d side _) (CompletionNativeEndNormalMetric.endDiskMap_zero d side p)

theorem seamInnerAt_chart_smooth : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (a : Completion.Surface d) (u v : Model 2),
      ContMDiffOn (𝓡 2) 𝓘(ℝ,ℝ) ∞
        (fun s => seamInnerAt d s
          (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) u)
          (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a s) v))
        (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ seamDomain d) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro a u v s hs
  obtain ⟨⟨side, p0⟩, hp0⟩ := seamParameter_exists d ⟨s, hs.2⟩
  dsimp only at hp0
  let φ := seamSurface d side
  have hopen : IsOpenEmbedding φ := by
    cases side <;> simp [φ, seamSurface, G.innerSurfaceSeam_openEmbedding, G.outerSurfaceSeam_openEmbedding]
  have himm : IsImmersion Completion.surfaceEndModel (𝓡 2) ∞ φ := by
    cases side <;> simp [φ, seamSurface, G.innerSurfaceSeam_immersion, G.outerSurfaceSeam_immersion]
  have hr : s ∈ Set.range φ := ⟨p0, hp0⟩
  letI : Nonempty (Circle × Completion.SeamTime d) := ⟨p0⟩
  let e := hopen.toOpenPartialHomeomorph φ
  have htarget : s ∈ e.target := by simpa [e] using (show s ∈ Set.range φ from ⟨p0, hp0⟩)
  have hright : ∀ x ∈ Set.range φ, φ (e.symm x) = x := fun _ hx => hopen.toOpenPartialHomeomorph_right_inv φ hx
  have hrightEventually : (φ ∘ e.symm) =ᶠ[𝓝 s] id := by
    filter_upwards [hopen.isOpen_range.mem_nhds hr] with x hx
    exact hright x hx
  have hinverse : ContMDiffAt (𝓡 2) Completion.surfaceEndModel ∞ e.symm s :=
    (ContMDiffAt.iff_comp_isImmersionAt (himm.isImmersionAt (e.symm s))).2
      ⟨e.continuousAt_symm htarget, contMDiffAt_id.congr_of_eventuallyEq hrightEventually⟩
  have hp : φ (e.symm s) ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a := by
    rw [hright s ⟨p0, hp0⟩]; exact hs.1
  have hbase : IsOpen ((φ) ⁻¹' CompletionNormalQuotientLocalFactory.localBaseSet d a) :=
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).preimage himm.contMDiff.continuous
  have hcoeff := ((chartSeamInner_smoothOn d side a u v).contMDiffAt (hbase.mem_nhds hp)).comp s hinverse
  apply (hcoeff.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hs.1,
    hopen.isOpen_range.mem_nhds ⟨p0, hp0⟩] with x hx hrx
  have heq := hright x hrx
  have hx' : φ (e.symm x) ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a := by
    rw [heq]; exact hx
  have hpoint : seamInnerAt d (φ (e.symm x))
      (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (φ (e.symm x))) u)
      (ContinuousLinearMap.inverse (CompletionNormalQuotientTrivialization.localQuotientCoordinate d a (φ (e.symm x))) v) =
      chartSeamInner d side a (e.symm x) u v := by
    rw [seamInnerAt_parameter]
    simpa [φ, CompletionNormalQuotientTrivialization.localQuotientCoordinate, hx', ContinuousLinearMap.inverse_equiv]
      using (chartSeamInner_actual d side a (e.symm x) hx' u v).symm
  rw [heq] at hpoint
  simpa only [Function.comp_apply] using hpoint

private theorem transport_frame_inner {S : Type*} (Q : S → Type*)
    [∀ s, AddCommGroup (Q s)] [∀ s, Module ℝ (Q s)]
    [∀ s, TopologicalSpace (Q s)] [∀ s, IsTopologicalAddGroup (Q s)]
    [∀ s, ContinuousSMul ℝ (Q s)] {s t : S} (e : s = t)
    (F : Model 2 ≃L[ℝ] Q s) (H : Model 2 ≃L[ℝ] Q t)
    (h : Eq.mp (congrArg (fun z => (Model 2) →L[ℝ] Q z) e) F.toContinuousLinearMap = H.toContinuousLinearMap)
    (u v : Q t) :
    inner ℝ (F.symm (Eq.mp (congrArg Q e.symm) u))
      (F.symm (Eq.mp (congrArg Q e.symm) v)) = inner ℝ (H.symm u) (H.symm v) := by
  cases e
  have hFH : F = H := by
    ext x
    exact congrArg (fun f : (Model 2) →L[ℝ] Q s => f x) h
  subst H
  rfl

private theorem seamInnerAt_transport {K : Representative} (d : ImmersedDisk K)
    (s t : Completion.Surface d) (e : s = t)
    (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d t) :
    seamInnerAt d t u v = seamInnerAt d s
      (Eq.mp (congrArg (CompletionNormalQuotientTransport.CompletedNormalFiber d) e.symm) u)
      (Eq.mp (congrArg (CompletionNormalQuotientTransport.CompletedNormalFiber d) e.symm) v) := by
  cases e
  rfl

theorem seamInnerAt_end : ∀ {K : Representative} (d : ImmersedDisk K),
    let G := CompletionGeometryAssembly.geometryData d;
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := G.surfaceCharts; letI := G.surfaceManifold;
    let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
    ∀ (side : Bool) (p : Circle × Completion.PositiveTime)
      (u v : Q (CompletionNativeEndNormalMetric.endSurface d side p)),
      seamInnerAt d (CompletionNativeEndNormalMetric.endSurface d side p) u v =
        CompletionNativeEndNormalMetric.endFiberInner d side p u v := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro side p u v
  let e := seamSurface_positive d side p
  rw [seamInnerAt_transport d _ _ e, seamInnerAt_parameter]
  apply transport_frame_inner (CompletionNormalQuotientTransport.CompletedNormalFiber d) e
    (seamNormalFrame d side (p.1, positiveToSeam d p.2))
    (CompletionNativeEndNormalMetric.endNormalFrame d side p) ?_ u v
  have hf : (seamNormalFrame d side (p.1, positiveToSeam d p.2)).toContinuousLinearMap =
      seamNormalLift d side (p.1, positiveToSeam d p.2) := by
    ext x
    exact seamNormalFrame_apply d side _ x
  have hg : (CompletionNativeEndNormalMetric.endNormalFrame d side p).toContinuousLinearMap =
      CompletionNativeEndNormalMetric.endNormalLift d side p := by
    ext x
    exact CompletionNativeEndNormalMetric.endNormalFrame_apply d side p x
  rw [hf, hg]
  exact seamNormalLift_positive d side p


run_cmd do let e ← IO.getStderr; e.putStrLn "B150:ACTUAL_VALUES:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B150:CORE_PROOF:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B150:ACTUAL_SMOOTH_FAMILY:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B150:METRIC_OUTPUT:NOT_PASS"; e.flush
run_cmd do let e ← IO.getStderr; e.putStrLn "B150:SOURCE_EOF:NOT_PASS"; e.flush

end KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam
attribute [local instance] KnotHolonomy.ProofExecution20261113.CompletionNormalQuotientLocalRegularity.ambientFiberBundle
attribute [local instance] Classical.propDecidable
