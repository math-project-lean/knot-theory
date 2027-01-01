import DR01ActualGC12Selection
import P013InteriorFromWitness
import P013ActualPrismTransfer
import P013LocalLaws

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Set Function Filter Manifold Topology Bundle CategoryTheory
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Selected

open GC01 GC02 GC03 GC04 GC05 GC06 GC07 GC12 DR01 P013SmoothPrism P013Actual
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

local notation "F" => CapFilledCarrier x d n
local notation "B" => actualBoundary x d n hn
local notation "DM" => ActualAuxiliaryDouble x d n hn
local notation "DF" => range (inclusion B true)
local notation "DI" => range (actualInteriorInclusion x d n hn)
local notation "IF" => modelWithCornersEuclideanHalfSpace 4
local notation "ID" => 𝓘(ℝ, (Fin 3 → ℝ) × ℝ)

/-- The same actual open inclusion used by forms, chains and the original
filled SC20 admissibility predicate. -/
def openIntoCap (V : TopologicalSpace.Opens F) : C(V,F) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Smoothness on the original closed cylinder of an actual open manifold. -/
def ActualOpenMapSmooth (V : TopologicalSpace.Opens F) (P : ℝ × V → V) : Prop :=
  letI := capFilledChartedSpace x d n hn
  ContMDiffOn (𝓘(ℝ,ℝ).prod IF) IF ∞ P (Icc (0 : ℝ) 1 ×ˢ (univ : Set V))

/-- The two smooth readbacks are retained with the literal point and homotopy.
The total cylinder map agrees with that homotopy at every allowed time. -/
structure LocalAbsoluteStorage {M : Type*} [TopologicalSpace M]
    (V : TopologicalSpace.Opens M)
    (smooth : (ℝ × V → V) → Prop)
    (charts : (b : V) → (ContinuousMap.id V).Homotopy (ContinuousMap.const V b) → Prop) where
  point : V
  homotopy : (ContinuousMap.id V).Homotopy (ContinuousMap.const V point)
  fixes_point : ∀ t : unitInterval, homotopy (t,point) = point
  map : ℝ × V → V
  map_agrees : ∀ q : unitInterval × V, map (q.1.val,q.2) = homotopy q
  map_smooth : smooth map
  chartExtension : charts point homotopy

abbrev ActualLocalAbsoluteGeometry (V : TopologicalSpace.Opens F) :=
  LocalAbsoluteStorage V (ActualOpenMapSmooth x d n hn V)
    (fun _ H => letI := capFilledChartedSpace x d n hn
      ChartPrismExtension IF (openIntoCap x d n V) H.toContinuousMap)

namespace LocalAbsoluteStorage
variable {M : Type*} [TopologicalSpace M]
  {V : TopologicalSpace.Opens M}
  {smooth : (ℝ × V → V) → Prop}
  {charts : (b : V) → (ContinuousMap.id V).Homotopy (ContinuousMap.const V b) → Prop}

theorem map_zero (A : LocalAbsoluteStorage V smooth charts) (p : V) :
    A.map (0,p) = p :=
  (A.map_agrees (0,p)).trans (A.homotopy.map_zero_left p)

theorem map_one (A : LocalAbsoluteStorage V smooth charts) (p : V) :
    A.map (1,p) = A.point :=
  (A.map_agrees (1,p)).trans (A.homotopy.map_one_left p)
end LocalAbsoluteStorage

/-- The original normal arc has the exact open chart extension required
by SC20. It is transported by the literal original-copy homeomorphism. -/
theorem normalArc_chartExtension :
    let W := actualGC01Data x d n hn
    letI := capFilledChartedSpace x d n hn
    letI := W.atlas
    letI : IsManifold ID ∞ DM := (actualDoubleAtlasClasses W).1
    letI : CompactSpace DM := (actualDoubleAtlasClasses W).2.1
    letI : T2Space DM := (actualDoubleAtlasClasses W).2.2
    ∀ (G : FibreTensor (M := DM) ID) (e : OrdinaryChart (M := DM) ID 4)
    (sm : ChartSmoothTensorOn ID G univ)
    (sym : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    {z₀ : Coord 4} {D₀ : GC03Data (nativeChartMatrix ID G e.chart)
      {z₀} e.chart.target e.chart.target} (B₀ : GC05Data D₀)
    {r w : ℝ} (h₀ : StrongNormalBall B₀ e.chart.target z₀ r w)
    (fit : pathBall (nativeChartMatrix ID G e.chart) e.chart.target z₀ r ⊆ e.chart.target)
    (V : TopologicalSpace.Opens F) (S : Set DM) (E : V ≃ₜ ↥S)
    (hE : ∀ y : V, (E y).val = inclusion B true y.val) (b : ↥S)
    (ball : S ⊆ e.chart.symm '' pathBall (nativeChartMatrix ID G e.chart) e.chart.target z₀ r)
    (H : (ContinuousMap.id ↥S).Homotopy (ContinuousMap.const ↥S b))
    (hH : ∀ q : unitInterval × ↥S,
      (H q).val = originalNormalArc1106 ID G e B₀ q.2.val b.val q.1.val),
    ChartPrismExtension IF (openIntoCap x d n V)
      (copyConjugateHomotopy E b H).toContinuousMap := by
  dsimp only
  let W := actualGC01Data x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := W.atlas
  letI : IsManifold ID ∞ DM := (actualDoubleAtlasClasses W).1
  letI : CompactSpace DM := (actualDoubleAtlasClasses W).2.1
  letI : T2Space DM := (actualDoubleAtlasClasses W).2.2
  intro G e sm sym pos z₀ D₀ B₀ r w h₀ fit V S E hE b ball H hH
  let A : DM × ℝ → DM := fun q =>
    originalNormalArc1106 ID G e B₀ q.1 b.val q.2
  obtain ⟨N,hN,hNW,hSmooth⟩ :=
    originalNormalArc1106_sameMetric_openPrism ID G e sm sym pos B₀ h₀ fit
      b.val (ball b.property)
  apply P013Actual.actualChartPrismExtension x d n hn (openIntoCap x d n V)
    (copyConjugateHomotopy E b H).toContinuousMap A N hN
  · intro q
    change (inclusion B true q.2.val,q.1.val) ∈ N
    rw [← hE q.2]
    exact hNW (E q.2).val (ball (E q.2).property) q.1.val q.1.property
  · exact hSmooth
  · intro q
    change A (inclusion B true q.2.val,q.1.val) =
      inclusion B true (E.symm (H (q.1,E q.2))).val
    rw [← hE q.2, ← hE (E.symm (H (q.1,E q.2))), E.apply_symm_apply]
    exact (hH (q.1,E q.2)).symm

/-- Exact boundary DR01 geometry, enriched only with its independently
proved AD04 chart extension. All computational fields remain unchanged. -/
def boundaryAbsoluteGeometry (V : TopologicalSpace.Opens F)
    (A : ActualLocalContraction x d n hn V)
    (he : letI := capFilledChartedSpace x d n hn
      ChartPrismExtension IF (openIntoCap x d n V) A.homotopy.toContinuousMap) :
    ActualLocalAbsoluteGeometry x d n hn V where
  point := A.point
  homotopy := A.homotopy
  fixes_point := A.fixes_point
  map := A.map
  map_agrees := A.map_agrees
  map_smooth := A.map_smooth
  chartExtension := he

structure LocalInteriorStorage {M : Type*} [TopologicalSpace M]
    (V : TopologicalSpace.Opens M) (face : Set M)
    (smooth : (ℝ × V → V) → Prop)
    (charts : (b : V) → (ContinuousMap.id V).Homotopy (ContinuousMap.const V b) → Prop)
    extends LocalAbsoluteStorage V smooth charts where
  boundary_empty : ({y : V | y.val ∈ face} : Set V) = ∅

abbrev ActualLocalInteriorGeometry (V : TopologicalSpace.Opens F) :=
  LocalInteriorStorage V B (ActualOpenMapSmooth x d n hn V)
    (fun _ H => letI := capFilledChartedSpace x d n hn
      ChartPrismExtension IF (openIntoCap x d n V) H.toContinuousMap)

namespace LocalInteriorStorage
variable {M : Type*} [TopologicalSpace M] {V : TopologicalSpace.Opens M} {face : Set M}
  {smooth : (ℝ × V → V) → Prop}
  {charts : (b : V) → (ContinuousMap.id V).Homotopy (ContinuousMap.const V b) → Prop}

def toAbsolute (A : LocalInteriorStorage V face smooth charts) :
    LocalAbsoluteStorage V smooth charts := A.toLocalAbsoluteStorage
end LocalInteriorStorage

namespace ActualLocalInteriorGeometry
export LocalInteriorStorage (toAbsolute)
end ActualLocalInteriorGeometry

/-- Interior geometry on the supplied original cover. This retains the
normal-arc formula from P013's interior construction so the very same H
feeds both the DR01 form integral and the AD04 admissible prism. -/
def interiorGeometry_fromOriginalWitness
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega) :
    let G := actualGC01Data x d n hn
    letI := G.atlas
    letI := (actualDoubleAtlasClasses G).1
    letI := (actualDoubleAtlasClasses G).2.1
    letI := (actualDoubleAtlasClasses G).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := capFilledChartedSpace x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    ∀ (C : SignedProductCollarData (M := DM) («B» := B) DoubleModel BoundaryModel)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4)
      (L₄ : DoubleCoordinates ≃L[ℝ] Coord 4)
      (S : DF → Set DM) (a : Finset DF) (hS : ∀ p, IsOpen (S p)),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
      (∀ p : DF, IsNativeBallAt DoubleModel D.metric
        (ordinaryManifoldChart L₄ p.val) p.val (S p)) →
      (∀ J : Set DF, J.Nonempty →
        GeodesicBallLaws (m := 4) DoubleModel D.metric (⋂ p ∈ J, S p)) →
      (∀ p ∈ a, p.val ∈ DI → S p ⊆ DI ∧ S p ∩ DF = S p) →
      ∀ (J : Set DF), J.Nonempty → ∀ (hJa : J ⊆ (↑a : Set DF))
        (p₀ : DF), p₀ ∈ J → p₀.val ∈ DI →
        ((⋂ p ∈ J, S p) ∩ DF).Nonempty →
        ActualLocalInteriorGeometry x d n hn
          (actualIntersectionOpen x d n hn S a hS J hJa) := by
  let G := actualGC01Data x d n hn
  letI := G.atlas
  letI := (actualDoubleAtlasClasses G).1
  letI := (actualDoubleAtlasClasses G).2.1
  letI := (actualDoubleAtlasClasses G).2.2
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := capFilledChartedSpace x d n hn
  letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  dsimp only
  intro C hd L₄ S a hS balls inter hclass J hJ hJa p₀ hp₀ hpU hW
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let Vset : Set DM := ⋂ p ∈ J, S p
  let Wset : Set DM := Vset ∩ DF
  let V := actualIntersectionOpen x d n hn S a hS J hJa
  let E := actualIntersectionHomeomorph x d n hn S a hS J hJa
  have hE : ∀ y : V, (E y).val = inclusion B true y.val := fun _ => rfl
  have hBallSubset : Vset ⊆ S p₀ := fun _ hx => mem_iInter₂.mp hx p₀ hp₀
  have hInterior := hclass p₀ (hJa hp₀) hpU
  have hVU : Vset ⊆ DI := hBallSubset.trans hInterior.1
  have hVF : Vset ⊆ DF := by
    intro y hy
    have hs : y ∈ S p₀ := hBallSubset hy
    rw [← hInterior.2] at hs
    exact hs.2
  have hWV : Wset = Vset :=
    Subset.antisymm (fun _ hy => hy.1) (fun _ hy => ⟨hy,hVF hy⟩)
  have hWU : Wset ⊆ DI := fun _ hy => hVU hy.1
  obtain ⟨z,hz⟩ := Classical.indefiniteDescription _ hW
  let b : ↥Wset := ⟨z,hz⟩
  let E₀ := ordinaryManifoldChart L₄ p₀.val
  let c := E₀.chart
  let g := nativeChartMatrix DoubleModel D.metric c
  let O := c.target
  let z₀ := c p₀.val
  obtain ⟨D₀,hball⟩ := Classical.indefiniteDescription _ (balls p₀)
  obtain ⟨B₀,hball⟩ := Classical.indefiniteDescription _ hball
  obtain ⟨r,hball⟩ := Classical.indefiniteDescription _ hball
  obtain ⟨w,hball⟩ := Classical.indefiniteDescription _ hball
  rcases hball with ⟨hr,hw,nb,fit,hread⟩
  have hs : ({z₀} : Set (Coord 4)) ⊆ O := singleton_subset_iff.mpr (fit nb.center)
  let A₀ := buildGC04 D₀ hs c.open_target Subset.rfl
    (native_matrix_smooth DoubleModel D.metric D.metric_smooth c E₀.inverse)
    (fun y hy => (native_matrix_positive DoubleModel D.metric D.metric_symm D.metric_pos
      c E₀.inverse E₀.smooth y hy).det_pos.ne')
  have hInc : Wset ⊆ c.symm '' pathBall g O z₀ r := by
    intro y hy
    change y ∈ E₀.chart.symm '' pathBall g O z₀ r
    rw [← hread]
    exact hBallSubset hy.1
  have hLaw : GeodesicBallLaws (m := 4) DoubleModel D.metric Wset := by
    rw [hWV]
    exact inter J hJ
  obtain ⟨family,diag,con⟩ :=
    fixedOriginalNormalFamily1106 DoubleModel D.metric E₀ D.metric_smooth
      D.metric_symm D.metric_pos A₀ B₀ nb fit Wset hInc hLaw b.val b.property
  let H : (ContinuousMap.id ↥Wset).Homotopy (ContinuousMap.const ↥Wset b) :=
    { toFun := fun q => ⟨originalNormalArc1106 DoubleModel D.metric E₀ B₀ q.2.val b.val q.1.val,
        (family q.2.val q.2.property).2.2.2 q.1.property⟩
      continuous_toFun := con.subtype_mk _
      map_zero_left := fun y => Subtype.ext (family y.val y.property).1
      map_one_left := fun y => Subtype.ext (family y.val y.property).2.1 }
  have hArc : ∀ q : unitInterval × ↥Wset,
      (H q).val = originalNormalArc1106 DoubleModel D.metric E₀ B₀ q.2.val b.val q.1.val :=
    fun _ => rfl
  let f := actualFilledNormalArc x d n hn G D.metric E₀ B₀ b.val V
  have hf : MapsTo f (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) V :=
    actualFilledNormalArc_maps x d n hn G D.metric E₀ B₀ V Wset E hE b H hArc
  let P : ℝ × V → V := openLift V f (E.symm b)
  have hP : ∀ q : unitInterval × V,
      P (q.1.val,q.2) = (copyConjugateHomotopy E b H) q := by
    intro q
    apply Subtype.ext
    rw [openLift_val V f (E.symm b) _ (hf ⟨q.1.property,mem_univ _⟩)]
    exact actualFilledNormalArc_agrees x d n hn G D.metric E₀ B₀
      V Wset E hE b H hArc q
  let A : ActualLocalAbsoluteGeometry x d n hn V := {
    point := E.symm b
    homotopy := copyConjugateHomotopy E b H
    fixes_point := by
      intro t
      change E.symm (H (t,E (E.symm b))) = E.symm b
      rw [E.apply_symm_apply]
      exact congrArg E.symm (Subtype.ext (diag t.val t.property))
    map := P
    map_agrees := hP
    map_smooth := openLift_contMDiffOn IF (𝓘(ℝ,ℝ).prod IF) V f (E.symm b)
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) hf
      (actualFilledNormalArc_contMDiffOn x d n hn G D.metric E₀
        D.metric_smooth D.metric_symm D.metric_pos B₀ nb fit V Wset E hE b hInc H hArc)
    chartExtension := normalArc_chartExtension x d n hn D.metric E₀
      D.metric_smooth D.metric_symm D.metric_pos B₀ nb fit V Wset E hE b hInc H hArc }
  refine { toLocalAbsoluteStorage := A, boundary_empty := ?_ }
  ext y
  constructor
  · intro hy
    have hface := (actual_trueCopy_boundary_iff x d n hn y.val).mpr hy
    have hint := hWU (E y).property
    rw [hE y] at hint
    exact (hface.2 hint).elim
  · intro hy
    exact hy.elim

#print axioms normalArc_chartExtension
#print axioms interiorGeometry_fromOriginalWitness

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P023Selected
