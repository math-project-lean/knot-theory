import KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Interface
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod
open OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
open KnotHolonomy.Family KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.ProofExecution20261021.SourceOriginalCollarGaugeNormalization
open KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IC" => 𝓡∂ 2
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface
local notation "IA" => 𝓡 4
local notation "I₃" => 𝓡 3

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes

open private surfaceMap_endSurface from
  KnotHolonomy.ProofExecution20261113.CompletionNativeEndNormalMetric

/-- The full tube equality is evaluated on the differential of the zero
section. Its first derivative component is computed by projection, so no
identification of tangent vectors across distinct points is needed. -/
private theorem along_axis (k : Representative) (β : LongitudeForm) (ρ : ℝ)
    (F : (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ)
    (hρ : 0 < ρ)
    (hF : ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
      F (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β p.1 v.1)
    (s : Circle) (v : TangentSpace (𝓡 1) s) :
    F (k s) (mfderiv (𝓡 1) I₃ k s v) = β s v := by
  let j : Circle → Source := fun x => (x, 0)
  have hj : ContMDiff (𝓡 1) sourceModel ∞ j :=
    contMDiff_id.prodMk contMDiff_const
  have hdj := (hj s).mdifferentiableAt (by simp)
  have ht := (tubeMap_contMDiff k (j s)).mdifferentiableAt (by simp)
  have he : tubeMap k ∘ j = k := funext (tubeMap_zero k)
  have hfst : (Prod.fst : Source → Circle) ∘ j = id := rfl
  have hf : MDifferentiableAt sourceModel (𝓡 1) (Prod.fst : Source → Circle) (j s) :=
    mdifferentiableAt_fst
  have hv : (mfderiv (𝓡 1) sourceModel j s v).1 = v := by
    have h := (mfderiv_comp_apply s hf hdj v).symm
    rw [hfst, mfderiv_id, mfderiv_fst] at h
    exact h
  have hr : ‖(j s).2‖ < ρ / 2 := by
    simp only [j, norm_zero]
    exact half_pos hρ
  have h := hF (j s) hr (mfderiv (𝓡 1) sourceModel j s v)
  change F ((tubeMap k ∘ j) s)
    (mfderiv sourceModel I₃ (tubeMap k) (j s)
      (mfderiv (𝓡 1) sourceModel j s v)) = β s (mfderiv (𝓡 1) sourceModel j s v).1 at h
  rw [← mfderiv_comp_apply s ht hdj v, he, hv] at h
  exact h

/-- On each open cylinder the actual surface inclusion factors through
the chosen knot and the open ambient end. -/
private theorem along_open_end {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (β : LongitudeForm)
    (F : (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ) :
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    (∀ (s : Circle) (u : TangentSpace (𝓡 1) s),
      let k := ASDGeometry.endKnot (K := K) e
      F (k s) (mfderiv (𝓡 1) I₃ k s u) = β s u) →
    (∀ (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          F p.1 v.1) →
    let b := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    ∀ (p : Circle × Completion.PositiveTime) (v : TangentSpace IE p),
      b (CompletionNativeEndNormalMetric.endSurface d e p) (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p v) = β p.1 v.1 := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ hF hb b p v
  let k := ASDGeometry.endKnot (K := K) e
  let j : Circle × Completion.PositiveTime → UnitS3 × Completion.PositiveTime :=
    Prod.map (fun s => k s) id
  let f := ASDGeometry.openEndMap (d := d) e
  have hf : IsImmersion Completion.ambientEndModel IA ∞ f := by
    cases e
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  have hk : ContMDiff (𝓡 1) I₃ ∞ (fun s => k s) := k.contMDiff
  have hj : ContMDiff IE Completion.ambientEndModel ∞ j := hk.prodMap contMDiff_id
  have he : Completion.surfaceMap d ∘ CompletionNativeEndNormalMetric.endSurface d e = f ∘ j := by
    funext q
    exact surfaceMap_endSurface d e q
  have h1 := (G.surfaceEmbedding.contMDiff (CompletionNativeEndNormalMetric.endSurface d e p)).mdifferentiableAt (by simp)
  have h2 := (CompletionNativeEndNormalMetric.endSurface_smooth d e p).mdifferentiableAt (by simp)
  have h3 := (hf.contMDiff (j p)).mdifferentiableAt (by simp)
  have h4 := (hj p).mdifferentiableAt (by simp)
  change b₀ ((Completion.surfaceMap d ∘ CompletionNativeEndNormalMetric.endSurface d e) p)
    (mfderiv IS IA (Completion.surfaceMap d) (CompletionNativeEndNormalMetric.endSurface d e p)
      (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p v)) = _
  rw [← mfderiv_comp_apply p h1 h2 v, he, mfderiv_comp_apply p h3 h4 v]
  change b₀ (ASDGeometry.openEndMap (d := d) e (j p))
    (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) (j p)
      (mfderiv IE Completion.ambientEndModel j p v)) = _
  rw [hb]
  unfold j
  rw [mfderiv_prodMap (p := p) ((hk p.1).mdifferentiableAt (by simp))
    (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)))]
  exact hF p.1 v.1

/-- Surjectivity of the change of clock follows from the actual immersion
of the positive surface end. In particular the time direction is included. -/
private theorem positive_clock {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.PositiveTime) :
    let j := fun q : Circle × Completion.PositiveTime => (q.1, CompletionNormalMetricSeam.positiveToSeam d q.2)
    MDifferentiableAt IE IE j p ∧
    Function.Surjective (mfderiv IE IE j p) ∧
    ∀ v : TangentSpace IE p, (mfderiv IE IE j p v).1 = v.1 := by
  intro j
  let G := G₀ d
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (CompletionNormalMetricSeam.positiveToSeam d) := by
    apply (ContMDiff.subtypeVal_comp_iff (Completion.seamTimeOpen d) _).mp
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Completion.PositiveTime → ℝ)
    exact contMDiff_subtype_val (U := Completion.positiveTimeOpen)
  have hj : ContMDiff IE IE ∞ j := contMDiff_fst.prodMk (ht.comp contMDiff_snd)
  have hd := (hj p).mdifferentiableAt (by simp)
  let e := true
  have hs := (CompletionNormalMetricSeam.seamSurface_smooth d e (j p)).mdifferentiableAt (by simp)
  have he : seam d e ∘ j = CompletionNativeEndNormalMetric.endSurface d e := funext (CompletionNormalMetricSeam.seamSurface_positive d e)
  have hi : Function.Injective (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p) := by
    exact G.outerOpenSurfaceEnd_immersion.mfderiv_injective (by simp) p
  have hi' : Function.Injective (mfderiv IE IE j p) := by
    intro u v huv
    apply hi
    rw [← he, mfderiv_comp_apply p hs hd u, mfderiv_comp_apply p hs hd v, huv]
  have hdim : Module.finrank ℝ (TangentSpace IE p) =
      Module.finrank ℝ (TangentSpace IE (j p)) := rfl
  refine ⟨hd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi', ?_⟩
  intro v
  have hf : MDifferentiableAt IE (𝓡 1)
      (Prod.fst : Circle × Completion.SeamTime d → Circle) (j p) := mdifferentiableAt_fst
  have h := (mfderiv_comp_apply p hf hd v).symm
  have hfst : (Prod.fst : Circle × Completion.SeamTime d → Circle) ∘ j = Prod.fst := rfl
  rw [hfst, mfderiv_fst, mfderiv_fst] at h
  exact h

/-- The zero clock belongs to the closure of the positive clocks inside
the seam, because the latter is an open interval containing zero. -/
private theorem closed_clock {K : Representative} (d : ImmersedDisk K)
    (p : Circle × Completion.SeamTime d) (hp : 0 ≤ p.2.val) :
    p ∈ closure {q : Circle × Completion.SeamTime d | 0 < q.2.val} := by
  have ht : p.2.val ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact hp
  have ho : IsOpenMap (Subtype.val : Completion.SeamTime d → ℝ) :=
    (Completion.seamTimeOpen d).isOpen.isOpenMap_subtype_val
  have ht' : p.2 ∈ closure {t : Completion.SeamTime d | 0 < t.val} :=
    ho.preimage_closure_subset_closure_preimage (s := Ioi (0 : ℝ)) ht
  have hpr : IsOpenMap (Prod.snd : Circle × Completion.SeamTime d → Completion.SeamTime d) :=
    isOpenMap_snd
  exact hpr.preimage_closure_subset_closure_preimage
    (s := {t : Completion.SeamTime d | 0 < t.val}) ht'

/-- Work on the whole tangent bundle. Openness of its projection gives
the closure statement for every tangent vector, including the transverse
direction at time zero. -/
private theorem extend_to_closed_clock {K : Representative} (d : ImmersedDisk K)
    (e : Bool) (β : LongitudeForm) :
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ,
    ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) →
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) →
    (∀ (p : Circle × Completion.PositiveTime) (v : TangentSpace IE p),
      b (CompletionNativeEndNormalMetric.endSurface d e p) (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p v) = β p.1 v.1) →
    ∀ p : Circle × Completion.SeamTime d, 0 ≤ p.2.val → ∀ v : TangentSpace IE p,
      b (seam d e p) (mfderiv IE IS (seam d e) p v) = β p.1 v.1 := by
  intro G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b hβ hb hopen p hp v
  let pr : TangentBundle IE (Circle × Completion.SeamTime d) → Circle × Completion.SeamTime d := Bundle.TotalSpace.proj
  let U := {q : Circle × Completion.SeamTime d | 0 < q.2.val}
  let L : TangentBundle IE (Circle × Completion.SeamTime d) → ℝ := fun z =>
    b (seam d e z.proj) (mfderiv IE IS (seam d e) z.proj z.2)
  let R : TangentBundle IE (Circle × Completion.SeamTime d) → ℝ := fun z => β z.proj.1 z.2.1
  have hl : Continuous L := hb.continuous.comp
    ((CompletionNormalMetricSeam.seamSurface_smooth d e).contMDiff_tangentMap (m := ∞) (by simp)).continuous
  have hf : ContMDiff IE (𝓡 1) ∞
      (Prod.fst : Circle × Completion.SeamTime d → Circle) := contMDiff_fst
  have hr : Continuous R := by
    apply (hβ.continuous.comp
      (hf.contMDiff_tangentMap (m := ∞) (by simp)).continuous).congr
    intro z
    change β z.proj.1
      (mfderiv IE (𝓡 1) (Prod.fst : Circle × Completion.SeamTime d → Circle) z.proj z.2) =
        β z.proj.1 z.2.1
    rw [mfderiv_fst]
    rfl
  have hpos : pr ⁻¹' U ⊆ {z | L z = R z} := by
    rintro ⟨q, w⟩ hq
    change 0 < q.2.val at hq
    let a : Circle × Completion.PositiveTime := (q.1, ⟨q.2.val, hq⟩)
    let j := fun y : Circle × Completion.PositiveTime => (y.1, CompletionNormalMetricSeam.positiveToSeam d y.2)
    obtain ⟨hd,hsurj,hfst⟩ := positive_clock d a
    change ∀ y, ∃ x, mfderiv IE IE j a x = y at hsurj
    change b (seam d e (j a)) (mfderiv IE IS (seam d e) (j a) w) = β a.1 w.1
    obtain ⟨u, hu⟩ := hsurj w
    have hs := (CompletionNormalMetricSeam.seamSurface_smooth d e (j a)).mdifferentiableAt (by simp)
    have he : seam d e ∘ j = CompletionNativeEndNormalMetric.endSurface d e := funext (CompletionNormalMetricSeam.seamSurface_positive d e)
    rw [← hu]
    change b ((seam d e ∘ j) a)
      (mfderiv IE IS (seam d e) (j a) (mfderiv IE IE j a u)) =
        β a.1 (mfderiv IE IE j a u).1
    rw [← mfderiv_comp_apply a hs hd u, he, hfst u]
    exact hopen a u
  have ho : IsOpenMap pr := FiberBundle.isOpenMap_proj _ _
  have hz : (⟨p, v⟩ : TangentBundle IE (Circle × Completion.SeamTime d)) ∈
      closure (pr ⁻¹' U) :=
    ho.preimage_closure_subset_closure_preimage (s := U) (closed_clock d p hp)
  exact closure_minimal hpos (isClosed_eq hl hr) hz

theorem the_ambient_baseline_restricts_to_its_actual_surface_longitudes :
∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let b := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) ∧
    (∀ e (s : Circle) (v : TangentSpace (𝓡 1) s),
      let k := ASDGeometry.endKnot (K := K) e
      Fs e (k s) (mfderiv (𝓡 1) I₃ k s v) = β e s v) ∧
    (∀ e (p : Circle × Completion.PositiveTime) (v : TangentSpace IE p),
      b (CompletionNativeEndNormalMetric.endSurface d e p)
        (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p v) = β e p.1 v.1) ∧
    (∀ e (p : Circle × Completion.SeamTime d), 0 ≤ p.2.val → ∀ v : TangentSpace IE p,
      b (seam d e p) (mfderiv IE IS (seam d e) p v) = β e p.1 v.1) ∧
    (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
      b (seam d e (p.1, seamClock d p.2))
        (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) := by
  intro K d β ρ Fs G
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := G.surfaceCharts
  let _ := G.surfaceManifold
  intro b₀ hρ hβ hFs hb₀ hend b
  have hb : ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) :=
    hb₀.comp (G.surfaceEmbedding.contMDiff.contMDiff_tangentMap (m := ∞) (by simp))
  have haxis (e : Bool) (s : Circle) (v : TangentSpace (𝓡 1) s) :
      let k := ASDGeometry.endKnot (K := K) e
      Fs e (k s) (mfderiv (𝓡 1) I₃ k s v) = β e s v :=
    along_axis (ASDGeometry.endKnot (K := K) e) (β e) ρ (Fs e) hρ (hFs e) s v
  have hopen (e : Bool) (p : Circle × Completion.PositiveTime) (v : TangentSpace IE p) :
      b (CompletionNativeEndNormalMetric.endSurface d e p) (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p v) = β e p.1 v.1 :=
    along_open_end d e (β e) (Fs e) b₀ (haxis e) (hend e) p v
  have hc (e : Bool) (p : Circle × Completion.SeamTime d)
      (hp : 0 ≤ p.2.val) (v : TangentSpace IE p) :
      b (seam d e p) (mfderiv IE IS (seam d e) p v) = β e p.1 v.1 :=
    extend_to_closed_clock d e (β e) b (hβ e) hb (hopen e) p hp v
  refine ⟨hb, haxis, hopen, hc, ?_⟩
  intro e p v
  exact hc e (p.1, seamClock d p.2) p.2.property v

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K)
    (β : Bool → LongitudeForm) (ρ : ℝ)
    (Fs : Bool → (p : UnitS3) → TangentSpace I₃ p →L[ℝ] ℝ),
    let G := G₀ d
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ b₀ : (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ,
    0 < ρ →
    (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) →
    (∀ e : Bool, let k := ASDGeometry.endKnot (K := K) e
      ∀ p : Source, ‖p.2‖ < ρ / 2 → ∀ v : TangentSpace sourceModel p,
        Fs e (tubeMap k p) (mfderiv sourceModel I₃ (tubeMap k) p v) = β e p.1 v.1) →
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IA (Completion.Ambient d) => b₀ z.proj z.2) →
    (∀ e (p : UnitS3 × Completion.PositiveTime)
        (v : TangentSpace Completion.ambientEndModel p),
      b₀ (ASDGeometry.openEndMap (d := d) e p)
        (mfderiv Completion.ambientEndModel IA (ASDGeometry.openEndMap (d := d) e) p v) =
          Fs e p.1 v.1) →
    let b := fun s : Completion.Surface d =>
      (b₀ (Completion.surfaceMap d s)).comp (mfderiv IS IA (Completion.surfaceMap d) s)
    ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) ∧
    (∀ e (s : Circle) (v : TangentSpace (𝓡 1) s),
      let k := ASDGeometry.endKnot (K := K) e
      Fs e (k s) (mfderiv (𝓡 1) I₃ k s v) = β e s v) ∧
    (∀ e (p : Circle × Completion.PositiveTime) (v : TangentSpace IE p),
      b (CompletionNativeEndNormalMetric.endSurface d e p)
        (mfderiv IE IS (CompletionNativeEndNormalMetric.endSurface d e) p v) = β e p.1 v.1) ∧
    (∀ e (p : Circle × Completion.SeamTime d), 0 ≤ p.2.val → ∀ v : TangentSpace IE p,
      b (seam d e p) (mfderiv IE IS (seam d e) p v) = β e p.1 v.1) ∧
    (∀ e (p : Circle × Completion.EndTime) (v : TangentSpace IE (p.1, seamClock d p.2)),
      b (seam d e (p.1, seamClock d p.2))
        (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) := the_ambient_baseline_restricts_to_its_actual_surface_longitudes

end KnotHolonomy.ProofExecution20261113.OriginalTheAmbientBaselineRestrictsToItsActualSurfaceLongitudes
