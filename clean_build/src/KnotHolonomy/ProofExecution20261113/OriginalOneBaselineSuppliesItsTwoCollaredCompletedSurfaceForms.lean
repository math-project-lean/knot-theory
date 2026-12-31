import KnotHolonomy.ProofExecution20261113.OriginalOneTwoEndBoundaryKeepsItsLiteralNativeCollarsAndCubicLattice
import KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000
open Set Function Filter Topology Manifold Bundle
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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms

universe u

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IS" => 𝓡 2
local notation "IE" => Completion.surfaceEndModel
local notation "seam" => CompletionNormalMetricSeam.seamSurface
local notation "Cyl" => CompletionNativeEndNormalMetric.endSurface

open private innerSurface_seam_end outerSurface_seam_end from
  KnotHolonomy.ProofExecution20261113.CompletionNormalMetricSeam

abbrev LongitudeForm := (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ

/-- Positive end and zero seam in the very same seam time, not a reflection of the incoming clock. -/
def seamClock {K : Representative} (d : ImmersedDisk K) (t : Completion.EndTime) :
    Completion.SeamTime d :=
  ⟨t.val, by
    have hw := (globalCollarWidth_properties d).1
    have ht : (0 : ℝ) ≤ t.val := t.property
    change -globalCollarWidth d < t.val
    linarith⟩

theorem seamClock_restricts_end {K : Representative} (d : ImmersedDisk K)
    (side : Bool) (p : Circle × Completion.EndTime) :
    seam d side (p.1, seamClock d p.2) =
      Completion.surfaceEnd d ((if side then Completion.outerSourceBoundary d p.1
        else Completion.innerSourceBoundary d p.1), p.2) := by
  cases side
  · exact innerSurface_seam_end d p.1 p.2
  · exact outerSurface_seam_end d p.1 p.2

private theorem seamOpen {K : Representative} (d : ImmersedDisk K) (side : Bool) :
    IsOpenEmbedding (seam d side) := by
  cases side
  · exact (G₀ d).innerSurfaceSeam_openEmbedding
  · exact (G₀ d).outerSurfaceSeam_openEmbedding

private theorem smoothLongitudeInverse {K : Representative} (d : ImmersedDisk K)
    (side : Bool) :
    letI := (G₀ d).surfaceCharts
    ∃ ell : Completion.Surface d → Circle,
      ContMDiffOn IS (𝓡 1) ∞ ell (range (seam d side)) ∧
      ∀ p, ell (seam d side p) = p.1 := by
  let G := G₀ d
  let := G.surfaceCharts
  let := G.surfaceManifold
  let : Nonempty (Circle × Completion.SeamTime d) :=
    ⟨(1, seamClock d Completion.endTimeZero)⟩
  let e := (seamOpen d side).toOpenPartialHomeomorph (seam d side)
  have hI : IsImmersion IE IS ∞ (seam d side) := by
    cases side
    · exact G.innerSurfaceSeam_immersion
    · exact G.outerSurfaceSeam_immersion
  have hr (q : Completion.Surface d) (hq : q ∈ range (seam d side)) :
      seam d side (e.symm q) = q :=
    (seamOpen d side).toOpenPartialHomeomorph_right_inv _ hq
  have hs : ContMDiffOn IS IE ∞ e.symm (range (seam d side)) := by
    intro q hq
    have hT : q ∈ e.target := by simpa [e] using hq
    have hg : (seam d side ∘ e.symm) =ᶠ[𝓝 q] id := by
      filter_upwards [(seamOpen d side).isOpen_range.mem_nhds hq] with w hw
      exact hr w hw
    exact ((ContMDiffAt.iff_comp_isImmersionAt (hI.isImmersionAt (e.symm q))).2
      ⟨e.continuousAt_symm hT, contMDiffAt_id.congr_of_eventuallyEq hg⟩).contMDiffWithinAt
  refine ⟨Prod.fst ∘ e.symm, contMDiff_fst.comp_contMDiffOn hs, ?_⟩
  intro p
  exact congrArg Prod.fst ((seamOpen d side).injective (hr _ ⟨p, rfl⟩))

private theorem same_longitude_derivative {K : Representative} (d : ImmersedDisk K)
    (side : Bool) :
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (ell : Completion.Surface d → Circle),
      ContMDiffOn IS (𝓡 1) ∞ ell (range (seam d side)) →
      (∀ p, ell (seam d side p) = p.1) →
      ∀ (p : Circle × Completion.SeamTime d) (v : TangentSpace IE p),
        (mfderiv IS (𝓡 1) ell (seam d side p)
          (mfderiv IE IS (seam d side) p v) : Model 1) = (v.1 : Model 1) := by
  let := (G₀ d).surfaceCharts
  let := (G₀ d).surfaceManifold
  intro ell hs he p v
  have hs' := (hs.contMDiffAt ((seamOpen d side).isOpen_range.mem_nhds ⟨p, rfl⟩)).mdifferentiableAt
    (by simp)
  have hsm := (CompletionNormalMetricSeam.seamSurface_smooth d side).mdifferentiableAt (x := p)
    (by simp)
  have hd := (mfderiv_comp_apply p hs' hsm v).symm
  have he' : ell ∘ seam d side = (Prod.fst : Circle × Completion.SeamTime d → Circle) :=
    funext he
  rw [he'] at hd
  rw [mfderiv_fst] at hd
  exact hd

private theorem tangentLongitudeSmooth {K : Representative} (d : ImmersedDisk K)
    (ell : Completion.Surface d → Circle) :
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∀ (U : Set (Completion.Surface d)), IsOpen U → ContMDiffOn IS (𝓡 1) ∞ ell U →
      ContMDiffOn (𝓡 2).tangent (𝓡 1).tangent ∞ (tangentMap IS (𝓡 1) ell)
        (Bundle.TotalSpace.proj ⁻¹' U) := by
  let := (G₀ d).surfaceCharts
  let := (G₀ d).surfaceManifold
  intro U hu h
  apply (h.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu.uniqueMDiffOn).congr
  intro w hw
  have hx : w.proj ∈ U := hw
  have hm := (h.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt (by simp)
  exact (tangentMapWithin_eq_tangentMap (hu.uniqueMDiffOn _ hx) hm).symm

/-- Extend the exact retained pair of longitudinal covectors, including through
    both matching rims. The cutoff is one on a neighbourhood of both closed
    ends. This construction needs no global framing of the normal bundle. -/
theorem the_two_literal_longitude_covectors_extend_to_one_smooth_completed_surface_covector
    {K : Representative} (d : ImmersedDisk K) (β : Bool → LongitudeForm)
    (hβ : ∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2)) :
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∃ b : (s : Completion.Surface d) → TangentSpace IS s →L[ℝ] ℝ,
      ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
        (fun z : TangentBundle IS (Completion.Surface d) => b z.proj z.2) ∧
      (∀ e (p : Circle × Completion.EndTime)
          (v : TangentSpace IE (p.1, seamClock d p.2)),
        b (seam d e (p.1, seamClock d p.2))
          (mfderiv IE IS (seam d e) (p.1, seamClock d p.2) v) = β e p.1 v.1) ∧
      (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) := by
  classical
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  let := G.surfaceT2
  let := G.surfaceSecondCountable
  let U : Bool → Set (Completion.Surface d) := fun e => range (seam d e)
  let V := CompletionNormalMetricSeam.seamDomain d
  have hU (e : Bool) : IsOpen (U e) := (seamOpen d e).isOpen_range
  have hV : V = U true ∪ U false := rfl
  have hdis : Disjoint (U true) (U false) := CompletionNormalMetricSeam.seam_ranges_disjoint d
  choose ell hℓ hleft using smoothLongitudeInverse d
  obtain ⟨χ, hχ0, hχ1, _⟩ := CompletionNormalMetricSeam.normalCutoff_exists d
  let b_e (e : Bool) (s : Completion.Surface d) :
      TangentSpace IS s →L[ℝ] ℝ :=
    (β e (ell e s)).comp (mfderiv IS (𝓡 1) (ell e) s)
  let b (s : Completion.Surface d) : TangentSpace IS s →L[ℝ] ℝ :=
    χ s • (if s ∈ U true then b_e true s else if s ∈ U false then b_e false s else 0)
  have hloc (e : Bool) (s : Completion.Surface d) (hs : s ∈ U e) : b s = χ s • b_e e s := by
    cases e
    · have hn : s ∉ U true := fun h => Set.disjoint_left.mp hdis h hs
      simp [b, hn, hs]
    · simp [b, hs]
  refine ⟨b, ?_, ?_, ?_⟩
  · intro z
    let pr : TangentBundle IS (Completion.Surface d) → Completion.Surface d :=
      Bundle.TotalSpace.proj
    have hp : Continuous pr := FiberBundle.continuous_proj _ _
    have hpc : ContMDiff (𝓡 2).tangent IS ∞ pr := contMDiff_proj (TangentSpace IS)
    by_cases h : z.proj ∈ V
    · rw [hV] at h
      have help (e : Bool) (he : z.proj ∈ U e) :
          ContMDiffAt (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
            (fun w : TangentBundle IS (Completion.Surface d) => b w.proj w.2) z := by
        have hn : pr ⁻¹' U e ∈ 𝓝 z := ((hU e).preimage hp).mem_nhds he
        have hT := (tangentLongitudeSmooth d (ell e) (U e) (hU e) (hℓ e)).contMDiffAt hn
        have hval := ((hβ e) (tangentMap IS (𝓡 1) (ell e) z)).comp z hT
        have hmult := (χ.contMDiff.comp hpc).contMDiffAt.mul hval
        apply hmult.congr_of_eventuallyEq
        filter_upwards [hn] with w hw
        change w.proj ∈ U e at hw
        rw [hloc e w.proj hw]
        rfl
      exact h.elim (help true) (help false)
    · have h0 : ∀ᶠ s in 𝓝 z.proj, χ s = 0 :=
        hχ0.filter_mono (nhds_le_nhdsSet h)
      have h0' : ∀ᶠ w in 𝓝 z, χ (pr w) = 0 := (hp.tendsto z).eventually h0
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [h0'] with w hw
      change χ w.proj = 0 at hw
      simp [b, hw]
  · intro e p v
    let q := (p.1, seamClock d p.2)
    have hq : seam d e q ∈ U e := ⟨q, rfl⟩
    have hclosed : seam d e q ∈ CompletionNormalMetricSeam.closedEnds d := by
      rw [seamClock_restricts_end]
      exact ⟨_, rfl⟩
    have hone : χ (seam d e q) = 1 :=
      (hχ1.filter_mono (nhds_le_nhdsSet hclosed)).self_of_nhds
    change b (seam d e q) (mfderiv IE IS (seam d e) q v) = β e q.1 v.1
    rw [hloc e _ hq, hone, one_smul]
    simp only [b_e, ContinuousLinearMap.comp_apply]
    have hv := same_longitude_derivative d e (ell e) (hℓ e) (hleft e) q v
    change β e (ell e (seam d e q)) (mfderiv IS (𝓡 1) (ell e) (seam d e q)
        (mfderiv IE IS (seam d e) q v)) = _
    have hq' := hleft e q
    change β e (ell e (seam d e q)) ((mfderiv IS (𝓡 1) (ell e) (seam d e q)
        (mfderiv IE IS (seam d e) q v) : Model 1)) = _
    rw [hv, hq']
  · intro s hs
    have h0 : χ s = 0 := (hχ0.filter_mono (nhds_le_nhdsSet hs)).self_of_nhds
    simp [b, h0]

/-- The Cartan projection at the actual collar restores the smooth horizontal
    coefficient. It does not drop the longitudinal part or change a clock. -/
theorem the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
    {K : Representative} (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (freq : ℝ) (β : LongitudeForm) (r : ℝ)
    (h : NativeCollarNormalForm K A freq β r)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < r) (v : TangentSpace sourceModel x) :
    (nativeTubeMatrixPullback K A x v 0 0).im +
        freq * sourceAngularForm (x : Source) (nativeTubeSourceDerivativeEquiv K x v) =
      β x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 := by
  rw [h x hx v]
  change (((-freq * sourceAngularForm (x : Source) (nativeTubeSourceDerivativeEquiv K x v) : ℝ) : ℂ) *
      Complex.I + ((β x.1.1 (nativeTubeSourceDerivativeEquiv K x v).1 : ℝ) : ℂ) *
      Complex.I).im + _ = _
  rw [Complex.add_im, Complex.mul_im, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, mul_one]
  ring



/-- Select B only once, preserving its incoming zero real period, literal outgoing
    form, and same physical flatness. On each rim the horizontal extension
    agrees with that very B after addition of its actual angular residue. -/
theorem the_same_original_diagonal_baseline_supplies_one_collared_surface_covector :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
      let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
      (B true).val.val = (referenceB m hm x.val).form ∧
      ASDReference.BoundaryNormalForm ν ell bd ∧
      (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (v : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y v = c • BoundaryModel.generator) ∧
      (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
        incomingPreferredRealPeriod (bd false).val a = 0) ∧
      (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
        S.boundary = bd → S.BoundaryIsFlat) ∧
      ∃ (β : Bool → ((s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)) (r : Bool → ℝ),
        (∀ e, ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β e z.proj z.2) ∧
          0 < r e ∧ r e ≤ innerRadius (ASDGeometry.endKnot (K := K) e) ∧
          NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) ∧
        ∀ d : ImmersedDisk K,
          letI := (CompletionGeometryAssembly.geometryData d).surfaceCharts
          letI := (CompletionGeometryAssembly.geometryData d).surfaceManifold
          ∃ b : (s : Completion.Surface d) → TangentSpace (𝓡 2) s →L[ℝ] ℝ,
            ContMDiff (𝓡 2).tangent 𝓘(ℝ, ℝ) ∞
              (fun z : TangentBundle (𝓡 2) (Completion.Surface d) => b z.proj z.2) ∧
            (∀ e (p : Circle × Completion.EndTime)
                (v : TangentSpace Completion.surfaceEndModel (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d))),
              b (CompletionNormalMetricSeam.seamSurface d e (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)))
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) (p.1, (⟨p.2.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le p.2.property⟩ : Completion.SeamTime d)) v) =
                β e p.1 v.1) ∧
            (∀ s ∉ CompletionNormalMetricSeam.seamDomain d, b s = 0) ∧
            ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
              ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
              let k := ASDGeometry.endKnot (K := K) e
              let q := (p.1.1, (⟨t.val, (neg_lt_zero.mpr (globalCollarWidth_properties d).1).trans_le t.property⟩ : Completion.SeamTime d))
              let w := nativeTubeSourceDerivativeEquiv k p v
              b (CompletionNormalMetricSeam.seamSurface d e q)
                (mfderiv Completion.surfaceEndModel (𝓡 2)
                  (CompletionNormalMetricSeam.seamSurface d e) q (w.1, a)) =
              (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                x.val * sourceAngularForm (p : Source) w := by
  classical
  intro m hm x hx ν ell hν hc K
  obtain ⟨B, hR, hN, hdiag, hI, hcoll, hflat, _⟩ :=
    the_same_exact_two_end_boundary_retains_both_literal_native_forms_and_the_actual_cubic_lattice
      m hm x hx ν ell hν hc
  choose β r hβ hp hr hA using hcoll
  refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, fun e => ⟨hβ e, hp e, hr e, hA e⟩, ?_⟩
  intro d
  let := (G₀ d).surfaceCharts
  obtain ⟨b, hb, hEnd, hOff⟩ :=
    the_two_literal_longitude_covectors_extend_to_one_smooth_completed_surface_covector d β hβ
  refine ⟨b, hb, hEnd, hOff, ?_⟩
  intro e p hp v t a k q w
  dsimp only [q, w, k]
  have hRim := hEnd e (p.1.1, t)
    ((nativeTubeSourceDerivativeEquiv (ASDGeometry.endKnot (K := K) e) p v).1, a)
  have hCartan := the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
    (B e).val.val x.val (β e) (r e) (hA e) p hp v
  exact hRim.trans hCartan.symm

end KnotHolonomy.ProofExecution20261113.OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
