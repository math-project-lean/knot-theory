import KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMapBundle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
One new owner: the exact frozen original metric comparison14 body plus
the actual same-quotient relative Gram/T/metric/frame construction.
The old metric14 body is retained byte-for-byte after its import prefix.
Only the genuine normal-map47 owner and existing qualified normalization
are imported; their proofs are not redeclared. The original quotient,
quotient topology, original normal vectors, radius, times including zero,
normal map F_L, and old metric/representative remain unchanged.
A separate new relative metric and new T-gauged frames are explicit outputs.
This candidate is unexecuted: SOURCE, strict, restore and adoption are separate.
-/

/- BEGIN EXACT FROZEN METRIC COMPARISON14 NON-IMPORT BODY -/

/-!
Exact comparison of the already chosen quotient metric with the literal
original end coordinates. The old metric is preserved throughout. Its
pullback is a positive symmetric form, with the genuine Schur correction;
neither its equality to the Euclidean pairing nor old representative = L
is asserted.

A separate local bilinear form is constructed on the SAME actual quotient
fiber by the inverse original whole-seam quotient coordinates. This form
does give the original end parameter its exact Euclidean pairing. It adds
no norm or topology instance and changes no existing metric or chart. The
final comparison is an iff describing the exact additional equality that
would identify this local form with the old one.

The old Gram's oriented normalization consumes the existing qualified
normalizer. It is not substituted for the original end parameter: such a
substitution would change the parameter and its radius. Joint smoothness,
relative global gluing, connection/end agreement, off-axis chart realization,
ConeNormalForm, and joint Raw remain separate obligations. This file is an
unexecuted candidate and makes no native or adoption claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold InnerProductSpace Matrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalGram
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement


namespace KnotHolonomy.ContractRevision20261026.NativeActualOriginalNormalMetricComparison

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2

/-- The OLD actual quotient metric in the literal original tube-normal
coordinates. This is a pullback of the fixed metric, not a replacement. -/
def wholeSeamOriginalQuotientGram (G : Geometry d) (side : Bool) (p : Surface d) :
    LinearMap.BilinForm ℝ N2 :=
  (actualNormalQuotientMetric G p).compl₁₂
    (wholeSeamNormalQuotientMap G side p) (wholeSeamNormalQuotientMap G side p)

theorem wholeSeamOriginalQuotientGram_apply (G : Geometry d) (side : Bool)
    (p : Surface d) (u v : N2) :
    wholeSeamOriginalQuotientGram G side p u v =
      actualNormalQuotientMetric G p
        (wholeSeamNormalQuotientMap G side p u)
        (wholeSeamNormalQuotientMap G side p v) := rfl

theorem wholeSeamOriginalQuotientGram_symmetric (G : Geometry d) (side : Bool)
    (p : Surface d) (u v : N2) :
    wholeSeamOriginalQuotientGram G side p u v =
      wholeSeamOriginalQuotientGram G side p v u :=
  actualNormalQuotientMetric_symmetric G p _ _

theorem wholeSeamOriginalQuotientGram_positive (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (v : N2) (hv : v ≠ 0) :
    0 < wholeSeamOriginalQuotientGram G side p v v := by
  apply actualNormalQuotientMetric_positive G p
  intro hz
  apply hv
  exact (wholeSeamNormalQuotientMap_bijective G side p hp).1
    (hz.trans (map_zero (wholeSeamNormalQuotientMap G side p)).symm)

/-- The actual correction term from the old metric's tangential projection.
The tangent basis is supplied by the existing actual normalized chart at p.
There is no orthogonality or Euclidean-pairing premise. -/
theorem wholeSeamOriginalQuotientGram_schur (G : Geometry d) (side : Bool)
    (p : Surface d) (u v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let B := actualAmbientMetricBilin G p
    let b := surfaceTangentBasis G (givenNormalizedNormalCharts G p) p
      (givenNormalizedNormalCharts_cover G p)
    let V := wholeSeamNormalVelocity G side (surfaceMap d p)
    wholeSeamOriginalQuotientGram G side p u v =
      B (V u) (V v) - tangentPairings B b (V u) ⬝ᵥ
        ((tangentGram B b)⁻¹ *ᵥ tangentPairings B b (V v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact quotient_metric_schur (actualAmbientMetricBilin G p)
    (actualAmbientMetricBilin_positive G p) (actualAmbientMetricBilin_symmetric G p)
    (surfaceTangentBasis G (givenNormalizedNormalCharts G p) p
      (givenNormalizedNormalCharts_cover G p))
    (wholeSeamNormalVelocity G side (surfaceMap d p) u)
    (wholeSeamNormalVelocity G side (surfaceMap d p) v)

/-- Existing generic normalization applies to this actual old Gram. The
explicit N is retained: this does not identify the normalized vector with
the original vector used in the original end agreement. -/
theorem wholeSeamOriginalQuotientGram_normalized_pairing (G : Geometry d)
    (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) (u v : N2) :
    actualNormalQuotientMetric G p
      (wholeSeamNormalQuotientMap G side p
        (normalizer (wholeSeamOriginalQuotientGram G side p) u))
      (wholeSeamNormalQuotientMap G side p
        (normalizer (wholeSeamOriginalQuotientGram G side p) v)) = inner ℝ u v :=
  normalizer_bilinear (wholeSeamOriginalQuotientGram G side p)
    (wholeSeamOriginalQuotientGram_symmetric G side p)
    (wholeSeamOriginalQuotientGram_positive G side p hp) u v

theorem wholeSeamOriginalQuotientGram_normalizer_det_positive (G : Geometry d)
    (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    0 < LinearMap.det (normalizer (wholeSeamOriginalQuotientGram G side p)).toLinearMap :=
  normalizer_det_positive (wholeSeamOriginalQuotientGram G side p)
    (wholeSeamOriginalQuotientGram_symmetric G side p)
    (wholeSeamOriginalQuotientGram_positive G side p hp)

/-- A NEW explicit LOCAL bilinear form on the SAME actual quotient. Its
coordinates are the inverse of the literal original end quotient map. This
definition installs no norm/topology and does not modify the old metric. -/
def wholeSeamIntrinsicNormalMetric (G : Geometry d) (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    LinearMap.BilinForm ℝ (ActualNormalQuotient G p) :=
  let e := wholeSeamNormalQuotientEquiv G side p hp
  LinearMap.mk₂ ℝ (fun q r => inner ℝ (e.symm q) (e.symm r))
    (by intro q r w; simp only [map_add, inner_add_left])
    (by intro c q r; simp only [map_smul, real_inner_smul_left, smul_eq_mul])
    (by intro q r w; simp only [map_add, inner_add_right])
    (by intro c q r; simp only [map_smul, real_inner_smul_right, smul_eq_mul])

theorem wholeSeamIntrinsicNormalMetric_apply (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q r : ActualNormalQuotient G p) :
    wholeSeamIntrinsicNormalMetric G side p hp q r =
      inner ℝ ((wholeSeamNormalQuotientEquiv G side p hp).symm q)
        ((wholeSeamNormalQuotientEquiv G side p hp).symm r) := rfl

theorem wholeSeamIntrinsicNormalMetric_symmetric (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q r : ActualNormalQuotient G p) :
    wholeSeamIntrinsicNormalMetric G side p hp q r =
      wholeSeamIntrinsicNormalMetric G side p hp r q := by
  rw [wholeSeamIntrinsicNormalMetric_apply, wholeSeamIntrinsicNormalMetric_apply]
  exact real_inner_comm _ _

theorem wholeSeamIntrinsicNormalMetric_positive (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target)
    (q : ActualNormalQuotient G p) (hq : q ≠ 0) :
    0 < wholeSeamIntrinsicNormalMetric G side p hp q q := by
  rw [wholeSeamIntrinsicNormalMetric_apply]
  apply real_inner_self_pos.mpr
  intro hz
  apply hq
  exact (wholeSeamNormalQuotientEquiv G side p hp).symm.injective
    (hz.trans (map_zero (wholeSeamNormalQuotientEquiv G side p hp).symm).symm)

/-- The original parameter is isometric for this explicitly constructed
local form, without a replacement vector or a rescaling of the radius. -/
theorem wholeSeamIntrinsicNormalMetric_original_pairing (G : Geometry d)
    (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) (u v : N2) :
    wholeSeamIntrinsicNormalMetric G side p hp
      (wholeSeamNormalQuotientMap G side p u)
      (wholeSeamNormalQuotientMap G side p v) = inner ℝ u v := by
  let e := wholeSeamNormalQuotientEquiv G side p hp
  change inner ℝ (e.symm (e u)) (e.symm (e v)) = inner ℝ u v
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Exactly the missing identification with the OLD quotient metric. The
iff records the obligation; neither side is silently supplied as true. -/
theorem wholeSeamIntrinsicNormalMetric_eq_original_iff (G : Geometry d)
    (side : Bool) (p : Surface d)
    (hp : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target) :
    wholeSeamIntrinsicNormalMetric G side p hp = actualNormalQuotientMetric G p ↔
      ∀ u v : N2, wholeSeamOriginalQuotientGram G side p u v = inner ℝ u v := by
  constructor
  · intro h u v
    change actualNormalQuotientMetric G p
      (wholeSeamNormalQuotientMap G side p u)
      (wholeSeamNormalQuotientMap G side p v) = inner ℝ u v
    rw [← h]
    exact wholeSeamIntrinsicNormalMetric_original_pairing G side p hp u v
  · intro h
    apply LinearMap.ext
    intro q
    apply LinearMap.ext
    intro r
    obtain ⟨u, rfl⟩ := (wholeSeamNormalQuotientMap_bijective G side p hp).2 q
    obtain ⟨v, rfl⟩ := (wholeSeamNormalQuotientMap_bijective G side p hp).2 r
    exact (wholeSeamIntrinsicNormalMetric_original_pairing G side p hp u v).trans
      (h u v).symm

/-- The literal frozen originalEndQuotientVector, at EVERY original EndTime
including zero, has this pairing for the NEW explicit local form. The old
quotient metric is not identified with it. -/
theorem wholeSeamIntrinsicNormalMetric_originalEnd_pairing (G : Geometry d)
    (side : Bool) (c : Circle) (t : EndTime) (u v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    wholeSeamIntrinsicNormalMetric G side (originalEndSurfacePoint d side c t)
      (wholeSeamTube_closed_end_subset_target G side
        (originalEndSurfacePoint_mem_closed d side c t))
      (originalEndQuotientVector G side c t u)
      (originalEndQuotientVector G side c t v) = inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact wholeSeamIntrinsicNormalMetric_original_pairing G side
    (originalEndSurfacePoint d side c t)
    (wholeSeamTube_closed_end_subset_target G side
      (originalEndSurfacePoint_mem_closed d side c t)) u v

end KnotHolonomy.ContractRevision20261026.NativeActualOriginalNormalMetricComparison
end

/- END EXACT FROZEN METRIC COMPARISON14 NON-IMPORT BODY -/

/- BEGIN ACTUAL SAME-QUOTIENT RELATIVE METRIC CONSTRUCTION -/
/-!
Explicit relative metric construction on the SAME actual quotient bundle.
The old quotient metric, old representative, and old normalized atlas remain
unchanged. Original end Gram coefficients are computed from the old metric
in the literal original tube-normal coordinates; they are not set to I.
All smoothness claims below are joint total-space or actual base-variable
claims, derived from the concrete original maps.

This is an active, unexecuted proof source. No native or adoption claim.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace Matrix
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025.NativeActualWholeSeamTubeCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientMetric
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientCoordinates
open KnotHolonomy.ContractRevision20261025.NativeActualNormalQuotientBundle
open KnotHolonomy.ContractRevision20261025.NativeActualNormalBundleCore
open KnotHolonomy.ContractRevision20261025.NativeActualNormalizedNormalCharts
open KnotHolonomy.ContractRevision20261025.NativeNormalDiskThom
open KnotHolonomy.ContractRevision20261025.NativeActualNormalMapComposition
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalGram
open KnotHolonomy.ContractRevision20261025.NativePositiveNormalGramInterpolation
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualWholeSeamLiftSmooth
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeQuotientLift
open KnotHolonomy.ContractRevision20261026.NativeActualNormalQuotientProjection
open KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalEndAgreement
open KnotHolonomy.ContractRevision20261026.NativeActualOriginalNormalMetricComparison



namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMetric

variable {K : Representative} {d : ImmersedDisk K}
local notation "N2" => KnotHolonomy.Family.KnotNormalTwoFrame.E2
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "IP" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 4))
local notation "ISN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, N2))

/-- Original surface points in the actual whole-seam tube target. -/
def wholeSeamSurfaceNormalDomain (G : Geometry d) (side : Bool) : Set (Surface d) :=
  (surfaceMap d) ⁻¹' (wholeSeamTubeHomeomorph G side).target

theorem wholeSeamSurfaceNormalDomain_isOpen (G : Geometry d) (side : Bool) :
    IsOpen (wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (wholeSeamTubeHomeomorph G side).open_target.preimage
    G.surfaceEmbedding.isImmersion.contMDiff.continuous

/-- The actual ambient normal velocity over its identical original surface base. -/
def wholeSeamSurfaceNormalPullback (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Surface d × N2 → TotalSpace (Model 4) (ActualSurfaceAmbientTangent G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun z => TotalSpace.mk' (E := ActualSurfaceAmbientTangent G) (Model 4) z.1
    (wholeSeamNormalVelocity G side (surfaceMap d z.1) z.2)

/-- Joint smoothness over every actual surface point in the whole-seam domain. -/
theorem wholeSeamSurfaceNormalPullback_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
      FiberBundle.pullback (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
      VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
        (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
    letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
      ContMDiffVectorBundle.pullback (Model 4)
        (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
    ContMDiffOn ISN IP ∞ (wholeSeamSurfaceNormalPullback G side)
      (wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  let U := wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)
  let pairMap : Surface d × N2 → Ambient d × N2 :=
    fun z => (surfaceMap d z.1, z.2)
  have hpair : ContMDiff ISN ((𝓡 4).prod 𝓘(ℝ, N2)) ∞ pairMap :=
    (G.surfaceEmbedding.isImmersion.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hmaps : MapsTo pairMap U
      ((wholeSeamTubeHomeomorph G side).target ×ˢ (univ : Set N2)) :=
    fun z hz => ⟨hz.1, mem_univ _⟩
  have hcomp := (wholeSeamNormalVelocityTotal_contMDiffOn G side).comp
    hpair.contMDiffOn hmaps
  let ambientParameter : Surface d × N2 → TangentBundle (𝓡 4) (Ambient d) :=
    fun z => TotalSpace.mk' (E := (TangentSpace (𝓡 4) : Ambient d → Type _))
      (Model 4) (surfaceMap d z.1) (wholeSeamNormalVelocity G side (surfaceMap d z.1) z.2)
  have hambient : ContMDiffOn ISN (𝓡 4).tangent ∞ ambientParameter U := by
    refine hcomp.congr ?_
    intro z hz
    exact (wholeSeamNormalVelocityTotal_apply G side (surfaceMap d z.1) hz.1 z.2).symm
  intro z₀ hz₀
  have hc := ((Bundle.contMDiffAt_totalSpace (IB := 𝓡 4) (IM := ISN)
    (n := ∞) (f := ambientParameter) (x₀ := z₀)).mp
      (hambient.contMDiffAt
        (((wholeSeamSurfaceNormalDomain_isOpen G side).prod isOpen_univ).mem_nhds hz₀))).2
  have hout : ContMDiffAt ISN IP ∞ (wholeSeamSurfaceNormalPullback G side) z₀ := by
    apply (Bundle.contMDiffAt_totalSpace (IB := 𝓡 2) (IM := ISN)
      (n := ∞) (f := wholeSeamSurfaceNormalPullback G side) (x₀ := z₀)).mpr
    refine ⟨contMDiffAt_fst, ?_⟩
    change ContMDiffAt ISN 𝓘(ℝ, Model 4) ∞
      (fun z : Surface d × N2 =>
        (trivializationAt (Model 4) (TangentSpace (𝓡 4) : Ambient d → Type _)
          (surfaceMap d z₀.1) (ambientParameter z)).2) z₀
    exact hc
  exact hout.contMDiffWithinAt

/-- The literal original tube-normal class as one total-space map. -/
def wholeSeamSurfaceQuotientTotal (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    Surface d × N2 → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun z => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) z.1
    (wholeSeamNormalQuotientMap G side z.1 z.2)

theorem wholeSeamSurfaceQuotientTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn ISN IN ∞ (wholeSeamSurfaceQuotientTotal G side)
      (wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI : FiberBundle (Model 4) (ActualSurfaceAmbientTangent G) :=
    FiberBundle.pullback (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : VectorBundle ℝ (Model 4) (ActualSurfaceAmbientTangent G) :=
    VectorBundle.pullback (𝕜 := ℝ) (F := Model 4)
      (E := (TangentSpace (𝓡 4) : Ambient d → Type _)) (actualSurfaceSmoothMap G)
  letI : ContMDiffVectorBundle ∞ (Model 4) (ActualSurfaceAmbientTangent G) (𝓡 2) :=
    ContMDiffVectorBundle.pullback (Model 4)
      (TangentSpace (𝓡 4) : Ambient d → Type _) (𝓡 2) (actualSurfaceSmoothMap G)
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change ContMDiffOn ISN IN ∞
    (actualSurfaceTangentQuotientTotal G ∘ wholeSeamSurfaceNormalPullback G side) _
  exact (actualSurfaceTangentQuotientTotal_contMDiff G).comp_contMDiffOn
    (wholeSeamSurfaceNormalPullback_contMDiffOn G side)

/-- The preserved old metric in its existing orthonormal actual quotient
trivialization. No Gram identity is asserted for the original end frame. -/
theorem actualQuotientMetric_trivialization_pairing (G : Geometry d)
    (s p : Surface d) (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    ∀ q r : ActualNormalQuotient G p,
      actualNormalQuotientMetric G p q r =
        inner ℝ
          (actualNormalTrivialization G s (TotalSpace.mk' (Model 2) p q)).2
          (actualNormalTrivialization G s (TotalSpace.mk' (Model 2) p r)).2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  intro q r
  let e := chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp
  rw [actualNormalTrivialization_actual_quotient G s p hp,
    actualNormalTrivialization_actual_quotient G s p hp]
  have h := givenNormalizedNormalCharts_quotientMetric G s p hp (e.symm q) (e.symm r)
  change actualNormalQuotientMetric G p (e (e.symm q)) (e (e.symm r)) =
    inner ℝ (e.symm q) (e.symm r) at h
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  exact h

/-- Every actual coefficient of the old end Gram is C∞ in the original
surface variable on the full actual whole-seam domain. -/
theorem wholeSeamOriginalQuotientGram_contMDiffOn (G : Geometry d) (side : Bool)
    (u v : N2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
      (fun p => wholeSeamOriginalQuotientGram G side p u v)
      (wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro p hp
  have hq (w : N2) : ContMDiffAt (𝓡 2) IN ∞
      (fun x : Surface d => TotalSpace.mk' (E := ActualNormalQuotient G)
        (Model 2) x (wholeSeamNormalQuotientMap G side x w)) p := by
    have h := (wholeSeamSurfaceQuotientTotal_contMDiffOn G side).contMDiffAt
      (((wholeSeamSurfaceNormalDomain_isOpen G side).prod isOpen_univ).mem_nhds
        (show (p, w) ∈ wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2) from
          ⟨hp, mem_univ _⟩))
    exact h.comp p (contMDiffAt_id.prodMk contMDiffAt_const)
  have hu := (Bundle.contMDiffAt_totalSpace.mp (hq u)).2
  have hv := (Bundle.contMDiffAt_totalSpace.mp (hq v)).2
  have hi := (contDiff_inner (𝕜 := ℝ)).comp_contMDiffAt (hu.prodMk_space hv)
  have heq : (fun x => wholeSeamOriginalQuotientGram G side x u v) =ᶠ[𝓝 p]
      (fun x => inner ℝ
        (actualNormalTrivialization G p
          (TotalSpace.mk' (Model 2) x (wholeSeamNormalQuotientMap G side x u))).2
        (actualNormalTrivialization G p
          (TotalSpace.mk' (Model 2) x (wholeSeamNormalQuotientMap G side x v))).2) := by
    filter_upwards [(normalizedBaseSet_isOpen G p).mem_nhds
      (givenNormalizedNormalCharts_cover G p)] with x hx
    exact actualQuotientMetric_trivialization_pairing G p x hx _ _
  exact (hi.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- A total formula for the inverse original quotient coordinate. The old
representative is used only to evaluate the well-defined quotient coordinate;
no equality with the new relative lift is needed or asserted. -/
def wholeSeamQuotientCoordinateTotal (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → N2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => wholeSeamNormalCoordinate G side (surfaceMap d q.proj)
    (actualNormalQuotientRepresentative G q.proj q.snd)

theorem wholeSeamQuotientCoordinateTotal_eq_symm (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalQuotient G p,
      wholeSeamQuotientCoordinateTotal G side (TotalSpace.mk' (Model 2) p q) =
        (wholeSeamNormalQuotientContinuousEquiv G side p hp).symm q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  change wholeSeamNormalCoordinate G side (surfaceMap d p)
    (actualNormalQuotientRepresentative G p q) =
      (wholeSeamNormalQuotientEquiv G side p hp).symm q
  have h := wholeSeamNormalQuotientEquiv_symm_mkQ G side p hp
    (actualNormalQuotientRepresentative G p q)
  rw [actualNormalQuotientRepresentative_class] at h
  exact h.symm

theorem wholeSeamQuotientCoordinateTotal_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN 𝓘(ℝ, N2) ∞ (wholeSeamQuotientCoordinateTotal G side)
      ((TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹'
        wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let R : ActualNormalTotalSpace G → TangentBundle (𝓡 4) (Ambient d) :=
    actualRepresentativeTotal G
  let normalCoord : TangentBundle (𝓡 4) (Ambient d) → N2 :=
    fun w => wholeSeamNormalCoordinate G side w.proj w.snd
  let U := (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹'
    wholeSeamSurfaceNormalDomain G side
  let V := (TotalSpace.proj : TangentBundle (𝓡 4) (Ambient d) → Ambient d) ⁻¹'
    (wholeSeamTubeHomeomorph G side).target
  have hR : ContMDiff IN (𝓡 4).tangent ∞ R := actualRepresentativeTotal_contMDiff G
  have hC : ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, N2) ∞ normalCoord V :=
    wholeSeamNormalCoordinateTotal_contMDiffOn G side
  have hmap : MapsTo R U V := by
    intro q hq
    exact hq
  change ContMDiffOn IN 𝓘(ℝ, N2) ∞ (normalCoord ∘ R) U
  exact hC.comp hR.contMDiffOn hmap

/-- The existing explicit positive normalizer, with its actual end Gram,
is smooth in the original manifold base. Only its scalar analytic formulas
are transported to the manifold; its algebraic normalization is reused. -/
theorem wholeSeamOriginalNormalizer_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, N2 →L[ℝ] N2) ∞
      (fun p => normalizer (wholeSeamOriginalQuotientGram G side p))
      (wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let H := wholeSeamOriginalQuotientGram G side
  let U := wholeSeamSurfaceNormalDomain G side
  have h00 : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun p => gramFirst (H p)) U :=
    wholeSeamOriginalQuotientGram_contMDiffOn G side _ _
  have h01 : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun p => gramCross (H p)) U :=
    wholeSeamOriginalQuotientGram_contMDiffOn G side _ _
  have h11 : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun p => gramSecond (H p)) U :=
    wholeSeamOriginalQuotientGram_contMDiffOn G side _ _
  have ha : ∀ p ∈ U, gramFirst (H p) ≠ 0 := by
    intro p hp
    exact ne_of_gt (gramFirst_positive (H p)
      (wholeSeamOriginalQuotientGram_positive G side p hp))
  have hd : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞ (fun p => gramSchur (H p)) U :=
    h11.sub ((h01.pow 2).div₀ h00 ha)
  have hdn : ∀ p ∈ U, gramSchur (H p) ≠ 0 := by
    intro p hp
    exact ne_of_gt (gramSchur_positive (H p)
      (wholeSeamOriginalQuotientGram_symmetric G side p)
      (wholeSeamOriginalQuotientGram_positive G side p hp))
  have hsa : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
      (fun p => Real.sqrt (gramFirst (H p))) U :=
    fun p hp => (Real.contDiffAt_sqrt (ha p hp)).contMDiffAt.comp_contMDiffWithinAt p (h00 p hp)
  have hsd : ContMDiffOn (𝓡 2) 𝓘(ℝ) ∞
      (fun p => Real.sqrt (gramSchur (H p))) U :=
    fun p hp => (Real.contDiffAt_sqrt (hdn p hp)).contMDiffAt.comp_contMDiffWithinAt p (hd p hp)
  have hsan : ∀ p ∈ U, Real.sqrt (gramFirst (H p)) ≠ 0 := by
    intro p hp
    exact ne_of_gt (Real.sqrt_pos.mpr (gramFirst_positive (H p)
      (wholeSeamOriginalQuotientGram_positive G side p hp)))
  have hsdn : ∀ p ∈ U, Real.sqrt (gramSchur (H p)) ≠ 0 := by
    intro p hp
    exact ne_of_gt (Real.sqrt_pos.mpr (gramSchur_positive (H p)
      (wholeSeamOriginalQuotientGram_symmetric G side p)
      (wholeSeamOriginalQuotientGram_positive G side p hp)))
  have hfirst : ContMDiffOn (𝓡 2) 𝓘(ℝ, N2) ∞
      (fun p => normalizedFirst (H p)) U :=
    (hsa.inv₀ hsan).smul
      (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 0))
  have hsecond : ContMDiffOn (𝓡 2) 𝓘(ℝ, N2) ∞
      (fun p => normalizedSecond (H p)) U :=
    (hsd.inv₀ hsdn).smul
      ((contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 1)).sub
        ((h01.div₀ h00 ha).smul
          (contMDiffOn_const (c := EuclideanSpace.basisFun (Fin 2) ℝ 0))))
  intro p hp
  exact ((ContinuousLinearMap.smulRightL ℝ N2 N2
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0)).contDiff.comp_contMDiffWithinAt
        (hfirst p hp)).add
    ((ContinuousLinearMap.smulRightL ℝ N2 N2
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1)).contDiff.comp_contMDiffWithinAt
        (hsecond p hp))

/-- The actual inverse normalizer is smooth on exactly that positive domain. -/
theorem wholeSeamOriginalInverseNormalizer_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, N2 →L[ℝ] N2) ∞
      (fun p => ContinuousLinearMap.inverse
        (normalizer (wholeSeamOriginalQuotientGram G side p)))
      (wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp
  have hInv : ContDiffAt ℝ ∞
      (ContinuousLinearMap.inverse : (N2 →L[ℝ] N2) → (N2 →L[ℝ] N2))
      (normalizer (wholeSeamOriginalQuotientGram G side p)) :=
    contDiffAt_map_inverse (n := ∞)
      (normalizerEquiv (wholeSeamOriginalQuotientGram G side p)
        (wholeSeamOriginalQuotientGram_symmetric G side p)
        (wholeSeamOriginalQuotientGram_positive G side p hp))
  exact hInv.contMDiffAt.comp_contMDiffWithinAt p
    (wholeSeamOriginalNormalizer_contMDiffOn G side p hp)

/-- A smooth [0,1]-valued cutoff on the SAME original surface, equal to one
on the ENTIRE original closed end and with closed support inside its actual
whole-seam domain. No compactness of that end is assumed. -/
theorem exists_actualRelativeNormalCutoff (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∃ χ : C^∞⟮𝓡 2, Surface d; 𝓘(ℝ), ℝ⟯,
      (∀ p, χ p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, surfaceMap d p ∈ actualClosedEndTube d side → χ p = 1) ∧
      tsupport (χ : Surface d → ℝ) ⊆ wholeSeamSurfaceNormalDomain G side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := G.surfaceT2
  letI := G.surfaceSecondCountable
  letI : LocallyCompactSpace (Surface d) :=
    ChartedSpace.locallyCompactSpace (Model 2) (Surface d)
  letI : SigmaCompactSpace (Surface d) := inferInstance
  letI : NormalSpace (Surface d) := inferInstance
  let U := wholeSeamSurfaceNormalDomain G side
  let A : Set (Surface d) := (surfaceMap d) ⁻¹' actualClosedEndTube d side
  have hU : IsOpen U := wholeSeamSurfaceNormalDomain_isOpen G side
  have hA : IsClosed A := (actualClosedEndTube_isClosed d side).preimage
    G.surfaceEmbedding.isImmersion.contMDiff.continuous
  have hAU : A ⊆ U := fun p hp => wholeSeamTube_closed_end_subset_target G side hp
  have hdisj : Disjoint Uᶜ A := by
    exact Set.disjoint_left.mpr (fun p hp hpa => hp (hAU hpa))
  obtain ⟨χ, h0, h1, hχ⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 2)
      hU.isClosed_compl hA hdisj (n := (⊤ : ℕ∞))
  refine ⟨χ, hχ, ?_, ?_⟩
  · intro p hp
    exact h1.self_of_nhdsSet p hp
  · intro p hp
    by_contra hn
    have hz : (χ : Surface d → ℝ) =ᶠ[𝓝 p] 0 :=
      h0.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hp

/-- An actual selected cutoff supplied by the preceding G-only theorem. -/
def actualRelativeNormalCutoff (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    C^∞⟮𝓡 2, Surface d; 𝓘(ℝ), ℝ⟯ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact Classical.choose (exists_actualRelativeNormalCutoff G side)

theorem actualRelativeNormalCutoff_properties (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (∀ p, actualRelativeNormalCutoff G side p ∈ Icc (0 : ℝ) 1) ∧
    (∀ p, surfaceMap d p ∈ actualClosedEndTube d side →
      actualRelativeNormalCutoff G side p = 1) ∧
    tsupport (actualRelativeNormalCutoff G side : Surface d → ℝ) ⊆
      wholeSeamSurfaceNormalDomain G side := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact Classical.choose_spec (exists_actualRelativeNormalCutoff G side)

/-- The concrete matrix (1-χ)id+χN_H^{-1} in the ORIGINAL N2 coordinates.
Both χ and H are the actual suppliers above. -/
def actualRelativeNormalBlend (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    N2 →L[ℝ] N2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (1 - actualRelativeNormalCutoff G side p) • ContinuousLinearMap.id ℝ N2 +
    actualRelativeNormalCutoff G side p •
      ContinuousLinearMap.inverse (normalizer (wholeSeamOriginalQuotientGram G side p))

/-- Exact identification with the already qualified positive interpolation. -/
theorem actualRelativeNormalBlend_eq_originalInterpolation (G : Geometry d)
    (side : Bool) (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeNormalBlend G side p =
      inverseNormalizerBlend (wholeSeamOriginalQuotientGram G side p)
        (wholeSeamOriginalQuotientGram_symmetric G side p)
        (wholeSeamOriginalQuotientGram_positive G side p hp)
        (actualRelativeNormalCutoff G side p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let H := wholeSeamOriginalQuotientGram G side p
  let e := normalizerEquiv H (wholeSeamOriginalQuotientGram_symmetric G side p)
    (wholeSeamOriginalQuotientGram_positive G side p hp)
  have hi : ContinuousLinearMap.inverse (normalizer H) = e.symm.toContinuousLinearMap :=
    ContinuousLinearMap.inverse_equiv e
  apply ContinuousLinearMap.ext
  intro v
  rw [inverseNormalizerBlend_apply]
  change (1 - actualRelativeNormalCutoff G side p) • v +
    actualRelativeNormalCutoff G side p • ContinuousLinearMap.inverse (normalizer H) v = _
  rw [hi]
  rfl

theorem actualRelativeNormalBlend_isInvertible (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualRelativeNormalBlend G side p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [actualRelativeNormalBlend_eq_originalInterpolation G side p hp]
  exact inverseNormalizerBlend_isInvertible _ _ _ _
    ((actualRelativeNormalCutoff_properties G side).1 p).1
    ((actualRelativeNormalCutoff_properties G side).1 p).2

theorem actualRelativeNormalBlend_det_positive (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    0 < LinearMap.det (actualRelativeNormalBlend G side p).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  rw [actualRelativeNormalBlend_eq_originalInterpolation G side p hp]
  exact inverseNormalizerBlend_det_positive _ _ _ _
    ((actualRelativeNormalCutoff_properties G side).1 p).1
    ((actualRelativeNormalCutoff_properties G side).1 p).2

theorem actualRelativeNormalBlend_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, N2 →L[ℝ] N2) ∞
      (actualRelativeNormalBlend G side) (wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  have hχ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (actualRelativeNormalCutoff G side) (wholeSeamSurfaceNormalDomain G side) :=
    (actualRelativeNormalCutoff G side).contMDiff.contMDiffOn
  exact ((contMDiffOn_const.sub hχ).smul
    (contMDiffOn_const (c := ContinuousLinearMap.id ℝ N2))).add
      (hχ.smul (wholeSeamOriginalInverseNormalizer_contMDiffOn G side))

theorem actualRelativeNormalBlend_inverse_contMDiffOn (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ContMDiffOn (𝓡 2) 𝓘(ℝ, N2 →L[ℝ] N2) ∞
      (fun p => ContinuousLinearMap.inverse (actualRelativeNormalBlend G side p))
      (wholeSeamSurfaceNormalDomain G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro p hp
  obtain ⟨e, he⟩ := actualRelativeNormalBlend_isInvertible G side p hp
  have h := contDiffAt_map_inverse (n := ∞) e
  rw [he] at h
  exact h.contMDiffAt.comp_contMDiffWithinAt p
    (actualRelativeNormalBlend_contMDiffOn G side p hp)

/-- One actual end factor on the SAME quotient, extended by identity.
The original vector is not rescaled or replaced in any end statement. -/
def actualRelativeNormalEndFactor (G : Geometry d) (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalQuotient G p →L[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  exact if hp : p ∈ wholeSeamSurfaceNormalDomain G side then
    let e := wholeSeamNormalQuotientContinuousEquiv G side p hp
    e.toContinuousLinearMap.comp ((actualRelativeNormalBlend G side p).comp
      e.symm.toContinuousLinearMap)
  else ContinuousLinearMap.id ℝ (ActualNormalQuotient G p)

/-- Literal coordinate formula on the actual whole-seam domain. -/
theorem actualRelativeNormalEndFactor_apply (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalQuotient G p,
      actualRelativeNormalEndFactor G side p q =
        wholeSeamNormalQuotientMap G side p
          (actualRelativeNormalBlend G side p
            (wholeSeamQuotientCoordinateTotal G side (TotalSpace.mk' (Model 2) p q))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  rw [wholeSeamQuotientCoordinateTotal_eq_symm G side p hp q]
  simp only [actualRelativeNormalEndFactor, dif_pos hp, ContinuousLinearMap.comp_apply]
  rfl

theorem actualRelativeNormalEndFactor_isInvertible (G : Geometry d) (side : Bool)
    (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualRelativeNormalEndFactor G side p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  by_cases hp : p ∈ wholeSeamSurfaceNormalDomain G side
  · rw [actualRelativeNormalEndFactor, dif_pos hp]
    exact (ContinuousLinearMap.isInvertible_equiv
      (f := wholeSeamNormalQuotientContinuousEquiv G side p hp)).comp
        ((actualRelativeNormalBlend_isInvertible G side p hp).comp
          (ContinuousLinearMap.isInvertible_equiv
            (f := (wholeSeamNormalQuotientContinuousEquiv G side p hp).symm)))
  · rw [actualRelativeNormalEndFactor, dif_neg hp]
    exact ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ (ActualNormalQuotient G p))

/-- At zero cutoff the actual end factor is exactly the identity, even on
points in the whole-seam domain. This is the genuine gluing identity. -/
theorem actualRelativeNormalEndFactor_eq_id_of_cutoff_zero (G : Geometry d)
    (side : Bool) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    actualRelativeNormalCutoff G side p = 0 →
      actualRelativeNormalEndFactor G side p = ContinuousLinearMap.id ℝ (ActualNormalQuotient G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  intro hχ
  by_cases hp : p ∈ wholeSeamSurfaceNormalDomain G side
  · apply ContinuousLinearMap.ext
    intro q
    rw [actualRelativeNormalEndFactor_apply G side p hp q,
      wholeSeamQuotientCoordinateTotal_eq_symm G side p hp q]
    have hB : actualRelativeNormalBlend G side p = ContinuousLinearMap.id ℝ N2 := by
      apply ContinuousLinearMap.ext
      intro v
      change (1 - actualRelativeNormalCutoff G side p) • v +
        actualRelativeNormalCutoff G side p •
          ContinuousLinearMap.inverse (normalizer (wholeSeamOriginalQuotientGram G side p)) v = v
      rw [hχ]
      simp only [sub_zero, one_smul, zero_smul, add_zero]
    rw [hB]
    change (wholeSeamNormalQuotientContinuousEquiv G side p hp)
      ((wholeSeamNormalQuotientContinuousEquiv G side p hp).symm q) = q
    exact (wholeSeamNormalQuotientContinuousEquiv G side p hp).apply_symm_apply q
  · simp only [actualRelativeNormalEndFactor, dif_neg hp]

/-- The inverse is the actual inverse matrix in the same original coordinates. -/
theorem actualRelativeNormalEndFactor_inverse_apply (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : p ∈ wholeSeamSurfaceNormalDomain G side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ q : ActualNormalQuotient G p,
      ContinuousLinearMap.inverse (actualRelativeNormalEndFactor G side p) q =
        wholeSeamNormalQuotientMap G side p
          (ContinuousLinearMap.inverse (actualRelativeNormalBlend G side p)
            (wholeSeamQuotientCoordinateTotal G side (TotalSpace.mk' (Model 2) p q))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro q
  rw [wholeSeamQuotientCoordinateTotal_eq_symm G side p hp q]
  simp only [actualRelativeNormalEndFactor, dif_pos hp,
    ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_apply]
  rfl

/-- The end factor lies in GL+ of the SAME quotient fiber. Determinants
are invariant under the actual original quotient coordinate equivalence. -/
theorem actualRelativeNormalEndFactor_det_positive (G : Geometry d) (side : Bool)
    (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    0 < LinearMap.det (actualRelativeNormalEndFactor G side p).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  by_cases hp : p ∈ wholeSeamSurfaceNormalDomain G side
  · have hp' : surfaceMap d p ∈ (wholeSeamTubeHomeomorph G side).target := hp
    let e := (wholeSeamNormalQuotientContinuousEquiv G side p hp').toLinearEquiv
    rw [actualRelativeNormalEndFactor, dif_pos hp]
    change 0 < LinearMap.det
      (e.toLinearMap ∘ₗ (actualRelativeNormalBlend G side p).toLinearMap ∘ₗ e.symm.toLinearMap)
    rw [LinearMap.det_conj]
    exact actualRelativeNormalBlend_det_positive G side p hp
  · rw [actualRelativeNormalEndFactor, dif_neg hp]
    change (0 : ℝ) < LinearMap.det (LinearMap.id : ActualNormalQuotient G p →ₗ[ℝ] _)
    rw [LinearMap.det_id]
    exact zero_lt_one

/-- The actual joint total-space action of one end factor. -/
def actualRelativeNormalEndFactorTotal (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
    (actualRelativeNormalEndFactor G side q.proj q.snd)

/-- Joint smoothness is proved from the literal coordinate formula on the
whole-seam domain and the actual identity germ outside the closed cutoff support. -/
theorem actualRelativeNormalEndFactorTotal_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN IN ∞ (actualRelativeNormalEndFactorTotal G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let U := (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹'
    wholeSeamSurfaceNormalDomain G side
  have hproj : ContMDiff IN (𝓡 2) ∞
      (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) :=
    Bundle.contMDiff_proj (F := Model 2) (IB := 𝓡 2) (ActualNormalQuotient G)
  have hU : IsOpen U := (wholeSeamSurfaceNormalDomain_isOpen G side).preimage hproj.continuous
  have hlocal : ContMDiffOn IN IN ∞ (actualRelativeNormalEndFactorTotal G side) U := by
    have hB : ContMDiffOn IN 𝓘(ℝ, N2 →L[ℝ] N2) ∞
        (fun q : ActualNormalTotalSpace G => actualRelativeNormalBlend G side q.proj) U :=
      (actualRelativeNormalBlend_contMDiffOn G side).comp
      hproj.contMDiffOn (fun q hq => hq)
    have hC : ContMDiffOn IN 𝓘(ℝ, N2) ∞ (wholeSeamQuotientCoordinateTotal G side) U :=
      wholeSeamQuotientCoordinateTotal_contMDiffOn G side
    let a : ActualNormalTotalSpace G → Surface d × N2 := fun q =>
      (q.proj, actualRelativeNormalBlend G side q.proj (wholeSeamQuotientCoordinateTotal G side q))
    have ha : ContMDiffOn IN ISN ∞ a U := hproj.contMDiffOn.prodMk (hB.clm_apply hC)
    have hmaps : MapsTo a U (wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)) :=
      fun q hq => ⟨hq, mem_univ _⟩
    have h := (wholeSeamSurfaceQuotientTotal_contMDiffOn G side).comp ha hmaps
    refine h.congr ?_
    intro q hq
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
      (actualRelativeNormalEndFactor G side q.proj q.snd) = _
    rw [actualRelativeNormalEndFactor_apply G side q.proj hq q.snd]
    rfl
  intro q
  by_cases hp : q.proj ∈ wholeSeamSurfaceNormalDomain G side
  · exact hlocal.contMDiffAt (hU.mem_nhds hp)
  · have hn : q.proj ∉ tsupport (actualRelativeNormalCutoff G side : Surface d → ℝ) :=
      fun h => hp ((actualRelativeNormalCutoff_properties G side).2.2 h)
    have hz : (actualRelativeNormalCutoff G side : Surface d → ℝ) =ᶠ[𝓝 q.proj] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    have he : actualRelativeNormalEndFactorTotal G side =ᶠ[𝓝 q] id := by
      filter_upwards [hproj.continuous.continuousAt.eventually hz] with r hr
      change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) r.proj
        (actualRelativeNormalEndFactor G side r.proj r.snd) = r
      rw [actualRelativeNormalEndFactor_eq_id_of_cutoff_zero G side r.proj hr]
      rfl
    exact (contMDiff_id : ContMDiff IN IN ∞ id).contMDiffAt.congr_of_eventuallyEq he

/-- The actual joint inverse action; no smoothness is inferred from mere
fiberwise invertibility. -/
def actualRelativeNormalEndFactorInverseTotal (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
    (ContinuousLinearMap.inverse (actualRelativeNormalEndFactor G side q.proj) q.snd)

theorem actualRelativeNormalEndFactorInverseTotal_contMDiff (G : Geometry d) (side : Bool) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN IN ∞ (actualRelativeNormalEndFactorInverseTotal G side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let U := (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) ⁻¹'
    wholeSeamSurfaceNormalDomain G side
  have hproj : ContMDiff IN (𝓡 2) ∞
      (TotalSpace.proj : ActualNormalTotalSpace G → Surface d) :=
    Bundle.contMDiff_proj (F := Model 2) (IB := 𝓡 2) (ActualNormalQuotient G)
  have hU : IsOpen U := (wholeSeamSurfaceNormalDomain_isOpen G side).preimage hproj.continuous
  have hlocal : ContMDiffOn IN IN ∞ (actualRelativeNormalEndFactorInverseTotal G side) U := by
    have hB : ContMDiffOn IN 𝓘(ℝ, N2 →L[ℝ] N2) ∞
        (fun q : ActualNormalTotalSpace G =>
          ContinuousLinearMap.inverse (actualRelativeNormalBlend G side q.proj)) U :=
      (actualRelativeNormalBlend_inverse_contMDiffOn G side).comp
      hproj.contMDiffOn (fun q hq => hq)
    have hC : ContMDiffOn IN 𝓘(ℝ, N2) ∞ (wholeSeamQuotientCoordinateTotal G side) U :=
      wholeSeamQuotientCoordinateTotal_contMDiffOn G side
    let a : ActualNormalTotalSpace G → Surface d × N2 := fun q =>
      (q.proj, ContinuousLinearMap.inverse (actualRelativeNormalBlend G side q.proj)
        (wholeSeamQuotientCoordinateTotal G side q))
    have ha : ContMDiffOn IN ISN ∞ a U := hproj.contMDiffOn.prodMk (hB.clm_apply hC)
    have hmaps : MapsTo a U (wholeSeamSurfaceNormalDomain G side ×ˢ (univ : Set N2)) :=
      fun q hq => ⟨hq, mem_univ _⟩
    have h := (wholeSeamSurfaceQuotientTotal_contMDiffOn G side).comp ha hmaps
    refine h.congr ?_
    intro q hq
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
      (ContinuousLinearMap.inverse (actualRelativeNormalEndFactor G side q.proj) q.snd) = _
    rw [actualRelativeNormalEndFactor_inverse_apply G side q.proj hq q.snd]
    rfl
  intro q
  by_cases hp : q.proj ∈ wholeSeamSurfaceNormalDomain G side
  · exact hlocal.contMDiffAt (hU.mem_nhds hp)
  · have hn : q.proj ∉ tsupport (actualRelativeNormalCutoff G side : Surface d → ℝ) :=
      fun h => hp ((actualRelativeNormalCutoff_properties G side).2.2 h)
    have hz : (actualRelativeNormalCutoff G side : Surface d → ℝ) =ᶠ[𝓝 q.proj] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    have he : actualRelativeNormalEndFactorInverseTotal G side =ᶠ[𝓝 q] id := by
      filter_upwards [hproj.continuous.continuousAt.eventually hz] with r hr
      change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) r.proj
        (ContinuousLinearMap.inverse (actualRelativeNormalEndFactor G side r.proj) r.snd) = r
      rw [actualRelativeNormalEndFactor_eq_id_of_cutoff_zero G side r.proj hr,
        ContinuousLinearMap.inverse_id]
      rfl
    exact (contMDiff_id : ContMDiff IN IN ∞ id).contMDiffAt.congr_of_eventuallyEq he

/-- The two actual positive end factors compose on the same quotient fiber.
No disjoint-support hypothesis is needed for invertibility or positivity. -/
def actualRelativeNormalAutomorphism (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalQuotient G p →L[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualRelativeNormalEndFactor G true p).comp
    (actualRelativeNormalEndFactor G false p)

theorem actualRelativeNormalAutomorphism_isInvertible (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    (actualRelativeNormalAutomorphism G p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualRelativeNormalEndFactor_isInvertible G true p).comp
    (actualRelativeNormalEndFactor_isInvertible G false p)

theorem actualRelativeNormalAutomorphism_det_positive (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    0 < LinearMap.det (actualRelativeNormalAutomorphism G p).toLinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  change 0 < LinearMap.det
    ((actualRelativeNormalEndFactor G true p).toLinearMap.comp
      (actualRelativeNormalEndFactor G false p).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (actualRelativeNormalEndFactor_det_positive G true p)
    (actualRelativeNormalEndFactor_det_positive G false p)

/-- The actual global bundle automorphism, with identical base and quotient. -/
def actualRelativeNormalAutomorphismTotal (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
    (actualRelativeNormalAutomorphism G q.proj q.snd)

theorem actualRelativeNormalAutomorphismTotal_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN IN ∞ (actualRelativeNormalAutomorphismTotal G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  change ContMDiff IN IN ∞
    (actualRelativeNormalEndFactorTotal G true ∘ actualRelativeNormalEndFactorTotal G false)
  exact (actualRelativeNormalEndFactorTotal_contMDiff G true).comp
    (actualRelativeNormalEndFactorTotal_contMDiff G false)

/-- The literal inverse CLM on every original quotient fiber. -/
def actualRelativeNormalAutomorphismInverseTotal (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ActualNormalTotalSpace G → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact fun q => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
    (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G q.proj) q.snd)

theorem actualRelativeNormalAutomorphismInverseTotal_contMDiff (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiff IN IN ∞ (actualRelativeNormalAutomorphismInverseTotal G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have he : actualRelativeNormalAutomorphismInverseTotal G =
      actualRelativeNormalEndFactorInverseTotal G false ∘
        actualRelativeNormalEndFactorInverseTotal G true := by
    funext q
    change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
      (ContinuousLinearMap.inverse ((actualRelativeNormalEndFactor G true q.proj).comp
        (actualRelativeNormalEndFactor G false q.proj)) q.snd) = _
    rw [(actualRelativeNormalEndFactor_isInvertible G true q.proj).inverse_comp_apply_of_left]
    rfl
  rw [he]
  exact (actualRelativeNormalEndFactorInverseTotal_contMDiff G false).comp
    (actualRelativeNormalEndFactorInverseTotal_contMDiff G true)

/-- The actual global total-space homeomorphism with the already proved
smooth forward and inverse actions. Both inverse identities are the actual
fiberwise inverse identities, and the original quotient topology is kept. -/
def actualRelativeNormalAutomorphismHomeomorph (G : Geometry d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ActualNormalTotalSpace G ≃ₜ ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact
    { toFun := actualRelativeNormalAutomorphismTotal G
      invFun := actualRelativeNormalAutomorphismInverseTotal G
      left_inv := by
        intro q
        change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
          (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G q.proj)
            (actualRelativeNormalAutomorphism G q.proj q.snd)) = q
        rw [(actualRelativeNormalAutomorphism_isInvertible G q.proj).inverse_apply_self]
      right_inv := by
        intro q
        change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) q.proj
          (actualRelativeNormalAutomorphism G q.proj
            (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G q.proj) q.snd)) = q
        rw [(actualRelativeNormalAutomorphism_isInvertible G q.proj).self_apply_inverse]
      continuous_toFun := (actualRelativeNormalAutomorphismTotal_contMDiff G).continuous
      continuous_invFun := (actualRelativeNormalAutomorphismInverseTotal_contMDiff G).continuous }

/-- The two actual whole-seam surface domains are disjoint because their
original ambient whole-seam targets are disjoint. This is derived, not assumed. -/
theorem wholeSeamSurfaceNormalDomain_disjoint (G : Geometry d) :
    Disjoint (wholeSeamSurfaceNormalDomain G true) (wholeSeamSurfaceNormalDomain G false) := by
  apply Set.disjoint_left.mpr
  intro p ht hf
  have ht' : surfaceMap d p ∈ actualWholeSeamTubeOpen G true := by
    change surfaceMap d p ∈ (actualWholeSeamTubeOpen G true : Set (Ambient d))
    rw [← wholeSeamTubeHomeomorph_target G true]
    exact ht
  have hf' : surfaceMap d p ∈ actualWholeSeamTubeOpen G false := by
    change surfaceMap d p ∈ (actualWholeSeamTubeOpen G false : Set (Ambient d))
    rw [← wholeSeamTubeHomeomorph_target G false]
    exact hf
  exact Set.disjoint_left.mp (actualWholeSeamTubeOpen_disjoint G) ht' hf'

/-- On every original closed end point the other factor is the identity,
and the chosen end factor is exactly e N_H^{-1} e^{-1}. This uses the actual
cutoff's value one on the ENTIRE original closed end, including time zero. -/
theorem actualRelativeNormalAutomorphism_closedEnd (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    let e := wholeSeamNormalQuotientContinuousEquiv G side p
      (wholeSeamTube_closed_end_subset_target G side hp)
    actualRelativeNormalAutomorphism G p =
      e.toContinuousLinearMap.comp
        ((ContinuousLinearMap.inverse (normalizer (wholeSeamOriginalQuotientGram G side p))).comp
          e.symm.toContinuousLinearMap) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  classical
  have hU : p ∈ wholeSeamSurfaceNormalDomain G side :=
    wholeSeamTube_closed_end_subset_target G side hp
  have hother : p ∉ wholeSeamSurfaceNormalDomain G (!side) := by
    cases side with
    | false => exact fun h => Set.disjoint_left.mp (wholeSeamSurfaceNormalDomain_disjoint G) h hU
    | true => exact fun h => Set.disjoint_left.mp (wholeSeamSurfaceNormalDomain_disjoint G) hU h
  have hidentity : actualRelativeNormalEndFactor G (!side) p =
      ContinuousLinearMap.id ℝ (ActualNormalQuotient G p) := by
    simp only [actualRelativeNormalEndFactor, dif_neg hother]
  have hself : actualRelativeNormalAutomorphism G p = actualRelativeNormalEndFactor G side p := by
    cases side with
    | false =>
        change actualRelativeNormalEndFactor G true p =
          ContinuousLinearMap.id ℝ (ActualNormalQuotient G p) at hidentity
        change (actualRelativeNormalEndFactor G true p).comp
          (actualRelativeNormalEndFactor G false p) = _
        rw [hidentity, ContinuousLinearMap.id_comp]
    | true =>
        change actualRelativeNormalEndFactor G false p =
          ContinuousLinearMap.id ℝ (ActualNormalQuotient G p) at hidentity
        change (actualRelativeNormalEndFactor G true p).comp
          (actualRelativeNormalEndFactor G false p) = _
        rw [hidentity, ContinuousLinearMap.comp_id]
  have hχ : actualRelativeNormalCutoff G side p = 1 :=
    (actualRelativeNormalCutoff_properties G side).2.1 p hp
  have hB : actualRelativeNormalBlend G side p =
      ContinuousLinearMap.inverse (normalizer (wholeSeamOriginalQuotientGram G side p)) := by
    apply ContinuousLinearMap.ext
    intro v
    change (1 - actualRelativeNormalCutoff G side p) • v +
      actualRelativeNormalCutoff G side p •
        ContinuousLinearMap.inverse (normalizer (wholeSeamOriginalQuotientGram G side p)) v = _
    rw [hχ]
    simp only [sub_self, zero_smul, one_smul, zero_add]
  rw [hself]
  simp only [actualRelativeNormalEndFactor, dif_pos hU, hB]

/-- On the SAME original normal vector, the inverse T sends its original
class e v to e (N_H v). No new end vector or smaller radius is substituted. -/
theorem actualRelativeNormalAutomorphism_inverse_closedEnd_apply (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : N2,
      ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G p)
        (wholeSeamNormalQuotientMap G side p v) =
      wholeSeamNormalQuotientMap G side p
        (normalizer (wholeSeamOriginalQuotientGram G side p) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  let hU := wholeSeamTube_closed_end_subset_target G side hp
  let e := wholeSeamNormalQuotientContinuousEquiv G side p hU
  let H := wholeSeamOriginalQuotientGram G side p
  have hN : (normalizer H).IsInvertible :=
    ⟨normalizerEquiv H (wholeSeamOriginalQuotientGram_symmetric G side p)
      (wholeSeamOriginalQuotientGram_positive G side p hU), rfl⟩
  intro v
  rw [actualRelativeNormalAutomorphism_closedEnd G side p hp]
  simp only [ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearMap.comp_apply]
  change e ((normalizer H).inverse.inverse (e.symm (e v))) = e (normalizer H v)
  rw [hN.inverse_inverse, e.symm_apply_apply]

/-- An EXPLICIT NEW positive normal metric on the same original quotient.
The pre-existing actualNormalQuotientMetric is neither changed nor identified
with this form. The original normal map and its end parameters are unchanged. -/
def actualRelativeNormalMetric (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    LinearMap.BilinForm ℝ (ActualNormalQuotient G p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  exact (actualNormalQuotientMetric G p).compl₁₂
    (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G p)).toLinearMap
    (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G p)).toLinearMap

theorem actualRelativeNormalMetric_apply (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : ActualNormalQuotient G p,
      actualRelativeNormalMetric G p u v = actualNormalQuotientMetric G p
        (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G p) u)
        (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G p) v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rfl

theorem actualRelativeNormalMetric_symmetric (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : ActualNormalQuotient G p,
      actualRelativeNormalMetric G p u v = actualRelativeNormalMetric G p v u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  exact actualNormalQuotientMetric_symmetric G p _ _

theorem actualRelativeNormalMetric_positive (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ v : ActualNormalQuotient G p, v ≠ 0 → 0 < actualRelativeNormalMetric G p v v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro v hv
  apply actualNormalQuotientMetric_positive G p
  intro hz
  apply hv
  exact (actualRelativeNormalAutomorphism_isInvertible G p).inverse.injective
    (hz.trans (map_zero (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G p))).symm)

/-- The actual smooth gauge T is an isometry from the preserved old metric
to the explicit new metric. This supplies new relative orthonormal frames
by applying T to old normalized frames; it does not alter the old frames. -/
theorem actualRelativeNormalMetric_automorphism_pairing (G : Geometry d) (p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : ActualNormalQuotient G p,
      actualRelativeNormalMetric G p (actualRelativeNormalAutomorphism G p u)
        (actualRelativeNormalAutomorphism G p v) = actualNormalQuotientMetric G p u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rw [actualRelativeNormalMetric_apply,
    (actualRelativeNormalAutomorphism_isInvertible G p).inverse_apply_self,
    (actualRelativeNormalAutomorphism_isInvertible G p).inverse_apply_self]

/-- Literal Euclidean pairing of the ORIGINAL normal vectors on every
original closed end point, with no Gram=I premise for the old metric. -/
theorem actualRelativeNormalMetric_closedEnd_pairing (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : N2,
      actualRelativeNormalMetric G p
        (wholeSeamNormalQuotientMap G side p u)
        (wholeSeamNormalQuotientMap G side p v) = inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  rw [actualRelativeNormalMetric_apply,
    actualRelativeNormalAutomorphism_inverse_closedEnd_apply G side p hp u,
    actualRelativeNormalAutomorphism_inverse_closedEnd_apply G side p hp v]
  exact wholeSeamOriginalQuotientGram_normalized_pairing G side p
    (wholeSeamTube_closed_end_subset_target G side hp) u v

/-- The literal original quotient parameters are isometric for the explicit
NEW metric for both sides and ALL original EndTime, including zero. The
original normal vector itself, and hence its original radius, is retained. -/
theorem actualRelativeNormalMetric_originalEnd_pairing (G : Geometry d) (side : Bool)
    (c : Circle) (t : EndTime) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    ∀ u v : N2,
      actualRelativeNormalMetric G (originalEndSurfacePoint d side c t)
        (originalEndQuotientVector G side c t u) (originalEndQuotientVector G side c t v) =
      inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro u v
  exact actualRelativeNormalMetric_closedEnd_pairing G side
    (originalEndSurfacePoint d side c t) (originalEndSurfacePoint_mem_closed d side c t) u v

/-- The preserved original normalized frame in total-space form. The
fiberwise symmL expression has literal base p everywhere and agrees with
the actual trivialization inverse on its original open base set. -/
def actualOriginalNormalizedFrameTotal (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    Surface d × Model 2 → ActualNormalTotalSpace G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  exact fun z => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) z.1
    ((actualNormalTrivialization G s).symmL ℝ z.1 z.2)

theorem actualOriginalNormalizedFrameTotal_contMDiffOn (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN IN ∞ (actualOriginalNormalizedFrameTotal G s)
      (normalizedBaseSet G s ×ˢ (univ : Set (Model 2))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  let e := actualNormalTrivialization G s
  letI : MemTrivializationAtlas e := ⟨⟨s, rfl⟩⟩
  have h := e.contMDiffOn_symm (IB := 𝓡 2) (n := (∞))
  rw [actualNormalTrivialization_target] at h
  refine h.congr ?_
  intro z hz
  change TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) z.1
    (e.symmL ℝ z.1 z.2) = e.toOpenPartialHomeomorph.symm z
  rw [e.symmL_apply hz.1]
  exact e.mk_symm hz.1 z.2

/-- The frame supplied by symmL is exactly the original normalized quotient
frame, not a new fiber identification. -/
theorem actualOriginalNormalizedFrame_eq_chartFrame (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    ∀ v : Model 2,
      (actualNormalTrivialization G s).symmL ℝ p v =
        chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  let e := actualNormalTrivialization G s
  let f := chartNormalQuotientEquiv G (givenNormalizedNormalCharts G s) p hp
  intro v
  apply f.symm.injective
  rw [f.symm_apply_apply]
  have h := actualNormalTrivialization_actual_quotient G s p hp (e.symmL ℝ p v)
  have he : (e (TotalSpace.mk' (Model 2) p (e.symmL ℝ p v))).2 = v := by
    rw [e.symmL_apply hp, e.apply_mk_symm hp]
  exact h.symm.trans he

/-- Coefficients of the EXPLICIT new metric in the preserved old local
frame. This definition uses the literal original quotient vectors. -/
def actualRelativeNormalMetricInOldFrame (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    LinearMap.BilinForm ℝ (Model 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  exact (actualRelativeNormalMetric G p).compl₁₂
    ((actualNormalTrivialization G s).symmL ℝ p).toLinearMap
    ((actualNormalTrivialization G s).symmL ℝ p).toLinearMap

/-- Joint C∞ regularity of the new metric in BOTH vectors and the actual
surface base, in every original covering quotient trivialization. This is
derived from the literal T^{-1} total map and the preserved old metric;
fiberwise bilinearity or positivity alone is not used as a smoothness claim. -/
theorem actualRelativeNormalMetricInOldFrame_joint_contMDiffOn
    (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    ContMDiffOn ((IN).prod 𝓘(ℝ, Model 2)) 𝓘(ℝ) ∞
      (fun z : (Surface d × Model 2) × Model 2 =>
        actualRelativeNormalMetricInOldFrame G s z.1.1 z.1.2 z.2)
      ((normalizedBaseSet G s ×ˢ (univ : Set (Model 2))) ×ˢ univ) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  let U := normalizedBaseSet G s ×ˢ (univ : Set (Model 2))
  let V := U ×ˢ (univ : Set (Model 2))
  let a : Surface d × Model 2 → ActualNormalTotalSpace G :=
    actualRelativeNormalAutomorphismInverseTotal G ∘ actualOriginalNormalizedFrameTotal G s
  have ha : ContMDiffOn IN IN ∞ a U :=
    (actualRelativeNormalAutomorphismInverseTotal_contMDiff G).comp_contMDiffOn
      (actualOriginalNormalizedFrameTotal_contMDiffOn G s)
  let b : (Surface d × Model 2) × Model 2 → Surface d × Model 2 :=
    fun z => (z.1.1, z.2)
  have hb : ContMDiff ((IN).prod 𝓘(ℝ, Model 2)) IN ∞ b :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hu : ContMDiffOn ((IN).prod 𝓘(ℝ, Model 2)) IN ∞ (a ∘ Prod.fst) V :=
    ha.comp contMDiffOn_fst (fun z hz => hz.1)
  have hv : ContMDiffOn ((IN).prod 𝓘(ℝ, Model 2)) IN ∞ (a ∘ b) V :=
    ha.comp hb.contMDiffOn (fun z hz => ⟨hz.1.1, mem_univ _⟩)
  have hV : IsOpen V := ((normalizedBaseSet_isOpen G s).prod isOpen_univ).prod isOpen_univ
  intro z₀ hz₀
  have huc := (Bundle.contMDiffAt_totalSpace.mp (hu.contMDiffAt (hV.mem_nhds hz₀))).2
  have hvc := (Bundle.contMDiffAt_totalSpace.mp (hv.contMDiffAt (hV.mem_nhds hz₀))).2
  have hi := (contDiff_inner (𝕜 := ℝ)).comp_contMDiffAt (huc.prodMk_space hvc)
  have hbase : ∀ᶠ z : (Surface d × Model 2) × Model 2 in 𝓝 z₀,
      z.1.1 ∈ normalizedBaseSet G z₀.1.1 :=
    (continuous_fst.fst.continuousAt).eventually
      ((normalizedBaseSet_isOpen G z₀.1.1).mem_nhds (givenNormalizedNormalCharts_cover G z₀.1.1))
  have he : (fun z : (Surface d × Model 2) × Model 2 =>
      actualRelativeNormalMetricInOldFrame G s z.1.1 z.1.2 z.2) =ᶠ[𝓝 z₀]
      (fun z => inner ℝ
        (actualNormalTrivialization G z₀.1.1 ((a ∘ Prod.fst) z)).2
        (actualNormalTrivialization G z₀.1.1 ((a ∘ b) z)).2) := by
    filter_upwards [hbase] with z hz
    exact actualQuotientMetric_trivialization_pairing G z₀.1.1 z.1.1 hz
      (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G z.1.1)
        ((actualNormalTrivialization G s).symmL ℝ z.1.1 z.1.2))
      (ContinuousLinearMap.inverse (actualRelativeNormalAutomorphism G z.1.1)
        ((actualNormalTrivialization G s).symmL ℝ z.1.1 z.2))
  exact (hi.congr_of_eventuallyEq he).contMDiffWithinAt

/-- Explicit NEW relative orthonormal frame on each old covering base set:
T composed with the preserved old normalized frame. No old chart derivative
is silently identified with this new frame. -/
def actualRelativeNormalizedFrame (G : Geometry d) (s p : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    Model 2 →L[ℝ] ActualNormalQuotient G p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  exact (actualRelativeNormalAutomorphism G p).comp
    ((actualNormalTrivialization G s).symmL ℝ p)

theorem actualRelativeNormalizedFrame_isInvertible (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    (actualRelativeNormalizedFrame G s p).IsInvertible := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  change ((actualRelativeNormalAutomorphism G p).comp
    ((actualNormalTrivialization G s).symmL ℝ p)).IsInvertible
  rw [← (actualNormalTrivialization G s).symm_continuousLinearEquivAt_eq' hp]
  exact (actualRelativeNormalAutomorphism_isInvertible G p).comp
    (ContinuousLinearMap.isInvertible_equiv
      (f := ((actualNormalTrivialization G s).continuousLinearEquivAt ℝ p hp).symm))

theorem actualRelativeNormalizedFrame_total_contMDiffOn (G : Geometry d) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContMDiffOn IN IN ∞
      (fun z : Surface d × Model 2 => TotalSpace.mk' (E := ActualNormalQuotient G) (Model 2) z.1
        (actualRelativeNormalizedFrame G s z.1 z.2))
      (normalizedBaseSet G s ×ˢ (univ : Set (Model 2))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  change ContMDiffOn IN IN ∞
    (actualRelativeNormalAutomorphismTotal G ∘ actualOriginalNormalizedFrameTotal G s) _
  exact (actualRelativeNormalAutomorphismTotal_contMDiff G).comp_contMDiffOn
    (actualOriginalNormalizedFrameTotal_contMDiffOn G s)

theorem actualRelativeNormalizedFrame_pairing (G : Geometry d) (s p : Surface d)
    (hp : p ∈ normalizedBaseSet G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    ∀ u v : Model 2,
      actualRelativeNormalMetric G p (actualRelativeNormalizedFrame G s p u)
        (actualRelativeNormalizedFrame G s p v) = inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  intro u v
  change actualRelativeNormalMetric G p
    (actualRelativeNormalAutomorphism G p ((actualNormalTrivialization G s).symmL ℝ p u))
    (actualRelativeNormalAutomorphism G p ((actualNormalTrivialization G s).symmL ℝ p v)) = _
  rw [actualRelativeNormalMetric_automorphism_pairing,
    actualOriginalNormalizedFrame_eq_chartFrame G s p hp u,
    actualOriginalNormalizedFrame_eq_chartFrame G s p hp v]
  exact givenNormalizedNormalCharts_quotientMetric G s p hp u v

/-- The same base-dependent old SO(2) transition acts on the explicit NEW
frames because the SAME T_p acts on both frames. This is a frame-gauge
identity; it does not claim equality of old and new coordinate chart maps,
or compatibility of a connection with the original native end frame. -/
theorem actualRelativeNormalizedFrame_transition (G : Geometry d) (s t p : Surface d)
    (hp : p ∈ normalizedBaseSet G s ∩ normalizedBaseSet G t) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalTrivialization_isLinear G s
    letI := actualNormalTrivialization_isLinear G t
    ∀ v : Model 2,
      actualRelativeNormalizedFrame G t p (normalizedCoordChange G s t p v) =
        actualRelativeNormalizedFrame G s p v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalTrivialization_isLinear G s
  letI := actualNormalTrivialization_isLinear G t
  let es := actualNormalTrivialization G s
  let et := actualNormalTrivialization G t
  let fs := es.continuousLinearEquivAt ℝ p hp.1
  let ft := et.continuousLinearEquivAt ℝ p hp.2
  intro v
  change actualRelativeNormalAutomorphism G p (et.symmL ℝ p (normalizedCoordChange G s t p v)) =
    actualRelativeNormalAutomorphism G p (es.symmL ℝ p v)
  apply congrArg (actualRelativeNormalAutomorphism G p)
  rw [← et.symm_continuousLinearEquivAt_eq hp.2,
    ← es.symm_continuousLinearEquivAt_eq hp.1]
  rw [← actualNormalTrivialization_coordChange G s t p hp v,
    ← Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change es et hp]
  change ft.symm (ft (fs.symm v)) = fs.symm v
  exact ft.symm_apply_apply _

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeNormalMetric
end

/- END ACTUAL SAME-QUOTIENT RELATIVE METRIC CONSTRUCTION -/
