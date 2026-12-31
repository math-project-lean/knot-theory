import KnotHolonomy.ProofExecution20261113.OriginalSameBaselinePullsBackOnItsActualSeamTubes
import KnotHolonomy.ProofExecution20261113.OriginalCompletedDiskHasItsNativePositiveEndFlatness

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
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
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
open OriginalOneBaselineSuppliesItsTwoCollaredCompletedSurfaceForms
open OriginalSameBaselinePullsBackOnItsActualSeamTubes
open OriginalCompletedDiskHasItsNativePositiveEndFlatness
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

local notation "G₀" => CompletionGeometryAssembly.geometryData
local notation "IE" => Completion.surfaceEndModel
local notation "IS" => 𝓡 2
local notation "IA" => 𝓡 4
local notation "IT" => sourceModel.prod 𝓘(ℝ, ℝ)
local notation "End" => Circle × Completion.PositiveTime
local notation "V₂" => Model 2
local notation "χ₀" => CompletionOrientedNormalFrame.surfaceChart
local notation "a₀" => CompletionScalarNormalReadout.chartConnection
local notation "iEnd" => CompletionNativeEndNormalMetric.endSurface
local notation "seam" => CompletionNormalMetricSeam.seamSurface
local notation "θ₀" => KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.thetaForm
local notation "c₀" => normalComplexCLM
namespace KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection


/-- Multiplication in the original orthonormal normal coordinates, not a new
normal frame or a different angular coordinate convention. -/
def actualRotate (c : ℂ) (v : V₂) : V₂ :=
  Complex.orthonormalBasisOneI.repr (c * c₀ v)

/-- The horizontal form on the actual seam tube remains the original b.
In the rotated chart the regular scalar row is β−ωα. Adding back ωα gives
the original horizontal b; the literal negative residue is unchanged. -/
def ActualOrientedCollarRows {K : Representative} (d : ImmersedDisk K) (freq : ℝ)
    (bd : ASDReference.BoundaryConnections (K := K)) (β : Bool → LongitudeForm) (r : Bool → ℝ)
    (U : Bool → Set (Completion.Ambient d))
    (projection : Bool → Completion.Ambient d → Completion.Surface d)
    (A : letI := (G₀ d).ambientCharts; (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ) : Prop :=
  letI := (G₀ d).ambientCharts
  letI := (G₀ d).ambientManifold
  letI := (G₀ d).surfaceCharts
  letI := (G₀ d).surfaceManifold
  ∀ (e : Bool) (q : End),
    ∃ ψ : Completion.Surface d → End,
      ContMDiffOn IS IE ∞ ψ (range (iEnd d e)) ∧
      (∀ p, ψ (iEnd d e p) = p) ∧
      (∀ p ∈ range (iEnd d e), iEnd d e (ψ p) = p) ∧
      ∀ (a : Completion.Surface d) (y : V₂),
        y ∈ (χ₀ d a).source → χ₀ d a y ∈ range (iEnd d e) →
        ∃ g : V₂ → ℂ,
          (∀ z, g z =
            (CompletionOrientedNormalFrame.nativeTransition d a e (ψ (χ₀ d a z)) 0 0 : ℂ) +
            (CompletionOrientedNormalFrame.nativeTransition d a e (ψ (χ₀ d a z)) 1 0 : ℂ) * Complex.I) ∧
          ContDiffAt ℝ ∞ g y ∧ ‖g y‖ = 1 ∧
          (∀ u, ((g y)⁻¹ * fderiv ℝ g y u).im = a₀ d a y u) ∧
          (∀ u v, fderiv ℝ (a₀ d a) y u v - fderiv ℝ (a₀ d a) y v u = 0) ∧
          ∀ (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
            p.1.1 = (ψ (χ₀ d a y)).1 → ‖p.1.2‖ < r e → p.1.2 ≠ 0 →
            ∀ (u z' : V₂),
            let k := ASDGeometry.endKnot (K := K) e
            let s := ψ (χ₀ d a y)
            let t : Completion.EndTime := ⟨s.2.val, Set.mem_Ici.mpr (le_of_lt (show (0 : ℝ) < s.2.val from s.2.property))⟩
            let pS : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
            let F := fun z : Source × Completion.SeamTime d =>
              CompletionNormalMetricSeam.seamDiskMap d e (z.1.1, z.2) z.1.2
            let h := mfderiv 𝓘(ℝ,V₂) IE (ψ ∘ χ₀ d a) y
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
            let z := actualRotate (g y)⁻¹ p.1.2
            let w := actualRotate (g y) z' + actualRotate (fderiv ℝ g y u) z
            let W : TangentSpace sourceModel (p : Source) := (h.1, w)
            let v := (nativeTubeSourceDerivativeEquiv k p).symm W
            let α := a₀ d a y u
            let β' := β e p.1.1 h.1 - freq * α
            ∃ R : ℝ,
              R = ‖p.1.2‖ ∧ R = ‖z‖ ∧ F pS ∈ U e ∧ projection e (F pS) = χ₀ d a y ∧
              (∀ cutoff : ℝ → ℝ, cutoff R * sourceAngularForm (p : Source) W =
                cutoff R * (θ₀ z z' + α)) ∧
              c₀ w = fderiv ℝ (fun x : V₂ × V₂ => g x.1 * c₀ x.2) (y,z) (u,z') ∧
              A (F pS) (mfderiv IT IA F pS (W, h.2)) = β e p.1.1 h.1 ∧
              β e p.1.1 h.1 = β' + freq * α ∧
              (∀ cutoff : ℝ → ℝ, cutoff R = 1 →
                A (F pS) (mfderiv IT IA F pS (W, h.2)) - freq * (cutoff R * (θ₀ z z' + α)) =
                  (nativeTubeMatrixPullback k (bd e).val p v 0 0).im) ∧
              (nativeTubeMatrixPullback k (bd e).val p v 0 0).im = β' - freq * θ₀ z z'

end KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection

namespace KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection

universe u

private theorem actualRotate_complex (c : ℂ) (v : V₂) :
    c₀ (actualRotate c v) = c * c₀ v :=
  Complex.orthonormalBasisOneI.repr.symm_apply_apply _

private theorem actualRotate_norm (c : ℂ) (v : V₂) (hc : ‖c‖ = 1) :
    ‖actualRotate c v‖ = ‖v‖ := by
  rw [actualRotate, Complex.orthonormalBasisOneI.repr.norm_map, norm_mul, hc, one_mul]
  exact Complex.orthonormalBasisOneI.repr.symm.norm_map v

private theorem inverseRotation (c : ℂ) (hc : c ≠ 0) (v : V₂) :
    actualRotate c (actualRotate c⁻¹ v) = v := by
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  change c₀ (actualRotate c (actualRotate c⁻¹ v)) = c₀ v
  rw [actualRotate_complex, actualRotate_complex, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

private theorem normalComplex_ne {z : V₂} (hz : z ≠ 0) : c₀ z ≠ 0 := by
  intro h
  apply hz
  apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [map_zero]
  exact h

private theorem rotationAngular (c dc : ℂ) (z w : V₂) (hc : c ≠ 0) (hz : z ≠ 0) :
    θ₀ (actualRotate c z) (actualRotate c w + actualRotate dc z) =
      θ₀ z w + (c⁻¹ * dc).im := by
  let cz : ℂ := c₀ z
  let cw : ℂ := c₀ w
  have hcz : cz ≠ 0 := normalComplex_ne hz
  change ((c₀ (actualRotate c z))⁻¹ *
    c₀ (actualRotate c w + actualRotate dc z)).im = (cz⁻¹ * cw).im + (c⁻¹ * dc).im
  rw [map_add, actualRotate_complex, actualRotate_complex, actualRotate_complex]
  change ((c * cz)⁻¹ * (c * cw + dc * cz)).im = _
  have hm : (c * cz)⁻¹ * (c * cw + dc * cz) = cz⁻¹ * cw + c⁻¹ * dc := by
    field_simp [hc, hcz]
  rw [hm, Complex.add_im]

private theorem phase_differential {g : V₂ → ℂ} {y : V₂} (hg : DifferentiableAt ℝ g y)
    (u z v : V₂) :
    fderiv ℝ (fun p : V₂ × V₂ => g p.1 * c₀ p.2) (y,z) (u,v) =
      g y * c₀ v + (fderiv ℝ g y u) * c₀ z := by
  have h₁ := hg.hasFDerivAt.comp (y,z)
    (hasFDerivAt_fst : HasFDerivAt (Prod.fst : V₂ × V₂ → V₂)
      (ContinuousLinearMap.fst ℝ V₂ V₂) (y,z))
  have h₂ := (c₀).hasFDerivAt.comp (y,z)
    (hasFDerivAt_snd : HasFDerivAt (Prod.snd : V₂ × V₂ → V₂)
      (ContinuousLinearMap.snd ℝ V₂ V₂) (y,z))
  change fderiv ℝ ((g ∘ Prod.fst) * (c₀ ∘ Prod.snd) : V₂ × V₂ → ℂ) (y,z) (u,v) = _
  rw [(h₁.mul h₂).fderiv]
  simp [ContinuousLinearMap.comp_apply, mul_comm]

private theorem realInnerCoords (v w : V₂) :
    inner ℝ v w = w 0 * v 0 + w 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]


private theorem positive_pair_coordinates (a b c d : ℝ)
    (hu : a*a + b*b = 1) (hv : c*c + d*d = 1) (ho : c*a + d*b = 0)
    (hp : 0 < a*d - b*c) : c = -b ∧ d = a := by
  have hd : (a*d - b*c)^2 = 1 := by
    calc
      _ = (a*a + b*b)*(c*c + d*d) - (c*a + d*b)^2 := by ring
      _ = 1 := by rw [hu, hv, ho]; norm_num
  have h : a*d - b*c = 1 := by nlinarith only [hd, hp]
  have hs : (c+b)^2 + (d-a)^2 = 0 := by nlinarith only [hu,hv,h]
  constructor <;> nlinarith only [hs, sq_nonneg (c+b), sq_nonneg (d-a)]

private theorem actual_columns_order {K : Representative} (d : ImmersedDisk K)
    (a : Completion.Surface d) (e : Bool) (p : End)
    (hp : iEnd d e p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a)
    (C : Fin 2 → V₂)
    (hC : ∀ j k, C j k = CompletionOrientedNormalFrame.nativeTransition d a e p k j) :
    (C 0 0)^2 + (C 0 1)^2 = 1 ∧ C 1 0 = -(C 0 1) ∧ C 1 1 = C 0 0 := by
  let s := iEnd d e p
  let F := fun j => CompletionOrientedNormalFrame.orientedNormalFrame d a j s
  let L := CompletionNativeEndNormalMetric.endNormalFrame d e p
  let N := fun j => L (EuclideanSpace.basisFun (Fin 2) ℝ j)
  have hcoord (j : Fin 2) : C j = L.symm (F j) := by
    ext k
    rw [hC j k]
    simp [L, F, s, CompletionOrientedNormalFrame.nativeTransition,
      CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hspec := (CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).2.2 s hp
  have hinner (j k : Fin 2) :
      C k 0 * C j 0 + C k 1 * C j 1 = if j = k then 1 else 0 := by
    rw [← realInnerCoords, hcoord j, hcoord k]
    simpa only [CompletionRelativeNormalMetric.relativeInnerCLM_apply,
      CompletionRelativeNormalMetric.relativeInner_end, CompletionNativeEndNormalMetric.endFiberInner,
      L, F, s] using hspec.2.1 j k
  have hframe (j : Fin 2) : F j = C j 0 • N 0 + C j 1 • N 1 := by
    have hv : ∑ i : Fin 2, C j i • EuclideanSpace.basisFun (Fin 2) ℝ i = C j := by
      simpa only [EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (C j)
    have hc := congrArg L hv
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hcoord j, L.apply_symm_apply] at hc
    rw [hcoord j]
    exact hc.symm
  let A := CompletionInducedNormalArea.normalArea d s
  have hdiag (i : Fin 2) : A (N i) (N i) = 0 := by
    have h : A (N i) (N i) = -A (N i) (N i) :=
      CompletionInducedNormalArea.normalArea_alternating d s (N i) (N i)
    linarith
  have hswap : A (N 1) (N 0) = -A (N 0) (N 1) :=
    CompletionInducedNormalArea.normalArea_alternating d s (N 1) (N 0)
  have hn : 0 < A (N 0) (N 1) := by
    let G := G₀ d
    let := G.ambientCharts
    let := G.ambientManifold
    let := G.surfaceCharts
    let := G.surfaceManifold
    let T := G.surfaceOrientation.topForm s
    have hne : T ≠ 0 := G.surfaceOrientation.nonvanishing s
    have hex : ∃ t, T t ≠ 0 := by
      by_contra! h
      apply hne
      ext t
      exact h t
    obtain ⟨t, ht⟩ := hex
    have hpos : ∃ t, 0 < T t := by
      by_cases h : 0 < T t
      · exact ⟨t,h⟩
      refine ⟨![-t 0, t 1], ?_⟩
      have hv : (![t 0, t 1] : Fin 2 → TangentSpace (𝓡 2) s) = t := by
        funext i
        fin_cases i <;> rfl
      have he : T ![-t 0, t 1] = -T ![t 0, t 1] := by
        change T.toAlternatingMap.curryLeft (-t 0) ![t 1] =
          -T.toAlternatingMap.curryLeft (t 0) ![t 1]
        simp only [map_neg, AlternatingMap.neg_apply]
      rw [he,hv]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) ht)
    obtain ⟨v,hv⟩ := hpos
    let W := CompletionNativeEndNormalMetric.endNormalAmbient d e p
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    have hq (i : Fin 2) :
        (CompletionNormalQuotientTransport.completedTangentImage d s).mkQ (W (b i)) = N i := by
      simp [N, L, W, b, s, CompletionNativeEndNormalMetric.endNormalFrame_apply,
        CompletionNativeEndNormalMetric.endNormalLift]
    have htop := CompletionNativeNormalOrientation.nativeEnd_frame_positive d e p v hv
    have hf' := CompletionInducedNormalArea.normalArea_lift_formula d s v hv.ne'
      (N 0) (N 1) (W (b 0)) (W (b 1)) (hq 0) (hq 1)
    change 0 < CompletionInducedNormalArea.normalArea d s (N 0) (N 1)
    rw [hf']
    exact div_pos htop hv
  have hf : 0 < A (F 0) (F 1) := hspec.2.2.1
  have harea : A (F 0) (F 1) =
      (C 0 0 * C 1 1 - C 0 1 * C 1 0) * A (N 0) (N 1) := by
    rw [hframe 0, hframe 1]
    simp only [map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, hdiag, hswap]
    ring
  rw [harea] at hf
  have hp' : 0 < C 0 0 * C 1 1 - C 0 1 * C 1 0 := pos_of_mul_pos_left hf hn.le
  refine ⟨?_, positive_pair_coordinates _ _ _ _ (hinner 0 0) (hinner 1 1) (hinner 0 1) hp'⟩
  rw [pow_two, pow_two]
  exact hinner 0 0


/-- This is the genuine positive-end overlap of the already constructed
completed metric connection. The coefficient is zero in the native frame,
whereas a varying oriented frame contributes the displayed phase derivative. -/
theorem the_actual_native_phase_reads_the_oriented_normal_connection :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (_q : End),
    letI := (G₀ d).ambientCharts
    letI := (G₀ d).ambientManifold
    letI := (G₀ d).surfaceCharts
    letI := (G₀ d).surfaceManifold
    ∃ ψ : Completion.Surface d → End,
      ContMDiffOn IS IE ∞ ψ (range (iEnd d e)) ∧
      (∀ p, ψ (iEnd d e p) = p) ∧
      (∀ p ∈ range (iEnd d e), iEnd d e (ψ p) = p) ∧
      ∀ (a : Completion.Surface d) (y : V₂),
        y ∈ (χ₀ d a).source → χ₀ d a y ∈ range (iEnd d e) →
        ∃ g : V₂ → ℂ,
          (∀ z, g z =
            (CompletionOrientedNormalFrame.nativeTransition d a e (ψ (χ₀ d a z)) 0 0 : ℂ) +
            (CompletionOrientedNormalFrame.nativeTransition d a e (ψ (χ₀ d a z)) 1 0 : ℂ) * Complex.I) ∧
          ContDiffAt ℝ ∞ g y ∧ ‖g y‖ = 1 ∧
          (∀ u, ((g y)⁻¹ * fderiv ℝ g y u).im = a₀ d a y u) ∧
          (∀ u z v, fderiv ℝ (fun p : V₂ × V₂ => g p.1 * c₀ p.2) (y,z) (u,v) =
            c₀ (actualRotate (g y) v + actualRotate (fderiv ℝ g y u) z)) ∧
          (∀ u z v, z ≠ 0 →
            θ₀ (actualRotate (g y) z)
              (actualRotate (g y) v + actualRotate (fderiv ℝ g y u) z) =
                θ₀ z v + a₀ d a y u) ∧
          ∀ u v, fderiv ℝ (a₀ d a) y u v - fderiv ℝ (a₀ d a) y v u = 0 := by
  intro K d e q
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨ψ, hψ, hleft, hright, hphase⟩ :=
    the_original_completed_disk_has_its_native_positive_end_flatness d e q
  refine ⟨ψ, hψ, hleft, hright, ?_⟩
  intro a y hy hR
  obtain ⟨C, hC, hCs, hCoeff, hCurl⟩ := hphase a y hy hR
  have hBase : iEnd d e (ψ (χ₀ d a y)) ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a := by
    rw [hright _ hR, ← (CompletionOrientedNormalFrame.surfaceChart_spec d a).1]
    exact (χ₀ d a).map_source hy
  obtain ⟨hu, h01, h11⟩ :=
    actual_columns_order d a e (ψ (χ₀ d a y)) hBase (C y) (hC y)
  let g : V₂ → ℂ := c₀ ∘ fun z => C z 0
  have hg : ContDiffAt ℝ ∞ g y := (c₀).contDiff.contDiffAt.comp y (hCs 0)
  have hgval (z : V₂) : g z = (C z 0 0 : ℂ) + (C z 0 1 : ℂ) * Complex.I :=
    KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.normalComplexCLM_coordinates _
  have hgD (u : V₂) : fderiv ℝ g y u = c₀ (fderiv ℝ (fun z => C z 0) y u) := by
    change fderiv ℝ (c₀ ∘ fun z => C z 0) y u = _
    rw [fderiv_comp y (c₀).differentiableAt ((hCs 0).differentiableAt (by simp)), (c₀).fderiv]
    rfl
  have hnSq : Complex.normSq (g y) = 1 := by
    rw [hgval, Complex.normSq_apply]
    simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      pow_two] using hu
  have hn : ‖g y‖ = 1 := by
    have hsq : ‖g y‖ ^ 2 = 1 := (Complex.normSq_eq_norm_sq _).symm.trans hnSq
    nlinarith [norm_nonneg (g y)]
  have hg0 : g y ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  have hread (u : V₂) : ((g y)⁻¹ * fderiv ℝ g y u).im = a₀ d a y u := by
    have hAt : ∀ v, a₀ d a y v = inner ℝ (C y 1) (fderiv ℝ (fun z => C z 0) y v) :=
      hCoeff.self_of_nhds
    rw [hAt, hgD, Complex.mul_im, Complex.inv_re, Complex.inv_im, hnSq, hgval,
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.normalComplexCLM_coordinates,
      realInnerCoords, h01, h11]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  refine ⟨g, ?_, hg, hn, hread, ?_, ?_, hCurl⟩
  · intro z
    rw [hgval, hC z 0 0, hC z 0 1]
  · intro u z v
    rw [phase_differential (hg.differentiableAt (by simp)), map_add,
      actualRotate_complex, actualRotate_complex]
  · intro u z v hz
    rw [rotationAngular (g y) (fderiv ℝ g y u) z v hg0 hz, hread]

theorem the_actual_seam_rows_hold_in_the_same_completed_oriented_normal_frame
    {K : Representative} (d : ImmersedDisk K) (freq : ℝ)
    (bd : ASDReference.BoundaryConnections (K := K)) (β : Bool → LongitudeForm) (r : Bool → ℝ)
    (U : Bool → Set (Completion.Ambient d))
    (projection : Bool → Completion.Ambient d → Completion.Surface d)
    (A : letI := (G₀ d).ambientCharts; (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ)
    (hNative : ∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val freq (β e) (r e))
    (hSeam : letI := (G₀ d).ambientCharts
      letI := (G₀ d).ambientManifold
      ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
        ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
        let k := ASDGeometry.endKnot (K := K) e
        let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
        let w := nativeTubeSourceDerivativeEquiv k p v
        let F := fun y : Source × Completion.SeamTime d =>
          CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2
        F z ∈ U e ∧ projection e (F z) = seam d e (p.1.1, seamClock d t) ∧
        A (F z) (mfderiv IT IA F z (w, a)) =
          (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
            freq * sourceAngularForm (p : Source) w) :
    ActualOrientedCollarRows d freq bd β r U projection A := by
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  intro e q
  obtain ⟨ψ, hs, hl, hr, hPhase⟩ :=
    the_actual_native_phase_reads_the_oriented_normal_connection d e q
  refine ⟨ψ, hs, hl, hr, ?_⟩
  intro a y hy hR
  obtain ⟨g, hg, hgs, hgn, hα, hD, hAngle, hCurl⟩ := hPhase a y hy hR
  refine ⟨g, hg, hgs, hgn, hα, hCurl, ?_⟩
  intro p hLon hp hpNe u z' k s t pS F h z w W v α β'
  have hc : g y ≠ 0 := norm_ne_zero_iff.mp (by rw [hgn]; norm_num)
  have hzNative : actualRotate (g y) z = p.1.2 := inverseRotation (g y) hc _
  have hz : z ≠ 0 := by
    intro hz
    apply hpNe
    rw [← hzNative, hz]
    simp [actualRotate]
  have hNorm : ‖p.1.2‖ = ‖z‖ := by
    rw [← hzNative]
    exact actualRotate_norm _ _ hgn
  have hW : nativeTubeSourceDerivativeEquiv k p v = W :=
    (nativeTubeSourceDerivativeEquiv k p).apply_symm_apply W
  have hAng : sourceAngularForm (p : Source) W = θ₀ z z' + α := by
    rw [sourceAngularForm_eq_normalTheta, ← hzNative]
    exact hAngle u z z' hz
  obtain ⟨hU, hπ, hRow⟩ := hSeam e p hp v t h.2
  change F pS ∈ U e at hU
  change projection e (F pS) = seam d e (p.1.1, seamClock d t) at hπ
  have hTime : seamClock d t = CompletionNormalMetricSeam.positiveToSeam d s.2 :=
    Subtype.ext rfl
  have hBase : projection e (F pS) = χ₀ d a y := by
    rw [hπ, hLon, hTime, CompletionNormalMetricSeam.seamSurface_positive]
    exact hr _ hR
  have hCartan := the_native_collared_matrix_plus_its_own_angular_residue_reads_the_actual_longitude
    (bd e).val freq (β e) (r e) (hNative e) p hp v
  change A (F pS) (mfderiv IT IA F pS (nativeTubeSourceDerivativeEquiv k p v, h.2)) =
    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
      freq * sourceAngularForm (p : Source) (nativeTubeSourceDerivativeEquiv k p v) at hRow
  rw [hW] at hRow hCartan
  have hB : (nativeTubeMatrixPullback k (bd e).val p v 0 0).im =
      β' - freq * θ₀ z z' := by
    rw [hAng] at hCartan
    change (nativeTubeMatrixPullback k (bd e).val p v 0 0).im + freq * (θ₀ z z' + α) =
      β e p.1.1 h.1 at hCartan
    dsimp only [β']
    linarith only [hCartan]
  refine ⟨‖p.1.2‖, rfl, hNorm, hU, hBase, ?_, (hD u z z').symm,
    hRow.trans hCartan, ?_, ?_, hB⟩
  · intro cutoff
    rw [hAng]
  · dsimp only [β']
    ring
  · intro cutoff hone
    rw [hone, one_mul, hRow, hAng, add_sub_cancel_right]

theorem the_same_classified_baseline_has_its_actual_oriented_native_end_correction :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    (∀ (d : ImmersedDisk K) (bd : ASDReference.BoundaryConnections (K := K))
        (β : Bool → LongitudeForm) (r : Bool → ℝ)
        (U : Bool → Set (Completion.Ambient d))
        (projection : Bool → Completion.Ambient d → Completion.Surface d)
        (A : letI := (G₀ d).ambientCharts; (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ),
      (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) →
      (letI := (G₀ d).ambientCharts
       letI := (G₀ d).ambientManifold
       ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
        ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
        let k := ASDGeometry.endKnot (K := K) e
        let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
        let w := nativeTubeSourceDerivativeEquiv k p v
        let F := fun y : Source × Completion.SeamTime d =>
          CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2
        F z ∈ U e ∧ projection e (F z) = seam d e (p.1.1, seamClock d t) ∧
        A (F z) (mfderiv IT IA F z (w, a)) =
          (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
            x.val * sourceAngularForm (p : Source) w) →
      ActualOrientedCollarRows d x.val bd β r U projection A) ∧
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
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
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
            ∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2)
                (Bundle.TotalSpace.proj ⁻¹' (U true ∪ U false)) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ActualOrientedCollarRows d x.val bd β r U projTube A ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w := by
  intro m hm x hx ν ell hν hc K
  refine ⟨?_, ?_⟩
  · intro d bd β r U projection A
    exact the_actual_seam_rows_hold_in_the_same_completed_oriented_normal_frame d x.val bd β r U projection A
  obtain ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, hD⟩ :=
    (the_original_parameter_supplies_actual_seam_pullback_and_its_same_diagonal_baseline.{u} m hm x hx ν ell hν hc).2
  refine ⟨B, hR, hN, hdiag, hI, hflat, β, r, hβ, ?_⟩
  intro d
  let G := G₀ d
  let := G.ambientCharts
  let := G.ambientManifold
  let := G.surfaceCharts
  let := G.surfaceManifold
  obtain ⟨b, hb, hRim, hOff, U, projTube, A, hU, hdis, hA, hπ, hSeam⟩ := hD d
  refine ⟨b, hb, hRim, hOff, U, projTube, A, hU, hdis, hA, hπ, ?_, hSeam⟩
  exact the_actual_seam_rows_hold_in_the_same_completed_oriented_normal_frame d x.val _ β r U projTube A
    (fun e => (hβ e).2.2.2) hSeam

private theorem checkedExpected :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    (∀ (d : ImmersedDisk K) (bd : ASDReference.BoundaryConnections (K := K))
        (β : Bool → LongitudeForm) (r : Bool → ℝ)
        (U : Bool → Set (Completion.Ambient d))
        (projection : Bool → Completion.Ambient d → Completion.Surface d)
        (A : letI := (G₀ d).ambientCharts; (p : Completion.Ambient d) → TangentSpace IA p →L[ℝ] ℝ),
      (∀ e, NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (bd e).val x.val (β e) (r e)) →
      (letI := (G₀ d).ambientCharts
       letI := (G₀ d).ambientManifold
       ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
        ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
        let k := ASDGeometry.endKnot (K := K) e
        let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
        let w := nativeTubeSourceDerivativeEquiv k p v
        let F := fun y : Source × Completion.SeamTime d =>
          CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2
        F z ∈ U e ∧ projection e (F z) = seam d e (p.1.1, seamClock d t) ∧
        A (F z) (mfderiv IT IA F z (w, a)) =
          (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
            x.val * sourceAngularForm (p : Source) w) →
      ActualOrientedCollarRows d x.val bd β r U projection A) ∧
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
          letI := (CompletionGeometryAssembly.geometryData d).ambientCharts
          letI := (CompletionGeometryAssembly.geometryData d).ambientManifold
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
            ∃ (U : Bool → Set (Completion.Ambient d))
              (projTube : Bool → Completion.Ambient d → Completion.Surface d)
              (A : (p : Completion.Ambient d) → TangentSpace (𝓡 4) p →L[ℝ] ℝ),
              (∀ e, IsOpen (U e)) ∧ Disjoint (U true) (U false) ∧
              ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
                (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) => A z.proj z.2)
                (Bundle.TotalSpace.proj ⁻¹' (U true ∪ U false)) ∧
              (∀ e, ContMDiffOn (𝓡 4) (𝓡 2) ∞ (projTube e) (U e) ∧
                ∀ p ∈ U e, A p = (b (projTube e p)).comp (mfderiv (𝓡 4) (𝓡 2) (projTube e) p)) ∧
              ActualOrientedCollarRows d x.val bd β r U projTube A ∧
              ∀ (e : Bool) (p : nativeTubeSourceOpen (ASDGeometry.endKnot (K := K) e)),
                ‖p.1.2‖ < r e → ∀ (v : TangentSpace sourceModel p) (t : Completion.EndTime) (a : ℝ),
                let k := ASDGeometry.endKnot (K := K) e
                let z : Source × Completion.SeamTime d := ((p : Source), seamClock d t)
                let w := nativeTubeSourceDerivativeEquiv k p v
                (fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z ∈ U e ∧
                projTube e ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z) = CompletionNormalMetricSeam.seamSurface d e (p.1.1, seamClock d t) ∧
                A ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2) z)
                  (mfderiv (sourceModel.prod 𝓘(ℝ, ℝ)) (𝓡 4) ((fun y : Source × Completion.SeamTime d => CompletionNormalMetricSeam.seamDiskMap d e (y.1.1, y.2) y.1.2)) z (w, a)) =
                    (nativeTubeMatrixPullback k (bd e).val p v 0 0).im +
                      x.val * sourceAngularForm (p : Source) w := the_same_classified_baseline_has_its_actual_oriented_native_end_correction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSameBaselineHasItsActualOrientedNativeEndCorrection
