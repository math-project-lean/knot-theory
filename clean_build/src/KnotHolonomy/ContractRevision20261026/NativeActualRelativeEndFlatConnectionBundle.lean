import KnotHolonomy.ContractRevision20261026.NativeActualRelativeGaugedNormalGeometryBundle
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-!
Exact two-body assembly: actual O(2)-signed whole-seam flat connection and
actual global relative correction on the unchanged normal quotient/chart.
Both original post-import bodies, namespaces, proofs, guards and default
resource blocks are retained byte-for-byte, in dependency order.
This is ONE fresh owner candidate with 36 guarded public roots. No standalone
18-root module aliases, duplicate components or qualification credit are made.
Creation-time comments inside the unchanged bodies retain their original
status; the assembly receipt binds the actual genuine geometry52 source004.
Literal native-end differential/rate identification, whole-model extension,
end orientation, patched cone/product, joint Raw/support/closure and final
Euler/intersection obligations remain separate actual tasks.
-/

/- Frozen original body 01: KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatLocalConnection -/
section

/-!
Actual local flat connection in the explicit relative T-gauged normal frame.
The matrix is the literal coordinate of the constructed whole-seam unit
frame T e N in T(oldFrame), at the original preferred surface point. Joint
unit-frame, T-inverse and trivialization smoothness give FULL matrix C∞.

The actual new metric proves orthogonality. The actual determinant sign is
retained in -det(g) * scalarRotationRate(g); no unproved SO(2) assumption is
used. The original full derivative plus-J parallel equation is then proved
for this actual G-only coefficient on the entire original seam/chart domain.
The frame there equals the original native end vector for all EndTime,
including zero, without changing the original radius or surface point.

This local result is not yet a globally compatible cutoff correction, a
whole-Model2 extension, an actual raw end-rate theorem, or a cone/product/Raw
construction. The final cutoff gluing, original end orientation, support,
closure, Euler and intersection obligations remain. The whole F_L end-map
range is not a statement of pure-cone metric equality on that range.
Frozen unexecuted candidate; no native or adoption result is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualSurfaceCoordinateDerivative NativeActualNormalQuotientMetric
open NativeActualSurfaceOrientationCoefficient
open NativeActualNormalQuotientBundle NativeActualNormalizedNormalCharts
open NativeActualNormalBundleCore NativePositiveNormalTransition
open NativeActualNormalConnectionCocycle NativeNormalCurvatureTensor
open NativeActualWholeSeamTubeCoordinates NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalMetric
open NativeActualRelativeEndUnitFrame NativeActualRelativeNormalEndAgreement


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatLocalConnection

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "J" => normalQuarterTurn

/-- The original preferred base domain, intersected with the SAME original
whole-seam surface domain. This does not restrict original end time/radius. -/
def actualRelativeSeamConnectionDomain (G : Geometry d) (side : Bool)
    (s : Surface d) : Set (Model 2) :=
  preferredNormalBaseDomain G s ∩ (fixedSurfaceChart G s).symm ⁻¹'
    wholeSeamSurfaceNormalDomain G side

theorem actualRelativeSeamConnectionDomain_isOpen (G : Geometry d) (side : Bool)
    (s : Surface d) : IsOpen (actualRelativeSeamConnectionDomain G side s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hb : ContinuousOn (fixedSurfaceChart G s).symm (preferredNormalBaseDomain G s) :=
    (continuousOn_extChartAt_symm (I := 𝓡 2) s).mono (fun y hy => hy.1)
  exact hb.isOpen_inter_preimage (preferredNormalBaseDomain_isOpen G s)
    (wholeSeamSurfaceNormalDomain_isOpen G side)

/-- The literal coordinate of the actual unit frame in the actual new
T-gauged frame. Old trivialization after T inverse is used explicitly. -/
def actualRelativeSeamChartMatrix (G : Geometry d) (side : Bool) (s : Surface d)
    (y : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Model 2 →L[ℝ] Model 2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  let p := (fixedSurfaceChart G s).symm y
  exact ((actualNormalTrivialization G s).continuousLinearMapAt ℝ p).comp
    ((actualRelativeNormalAutomorphism G p).inverse.comp
      (actualRelativeSeamUnitFrame G side p))

theorem actualRelativeSeamChartMatrix_apply (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ v : Model 2,
      actualRelativeSeamChartMatrix G side s y v =
        (actualNormalTrivialization G s
          (actualRelativeNormalAutomorphismInverseTotal G
            (actualRelativeSeamUnitFrameTotal G side
              ((fixedSurfaceChart G s).symm y, v)))).2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  intro v
  let p := (fixedSurfaceChart G s).symm y
  let triv := actualNormalTrivialization G s
  change triv.continuousLinearMapAt ℝ p
      ((actualRelativeNormalAutomorphism G p).inverse
        (actualRelativeSeamUnitFrame G side p v)) = _
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ triv hy.2 _

/-- This is the actual new-frame coordinate identity at the SAME p. -/
theorem actualRelativeSeamChartMatrix_frame (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ v : Model 2,
      actualRelativeNormalizedFrame G s ((fixedSurfaceChart G s).symm y)
        (actualRelativeSeamChartMatrix G side s y v) =
      actualRelativeSeamUnitFrame G side ((fixedSurfaceChart G s).symm y) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  intro v
  let p := (fixedSurfaceChart G s).symm y
  let triv := actualNormalTrivialization G s
  change actualRelativeNormalAutomorphism G p
    (triv.symmL ℝ p (triv.continuousLinearMapAt ℝ p
      ((actualRelativeNormalAutomorphism G p).inverse
        (actualRelativeSeamUnitFrame G side p v)))) = _
  rw [triv.symmL_continuousLinearMapAt hy.2]
  exact (actualRelativeNormalAutomorphism_isInvertible G p).self_apply_inverse _

/-- Actual orthogonality, with no unproved determinant sign premise. -/
theorem actualRelativeSeamChartMatrix_orthogonal (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ u v : Model 2,
      inner ℝ (actualRelativeSeamChartMatrix G side s y u)
        (actualRelativeSeamChartMatrix G side s y v) = inner ℝ u v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro u v
  let p := (fixedSurfaceChart G s).symm y
  calc
    inner ℝ (actualRelativeSeamChartMatrix G side s y u)
        (actualRelativeSeamChartMatrix G side s y v) =
        actualRelativeNormalMetric G p
          (actualRelativeNormalizedFrame G s p (actualRelativeSeamChartMatrix G side s y u))
          (actualRelativeNormalizedFrame G s p (actualRelativeSeamChartMatrix G side s y v)) :=
      (actualRelativeNormalizedFrame_pairing G s p hy.1.2 _ _).symm
    _ = inner ℝ u v := by
      rw [actualRelativeSeamChartMatrix_frame G side s y hy.1 u,
        actualRelativeSeamChartMatrix_frame G side s y hy.1 v]
      exact actualRelativeSeamUnitFrame_pairing G side p hy.2 u v

/-- Full matrix smoothness from genuine JOINT total-space maps, evaluated
in the actual old trivialization and original preferred surface inverse. -/
theorem actualRelativeSeamChartMatrix_contDiffOn (G : Geometry d) (side : Bool)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContDiffOn ℝ ∞ (actualRelativeSeamChartMatrix G side s)
      (actualRelativeSeamConnectionDomain G side s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  letI := actualNormalTrivialization_isLinear G s
  let U := actualRelativeSeamConnectionDomain G side s
  let triv := actualNormalTrivialization G s
  letI : MemTrivializationAtlas triv := ⟨⟨s, rfl⟩⟩
  apply contDiffOn_clm_apply.mpr
  intro v
  have hb : ContMDiffOn 𝓘(ℝ, Model 2) (𝓡 2) ∞ (fixedSurfaceChart G s).symm U := by
    intro y hy
    exact (fixedSurfaceInverse_smoothAt G s y hy.1.1).contMDiffWithinAt
  have ha : ContMDiffOn 𝓘(ℝ, Model 2) IN ∞
      (fun y => ((fixedSurfaceChart G s).symm y, v)) U := hb.prodMk contMDiffOn_const
  have hunit : ContMDiffOn 𝓘(ℝ, Model 2) IN ∞
      (fun y => actualRelativeSeamUnitFrameTotal G side
        ((fixedSurfaceChart G s).symm y, v)) U :=
    (actualRelativeSeamUnitFrameTotal_contMDiffOn G side).comp ha
      (fun y hy => ⟨hy.2, mem_univ _⟩)
  have hi : ContMDiffOn 𝓘(ℝ, Model 2) IN ∞
      (fun y => actualRelativeNormalAutomorphismInverseTotal G
        (actualRelativeSeamUnitFrameTotal G side
          ((fixedSurfaceChart G s).symm y, v))) U :=
    (actualRelativeNormalAutomorphismInverseTotal_contMDiff G).comp_contMDiffOn hunit
  have hc := (triv.contMDiffOn (IB := 𝓡 2) (n := ∞)).comp hi
    (fun y hy => triv.mem_source.mpr hy.1.2)
  have h := contMDiff_snd.comp_contMDiffOn hc
  apply contMDiffOn_iff_contDiffOn.mp
  refine h.congr ?_
  intro y hy
  exact actualRelativeSeamChartMatrix_apply G side s y hy.1 v

/-- The signed determinant is retained; it is NOT set to +1. -/
def orthogonalFrameDet (g : Model 2 →L[ℝ] Model 2) : ℝ :=
  (g (e 0)) 0 * (g (e 1)) 1 - (g (e 0)) 1 * (g (e 1)) 0

theorem orthogonalFrameDecomposition (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) (z : Model 2) :
    z = inner ℝ z (g (e 0)) • g (e 0) + inner ℝ z (g (e 1)) • g (e 1) := by
  have hinj : Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    change g u = 0 at hu
    have h := hg u u
    rw [hu, inner_zero_left] at h
    exact inner_self_eq_zero.mp h.symm
  have hsurj : Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := g.toLinearMap)).mp hinj
  obtain ⟨w, rfl⟩ := hsurj z
  rw [hg w (e 0), hg w (e 1)]
  have h0 : inner ℝ w (e 0) = w 0 := by simp [inner_coordinates]
  have h1 : inner ℝ w (e 1) = w 1 := by simp [inner_coordinates]
  rw [h0, h1]
  exact linear_apply_coordinates g w

theorem orthogonalDerivativeInner (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x : Model 2) (hg : DifferentiableAt ℝ g x)
    (horth : ∀ᶠ y in 𝓝 x, ∀ u w, inner ℝ (g y u) (g y w) = inner ℝ u w) (v u w : Model 2) :
    inner ℝ ((fderiv ℝ g x v) u) (g x w) +
      inner ℝ (g x u) ((fderiv ℝ g x v) w) = 0 := by
  have he : (fun y => inner ℝ (g y u) (g y w)) =ᶠ[𝓝 x]
      (fun _ : Model 2 => inner ℝ u w) := horth.mono (fun _ hy => hy u w)
  have hd : fderiv ℝ (fun y => inner ℝ (g y u) (g y w)) x =
      fderiv ℝ (fun _ : Model 2 => inner ℝ u w) x := he.fderiv_eq
  rw [fderiv_const_apply] at hd
  have hv := congrArg (fun L : Model 2 →L[ℝ] ℝ => L v) hd
  have hgu : DifferentiableAt ℝ (fun y => g y u) x :=
    hg.clm_apply (differentiableAt_const u)
  have hgw : DifferentiableAt ℝ (fun y => g y w) x :=
    hg.clm_apply (differentiableAt_const w)
  rw [fderiv_inner_apply ℝ hgu hgw,
    fderiv_evaluation_apply g x v u hg, fderiv_evaluation_apply g x v w hg] at hv
  simpa only [zero_apply, add_comm] using hv

theorem orthogonalDerivativeRightRate (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (x : Model 2) (hg : DifferentiableAt ℝ g x)
    (horth : ∀ᶠ y in 𝓝 x, ∀ u z, inner ℝ (g y u) (g y z) = inner ℝ u z) (v w : Model 2) :
    (fderiv ℝ g x v) w = scalarRotationRate g x v • g x (J w) := by
  have hp : ∀ u z, inner ℝ (g x u) (g x z) = inner ℝ u z := horth.self_of_nhds
  have h00 : inner ℝ ((fderiv ℝ g x v) (e 0)) (g x (e 0)) = 0 := by
    have h := orthogonalDerivativeInner g x hg horth v (e 0) (e 0)
    rw [real_inner_comm ((fderiv ℝ g x v) (e 0)) (g x (e 0))] at h
    linarith
  have h11 : inner ℝ ((fderiv ℝ g x v) (e 1)) (g x (e 1)) = 0 := by
    have h := orthogonalDerivativeInner g x hg horth v (e 1) (e 1)
    rw [real_inner_comm ((fderiv ℝ g x v) (e 1)) (g x (e 1))] at h
    linarith
  have h10 : inner ℝ ((fderiv ℝ g x v) (e 1)) (g x (e 0)) =
      -scalarRotationRate g x v := by
    have h := orthogonalDerivativeInner g x hg horth v (e 1) (e 0)
    rw [real_inner_comm ((fderiv ℝ g x v) (e 0)) (g x (e 1)),
      ← scalarRotationRate_apply] at h
    linarith
  have hcol0 : (fderiv ℝ g x v) (e 0) = scalarRotationRate g x v • g x (e 1) := by
    have h := orthogonalFrameDecomposition (g x) hp ((fderiv ℝ g x v) (e 0))
    simpa only [h00, zero_smul, zero_add, ← scalarRotationRate_apply] using h
  have hcol1 : (fderiv ℝ g x v) (e 1) = -scalarRotationRate g x v • g x (e 0) := by
    have h := orthogonalFrameDecomposition (g x) hp ((fderiv ℝ g x v) (e 1))
    simpa only [h11, zero_smul, add_zero, h10] using h
  calc
    (fderiv ℝ g x v) w = w 0 • (fderiv ℝ g x v) (e 0) +
        w 1 • (fderiv ℝ g x v) (e 1) := linear_apply_coordinates _ w
    _ = w 0 • (scalarRotationRate g x v • g x (e 1)) +
        w 1 • (-scalarRotationRate g x v • g x (e 0)) := by rw [hcol0, hcol1]
    _ = scalarRotationRate g x v •
        (-(w 1) • g x (e 0) + w 0 • g x (e 1)) := by
      simp only [smul_add, smul_smul]
      rw [add_comm]
      congr 1 <;> congr 1 <;> ring
    _ = scalarRotationRate g x v • g x (J w) := by
      rw [linear_apply_coordinates (g x) (J w), quarterTurn_zero_coordinate,
        quarterTurn_one_coordinate]

/-- For O(2), the SAME positive quarter-turn commutes with the actual
matrix up to its actual determinant. No native end orientation is assumed. -/
theorem orthogonalQuarterTurnDet (g : Model 2 →L[ℝ] Model 2)
    (hg : ∀ u v, inner ℝ (g u) (g v) = inner ℝ u v) (v : Model 2) :
    g (J v) = orthogonalFrameDet g • J (g v) := by
  let a := (g (e 0)) 0
  let b := (g (e 0)) 1
  let c := (g (e 1)) 0
  let d := (g (e 1)) 1
  let δ := a * d - b * c
  have h00 : a * a + b * b = 1 := by
    change (g (e 0)) 0 * (g (e 0)) 0 + (g (e 0)) 1 * (g (e 0)) 1 = 1
    rw [← inner_coordinates, hg, EuclideanSpace.basisFun_inner] <;>
      simp [EuclideanSpace.basisFun_apply]
  have h11 : c * c + d * d = 1 := by
    change (g (e 1)) 0 * (g (e 1)) 0 + (g (e 1)) 1 * (g (e 1)) 1 = 1
    rw [← inner_coordinates, hg, EuclideanSpace.basisFun_inner] <;>
      simp [EuclideanSpace.basisFun_apply]
  have h01 : a * c + b * d = 0 := by
    simpa [a, b, c, d, inner_coordinates] using hg (e 0) (e 1)
  have hc : c = δ * (-b) := by
    dsimp only [δ]
    linear_combination -c * h00 + a * h01
  have hd : d = δ * a := by
    dsimp only [δ]
    linear_combination -d * h00 + b * h01
  have ha : a = δ * d := by
    dsimp only [δ]
    linear_combination -a * h11 + c * h01
  have hb : b = δ * (-c) := by
    dsimp only [δ]
    linear_combination -b * h11 + d * h01
  have hv0 : (g v) 0 = v 0 * a + v 1 * c := by
    rw [linear_apply_coordinates g v]
    simp [a, c]
  have hv1 : (g v) 1 = v 0 * b + v 1 * d := by
    rw [linear_apply_coordinates g v]
    simp [b, d]
  have hj0 : (g (J v)) 0 = -(v 1) * a + v 0 * c := by
    rw [linear_apply_coordinates g (J v)]
    simp [a, c, quarterTurn_zero_coordinate, quarterTurn_one_coordinate]
  have hj1 : (g (J v)) 1 = -(v 1) * b + v 0 * d := by
    rw [linear_apply_coordinates g (J v)]
    simp [b, d, quarterTurn_zero_coordinate, quarterTurn_one_coordinate]
  apply coordinate_ext
  · change (g (J v)) 0 = δ * (J (g v)) 0
    rw [quarterTurn_zero_coordinate, hv1, hj0]
    linear_combination v 0 * hc - v 1 * ha
  · change (g (J v)) 1 = δ * (J (g v)) 1
    rw [quarterTurn_one_coordinate, hv0, hj1]
    linear_combination v 0 * hd - v 1 * hb

theorem orthogonalFrameDet_contDiffAt (g : Model 2 → Model 2 →L[ℝ] Model 2)
    (y : Model 2) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun x => orthogonalFrameDet (g x)) y := by
  have hc (i j : Fin 2) : ContDiffAt ℝ ∞ (fun x => (g x (e j)) i) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.contDiffAt.comp y
      (hg.clm_apply contDiffAt_const)
  exact ((hc 0 0).mul (hc 1 1)).sub ((hc 1 0).mul (hc 0 1))

/-- The actual local flat coefficient in the actual T-gauged frame. The
signed O(2) determinant, including a possible negative sign, is kept. -/
def actualRelativeSeamFlatConnection (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Model 2 →L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact -(orthogonalFrameDet (actualRelativeSeamChartMatrix G side s y)) •
    scalarRotationRate (actualRelativeSeamChartMatrix G side s) y

theorem actualRelativeSeamFlatConnection_contDiffOn (G : Geometry d) (side : Bool)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContDiffOn ℝ ∞ (actualRelativeSeamFlatConnection G side s)
      (actualRelativeSeamConnectionDomain G side s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro y hy
  have hg := (actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt
    ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)
  exact (((orthogonalFrameDet_contDiffAt _ y hg).neg).smul
    (scalarRotationRate_contDiffAt _ y hg)).contDiffWithinAt

/-- The FULL actual derivative of the actual seam-frame matrix is parallel
for this constructed local coefficient, in the ORIGINAL plus-J convention.
No parallelness/flatness/determinant-sign premise is taken as input. -/
theorem actualRelativeSeamFlatConnection_parallel (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ v w : Model 2,
      (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y v) w +
        actualRelativeSeamFlatConnection G side s y v •
          J (actualRelativeSeamChartMatrix G side s y w) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro v w
  let g := actualRelativeSeamChartMatrix G side s
  have hg : DifferentiableAt ℝ g y :=
    ((actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt
      ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)).differentiableAt
        (by simp)
  have ho : ∀ᶠ x in 𝓝 y, ∀ u z, inner ℝ (g x u) (g x z) = inner ℝ u z := by
    filter_upwards [(actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy] with x hx
    exact actualRelativeSeamChartMatrix_orthogonal G side s x hx
  rw [orthogonalDerivativeRightRate g y hg ho v w,
    orthogonalQuarterTurnDet (g y) ho.self_of_nhds w]
  change scalarRotationRate g y v • (orthogonalFrameDet (g y) • J (g y w)) +
    (-(orthogonalFrameDet (g y)) * scalarRotationRate g y v) • J (g y w) = 0
  rw [smul_smul, ← add_smul]
  have hzero : scalarRotationRate g y v * orthogonalFrameDet (g y) +
      -(orthogonalFrameDet (g y)) * scalarRotationRate g y v = 0 := by ring
  rw [hzero, zero_smul]

/-- The concrete local coefficient's genuine domain contains every original
end point seen in this chart, for ALL original EndTime including zero. -/
theorem actualRelativeSeamConnectionDomain_originalEnd (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    fixedSurfaceChart G s (originalEndSurfacePoint d side c t) ∈
      actualRelativeSeamConnectionDomain G side s := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p := originalEndSurfacePoint d side c t
  have he : (fixedSurfaceChart G s).symm (fixedSurfaceChart G s p) = p :=
    (fixedSurfaceChart G s).left_inv hb
  refine ⟨⟨(fixedSurfaceChart G s).map_source hb, ?_⟩, ?_⟩
  · change (fixedSurfaceChart G s).symm (fixedSurfaceChart G s p) ∈ normalizedBaseSet G s
    rw [he]
    exact hs
  · change (fixedSurfaceChart G s).symm (fixedSurfaceChart G s p) ∈
      wholeSeamSurfaceNormalDomain G side
    rw [he]
    exact wholeSeamTube_closed_end_subset_target G side
      (originalEndSurfacePoint_mem_closed d side c t)

/-- The SAME frame used in the full parallel equation is the literal
original end quotient vector at every original nonnegative time. -/
theorem actualRelativeSeamChartMatrix_originalEnd_frame (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ v : Model 2,
      actualRelativeNormalizedFrame G s (originalEndSurfacePoint d side c t)
        (actualRelativeSeamChartMatrix G side s
          (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) v) =
        originalEndQuotientVector G side c t v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro v
  let p := originalEndSurfacePoint d side c t
  have hy := actualRelativeSeamConnectionDomain_originalEnd G side s c t hs hb
  have h := actualRelativeSeamChartMatrix_frame G side s (fixedSurfaceChart G s p) hy.1 v
  rw [(fixedSurfaceChart G s).left_inv hb] at h
  exact h.trans (actualRelativeSeamUnitFrame_originalEnd G side c t v)

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatLocalConnection
end

end

/- Frozen original body 02: KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatConnection -/
section

/-!
Actual two-end relative correction of the concrete preferred-base normal
connection. The local flat coefficients are the already written actual
same-quotient matrix construction; the two cutoffs are actual G-only
functions with original closed-end value one and closed support inside the
original disjoint whole-seam surface domains. No desired compatibility,
support, closed-end value or parallelness is an input premise.

The actual matrix cocycle and its full derivative prove the local flat
connection law. The two original cutoff terms then preserve the ORIGINAL
plus-sign law on every actual chart overlap, including points outside both
seams. No off-domain flat identity is used when a cutoff is zero.

Frozen unexecuted candidate. Whole-Model2 extension, literal
original raw-rate identification, original end positive orientation,
patched cone/product/Raw, support/closure and Euler/intersection remain.
-/

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold Bundle InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDGeometry ASDNormalConventions
open KnotHolonomy.ContractRevision20261025
open NativeActualSurfaceCoordinateDerivative NativeActualNormalQuotientMetric
open NativeActualSurfaceOrientationCoefficient
open NativeActualNormalQuotientBundle NativeActualNormalizedNormalCharts
open NativeActualNormalBundleCore NativePositiveNormalTransition
open NativeActualNormalConnectionCocycle NativeNormalCurvatureTensor
open NativeActualWholeSeamTubeCoordinates NativeActualClosedEndTubeRegion
open KnotHolonomy.ContractRevision20261026
open NativeActualRelativeNormalConnectionPullback NativeActualRelativeNormalMetric
open NativeActualRelativeGaugedNormalCharts NativeActualRelativeGaugedNormalFrame
open NativeActualRelativeGaugedNormalTransition NativeActualRelativeEndUnitFrame
open NativeActualRelativeNormalEndAgreement NativeActualRelativeEndFlatLocalConnection


namespace KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatConnection

variable {K : Representative} {d : ImmersedDisk K}
local notation "IN" => (ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, Model 2))

/-- The actual original surface cutoff expressed in the preferred base. -/
def actualRelativeEndCutoffInChart (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2) : ℝ :=
  actualRelativeNormalCutoff G side ((fixedSurfaceChart G s).symm y)

theorem actualRelativeEndCutoffInChart_contDiffAt (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2) (hy : y ∈ preferredNormalBaseDomain G s) :
    ContDiffAt ℝ ∞ (actualRelativeEndCutoffInChart G side s) y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have h := ((actualRelativeNormalCutoff G side).contMDiff _).comp y
    (fixedSurfaceInverse_smoothAt G s y hy.1)
  exact contMDiffAt_iff_contDiffAt.mp h

/-- The actual difference from the already constructed compatible local
background, multiplied by the SAME original surface cutoff. -/
def actualRelativeEndConnectionCorrection (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Model 2 →L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact actualRelativeEndCutoffInChart G side s y •
    (actualRelativeSeamFlatConnection G side s y - preferredNormalConnectionPullback G s y)

/-- Genuine smoothness on the entire preferred base domain. Outside the
CLOSED support of the original cutoff the whole correction has a zero germ;
no regularity of an off-domain flat coefficient is silently asserted. -/
theorem actualRelativeEndConnectionCorrection_contDiffOn (G : Geometry d)
    (side : Bool) (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContDiffOn ℝ ∞ (actualRelativeEndConnectionCorrection G side s)
      (preferredNormalBaseDomain G s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro y hy
  let p := (fixedSurfaceChart G s).symm y
  by_cases hp : p ∈ wholeSeamSurfaceNormalDomain G side
  · have hlocal := (actualRelativeSeamFlatConnection_contDiffOn G side s).contDiffAt
      ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds ⟨hy, hp⟩)
    have hbase := preferredNormalConnectionPullback_contDiffAt G s y hy
    have hcut := actualRelativeEndCutoffInChart_contDiffAt G side s y hy
    exact (hcut.smul (hlocal.sub hbase)).contDiffWithinAt
  · have hn : p ∉ tsupport (actualRelativeNormalCutoff G side : Surface d → ℝ) :=
      fun h => hp ((actualRelativeNormalCutoff_properties G side).2.2 h)
    have hz : (actualRelativeNormalCutoff G side : Surface d → ℝ) =ᶠ[𝓝 p] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    have hc : ContinuousAt (fixedSurfaceChart G s).symm y :=
      (fixedSurfaceInverse_smoothAt G s y hy.1).continuousAt
    have he : actualRelativeEndConnectionCorrection G side s =ᶠ[𝓝 y]
        (fun _ : Model 2 => (0 : Model 2 →L[ℝ] ℝ)) := by
      filter_upwards [hc.eventually hz] with z hzero
      change actualRelativeNormalCutoff G side ((fixedSurfaceChart G s).symm z) • _ = 0
      rw [hzero]
      simp only [Pi.zero_apply, zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- The actual global relative correction on each genuine preferred base
chart; whole-Model2 extension is deliberately a subsequent construction. -/
def actualRelativeEndCorrectedConnection (G : Geometry d) (s : Surface d)
    (y : Model 2) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    Model 2 →L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact preferredNormalConnectionPullback G s y +
    actualRelativeEndConnectionCorrection G false s y +
    actualRelativeEndConnectionCorrection G true s y

theorem actualRelativeEndCorrectedConnection_contDiffOn (G : Geometry d)
    (s : Surface d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ContDiffOn ℝ ∞ (actualRelativeEndCorrectedConnection G s)
      (preferredNormalBaseDomain G s) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  exact ((preferredNormalConnectionPullback_contDiffOn G s).add
    (actualRelativeEndConnectionCorrection_contDiffOn G false s)).add
    (actualRelativeEndConnectionCorrection_contDiffOn G true s)

/-- The other original cutoff vanishes on every original closed end point,
because the ACTUAL two original whole-seam domains are disjoint. -/
theorem actualRelativeNormalCutoff_other_closedEnd (G : Geometry d) (side : Bool)
    (p : Surface d) (hp : surfaceMap d p ∈ actualClosedEndTube d side) :
    actualRelativeNormalCutoff G (!side) p = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hU : p ∈ wholeSeamSurfaceNormalDomain G side :=
    wholeSeamTube_closed_end_subset_target G side hp
  have hn : p ∉ wholeSeamSurfaceNormalDomain G (!side) := by
    cases side with
    | false => exact fun h => Set.disjoint_left.mp (wholeSeamSurfaceNormalDomain_disjoint G) h hU
    | true => exact fun h => Set.disjoint_left.mp (wholeSeamSurfaceNormalDomain_disjoint G) hU h
  have hns : p ∉ tsupport (actualRelativeNormalCutoff G (!side) : Surface d → ℝ) :=
    fun h => hn ((actualRelativeNormalCutoff_properties G (!side)).2.2 h)
  exact image_eq_zero_of_notMem_tsupport hns

/-- Exact full closed-end value of the CONSTRUCTED coefficient. This is
not an input equality and no tail time is chosen. -/
theorem actualRelativeEndCorrectedConnection_closedEnd (G : Geometry d) (side : Bool)
    (s : Surface d) (y : Model 2)
    (hp : surfaceMap d ((fixedSurfaceChart G s).symm y) ∈ actualClosedEndTube d side) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualRelativeEndCorrectedConnection G s y =
      actualRelativeSeamFlatConnection G side s y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  let p := (fixedSurfaceChart G s).symm y
  have hself : actualRelativeEndCutoffInChart G side s y = 1 :=
    (actualRelativeNormalCutoff_properties G side).2.1 p hp
  have hother : actualRelativeEndCutoffInChart G (!side) s y = 0 :=
    actualRelativeNormalCutoff_other_closedEnd G side p hp
  cases side with
  | false =>
    change actualRelativeEndCutoffInChart G true s y = 0 at hother
    simp only [actualRelativeEndCorrectedConnection, actualRelativeEndConnectionCorrection,
      hself, hother, one_smul, zero_smul, add_zero]
    abel
  | true =>
    change actualRelativeEndCutoffInChart G false s y = 0 at hother
    simp only [actualRelativeEndCorrectedConnection, actualRelativeEndConnectionCorrection,
      hself, hother, one_smul, zero_smul, add_zero]
    abel

/-- Every ORIGINAL EndTime including zero has the exact corrected value
in every original preferred chart that covers its original surface point. -/
theorem actualRelativeEndCorrectedConnection_originalEnd (G : Geometry d) (side : Bool)
    (s : Surface d) (c : Circle) (t : EndTime)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    actualRelativeEndCorrectedConnection G s
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) =
      actualRelativeSeamFlatConnection G side s
        (fixedSurfaceChart G s (originalEndSurfacePoint d side c t)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  apply actualRelativeEndCorrectedConnection_closedEnd G side s
  rw [(fixedSurfaceChart G s).left_inv hb]
  exact originalEndSurfacePoint_mem_closed d side c t

/-- The corrected coefficient supplies the FULL parallel equation of the
SAME original end frame, at all EndTime including time zero. Identification
with the separate original raw z-parameter rate still requires its actual
chain-rule proof; that conclusion is not asserted here. -/
theorem actualRelativeEndCorrectedConnection_originalEnd_parallel (G : Geometry d)
    (side : Bool) (s : Surface d) (c : Circle) (t : EndTime)
    (hs : originalEndSurfacePoint d side c t ∈ normalizedBaseSet G s)
    (hb : originalEndSurfacePoint d side c t ∈ (fixedSurfaceChart G s).source) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let y := fixedSurfaceChart G s (originalEndSurfacePoint d side c t)
    ∀ v w : Model 2,
      (fderiv ℝ (actualRelativeSeamChartMatrix G side s) y v) w +
        actualRelativeEndCorrectedConnection G s y v •
          normalQuarterTurn (actualRelativeSeamChartMatrix G side s y w) = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  intro v w
  rw [actualRelativeEndCorrectedConnection_originalEnd G side s c t hb]
  exact actualRelativeSeamFlatConnection_parallel G side s
    (fixedSurfaceChart G s (originalEndSurfacePoint d side c t))
    (actualRelativeSeamConnectionDomain_originalEnd G side s c t hs hb) v w

/-- Both actual preferred inverse base charts on a genuine overlap name
exactly the SAME original surface point. -/
theorem actualGaugedBaseTransition_inverse_point (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    (fixedSurfaceChart G t).symm
        (baseTransition G (actualRelativeGaugedNormalChart G s)
          (actualRelativeGaugedNormalChart G t) y) =
      (fixedSurfaceChart G s).symm y := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have hbase := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy
  have hpt : surfaceMap d ((fixedSurfaceChart G s).symm y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s y hbase] at hyt
  rw [actualRelativeGaugedChart_baseTransition_preferred G s t y hy hyt]
  exact (fixedSurfaceChart G t).left_inv
    ((actualRelativeGaugedChart_surface_target_iff G t _).mp hpt).2

theorem actualRelativeSeamConnectionDomain_transition (G : Geometry d) (side : Bool)
    (s t : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    baseTransition G (actualRelativeGaugedNormalChart G s)
        (actualRelativeGaugedNormalChart G t) y ∈
      actualRelativeSeamConnectionDomain G side t := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  have haxis := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mpr hy.1
  refine ⟨(actualRelativeGaugedChart_axis_source_iff_preferredDomain G t _).mp
    (baseTransition_overlap_source G _ _ y haxis hyt), ?_⟩
  change (fixedSurfaceChart G t).symm
    (baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t) y) ∈ wholeSeamSurfaceNormalDomain G side
  rw [actualGaugedBaseTransition_inverse_point G s t y haxis hyt]
  exact hy.2

/-- Actual seam-coordinate matrices obey the literal original derivative
normal transition because both sides represent the SAME actual unit frame. -/
theorem actualRelativeSeamChartMatrix_transition (G : Geometry d) (side : Bool)
    (s t : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    ∀ v : Model 2,
      actualRelativeSeamChartMatrix G side t
          (baseTransition G (actualRelativeGaugedNormalChart G s)
            (actualRelativeGaugedNormalChart G t) y) v =
        normalTransition G (actualRelativeGaugedNormalChart G s)
          (actualRelativeGaugedNormalChart G t) y (actualRelativeSeamChartMatrix G side s y v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  intro v
  let p := (fixedSurfaceChart G s).symm y
  let b := baseTransition G (actualRelativeGaugedNormalChart G s)
    (actualRelativeGaugedNormalChart G t)
  have haxis := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mpr hy.1
  have hpt : surfaceMap d p ∈ (actualRelativeGaugedNormalChart G t).chart.target := by
    rwa [actualRelativeGaugedChart_axis_point G s y hy.1] at hyt
  have htold := ((actualRelativeGaugedChart_surface_target_iff G t p).mp hpt).1
  have htarget := actualRelativeSeamConnectionDomain_transition G side s t y hy hyt
  have hpoint : (fixedSurfaceChart G t).symm (b y) = p :=
    actualGaugedBaseTransition_inverse_point G s t y haxis hyt
  have hleft := actualRelativeSeamChartMatrix_frame G side t (b y) htarget.1 v
  rw [hpoint] at hleft
  have hright := actualRelativeSeamChartMatrix_frame G side s y hy.1 v
  have hchange := actualRelativeNormalizedFrame_transition G s t p ⟨hy.1.2, htold⟩
    (actualRelativeSeamChartMatrix G side s y v)
  have hnormal : normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t) y = normalizedCoordChange G s t p :=
    actualRelativeGaugedChart_normalTransition_pullback G s t y haxis hyt
  apply (actualRelativeNormalizedFrame_isInvertible G t p htold).injective
  rw [hnormal]
  exact hleft.trans (hchange.trans hright).symm

/-- Differentiate the actual matrix cocycle on its actual open overlap.
Both base and matrix derivatives are the original FULL derivatives. -/
theorem actualRelativeSeamChartMatrix_transition_fderiv (G : Geometry d) (side : Bool)
    (s t : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let h := normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    let b := baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    ∀ v w : Model 2,
      (fderiv ℝ (actualRelativeSeamChartMatrix G side t) (b y) (fderiv ℝ b y v)) w =
        h y ((fderiv ℝ (actualRelativeSeamChartMatrix G side s) y v) w) +
          (fderiv ℝ h y v) (actualRelativeSeamChartMatrix G side s y w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let h := normalTransition G C D
  let b := baseTransition G C D
  let gs := actualRelativeSeamChartMatrix G side s
  let gt := actualRelativeSeamChartMatrix G side t
  intro v w
  have haxis := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mpr hy.1
  have htarget := actualRelativeSeamConnectionDomain_transition G side s t y hy hyt
  have hgs : DifferentiableAt ℝ gs y :=
    ((actualRelativeSeamChartMatrix_contDiffOn G side s).contDiffAt
      ((actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy)).differentiableAt (by simp)
  have hgt : DifferentiableAt ℝ gt (b y) :=
    ((actualRelativeSeamChartMatrix_contDiffOn G side t).contDiffAt
      ((actualRelativeSeamConnectionDomain_isOpen G side t).mem_nhds htarget)).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ h y :=
    (normalTransition_smoothAt G C D y haxis hyt).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ b y :=
    (baseTransition_smoothAt G C D y haxis hyt).differentiableAt (by simp)
  have he : (gt ∘ b) =ᶠ[𝓝 y] (fun z => (h z).comp (gs z)) := by
    filter_upwards [(actualRelativeSeamConnectionDomain_isOpen G side s).mem_nhds hy,
      transition_overlap_eventually G C D y haxis hyt] with z hz hzt
    apply ContinuousLinearMap.ext
    intro u
    exact actualRelativeSeamChartMatrix_transition G side s t z hz hzt.2 u
  have hder := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp y hgt hb] at hder
  have hl := congrArg (fun A : Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2) => A v w) hder
  have hr := congrArg (fun A : Model 2 →L[ℝ] (Model 2 →L[ℝ] Model 2) => A v w)
    (hh.hasFDerivAt.clm_comp hgs.hasFDerivAt).fderiv
  change (fderiv ℝ gt (b y) (fderiv ℝ b y v)) w =
    fderiv ℝ (fun z => (h z).comp (gs z)) y v w at hl
  change fderiv ℝ (fun z => (h z).comp (gs z)) y v w =
    h y (fderiv ℝ gs y v w) + fderiv ℝ h y v (gs y w) at hr
  exact hl.trans hr

/-- The actual local flat coefficients satisfy the ORIGINAL plus-sign
connection law on every genuine seam overlap. Their covariance is proved
from the actual unit-frame matrices and their full derivative cocycle. -/
theorem actualRelativeSeamFlatConnection_transition (G : Geometry d) (side : Bool)
    (s t : Surface d) (y : Model 2)
    (hy : y ∈ actualRelativeSeamConnectionDomain G side s)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let h := normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    let b := baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    PositiveOrthogonal (h y) ∧ ∀ v w : Model 2,
      fderiv ℝ h y v w + actualRelativeSeamFlatConnection G side t (b y)
          (fderiv ℝ b y v) • normalQuarterTurn (h y w) =
        actualRelativeSeamFlatConnection G side s y v • h y (normalQuarterTurn w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let h := normalTransition G C D
  let b := baseTransition G C D
  let gs := actualRelativeSeamChartMatrix G side s
  let gt := actualRelativeSeamChartMatrix G side t
  have haxis := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mpr hy.1
  have htarget := actualRelativeSeamConnectionDomain_transition G side s t y hy hyt
  refine ⟨(preferredNormalConnectionPullback_gauged_transition G s t y haxis hyt).1, ?_⟩
  have hinj : Injective (gs y) := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro u hu
    change gs y u = 0 at hu
    have hpair := actualRelativeSeamChartMatrix_orthogonal G side s y hy u u
    rw [hu, inner_zero_left] at hpair
    exact inner_self_eq_zero.mp hpair.symm
  have hsurj : Surjective (gs y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (gs y).toLinearMap)).mp hinj
  intro v z
  obtain ⟨w, rfl⟩ := hsurj z
  have hs := actualRelativeSeamFlatConnection_parallel G side s y hy v w
  have ht := actualRelativeSeamFlatConnection_parallel G side t (b y) htarget
    (fderiv ℝ b y v) w
  rw [actualRelativeSeamChartMatrix_transition_fderiv G side s t y hy hyt v w,
    actualRelativeSeamChartMatrix_transition G side s t y hy hyt w] at ht
  have hs' : h y (fderiv ℝ gs y v w) +
      actualRelativeSeamFlatConnection G side s y v • h y (normalQuarterTurn (gs y w)) = 0 := by
    have hhs := congrArg (h y) hs
    simpa only [map_add, map_smul, map_zero] using hhs
  have he : h y (fderiv ℝ gs y v w) +
      (fderiv ℝ h y v (gs y w) +
        actualRelativeSeamFlatConnection G side t (b y) (fderiv ℝ b y v) •
          normalQuarterTurn (h y (gs y w))) =
      h y (fderiv ℝ gs y v w) +
        actualRelativeSeamFlatConnection G side s y v • h y (normalQuarterTurn (gs y w)) := by
    calc
      _ = 0 := by simpa only [add_assoc] using ht
      _ = _ := hs'.symm
  exact add_left_cancel he

/-- A cutoff has the same scalar value in both actual coordinate systems,
because the inverse base points are literally equal. -/
theorem actualRelativeEndCutoffInChart_transition (G : Geometry d) (side : Bool)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    actualRelativeEndCutoffInChart G side t
        (baseTransition G (actualRelativeGaugedNormalChart G s)
          (actualRelativeGaugedNormalChart G t) y) =
      actualRelativeEndCutoffInChart G side s y := by
  unfold actualRelativeEndCutoffInChart
  rw [actualGaugedBaseTransition_inverse_point G s t y hy hyt]

/-- The actual cutoff correction intertwines the original J action on the
FULL genuine overlap. A nonzero cutoff supplies its actual seam membership;
where it is zero no off-domain connection law is invoked. -/
theorem actualRelativeEndConnectionCorrection_transition (G : Geometry d) (side : Bool)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let h := normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    let b := baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    ∀ v w : Model 2,
      actualRelativeEndConnectionCorrection G side t (b y) (fderiv ℝ b y v) •
          normalQuarterTurn (h y w) =
        actualRelativeEndConnectionCorrection G side s y v • h y (normalQuarterTurn w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let h := normalTransition G C D
  let b := baseTransition G C D
  intro v w
  change actualRelativeEndConnectionCorrection G side t (b y) (fderiv ℝ b y v) •
      normalQuarterTurn (h y w) =
    actualRelativeEndConnectionCorrection G side s y v • h y (normalQuarterTurn w)
  have hcut : actualRelativeEndCutoffInChart G side t (b y) =
      actualRelativeEndCutoffInChart G side s y :=
    actualRelativeEndCutoffInChart_transition G side s t y hy hyt
  by_cases hz : actualRelativeEndCutoffInChart G side s y = 0
  · simp only [actualRelativeEndConnectionCorrection, ContinuousLinearMap.smul_apply,
      hcut, hz, zero_smul, zero_apply]
  · have hbase := (actualRelativeGaugedChart_axis_source_iff_preferredDomain G s y).mp hy
    have hp : (fixedSurfaceChart G s).symm y ∈ wholeSeamSurfaceNormalDomain G side :=
      (actualRelativeNormalCutoff_properties G side).2.2
        (subset_tsupport (actualRelativeNormalCutoff G side : Surface d → ℝ) hz)
    have hf := (actualRelativeSeamFlatConnection_transition G side s t y ⟨hbase, hp⟩ hyt).2 v w
    have h0 := (preferredNormalConnectionPullback_gauged_transition G s t y hy hyt).2 v w
    have hd :
        (actualRelativeSeamFlatConnection G side t (b y) (fderiv ℝ b y v) -
          preferredNormalConnectionPullback G t (b y) (fderiv ℝ b y v)) •
            normalQuarterTurn (h y w) =
        (actualRelativeSeamFlatConnection G side s y v - preferredNormalConnectionPullback G s y v) •
            h y (normalQuarterTurn w) := by
      rw [sub_smul, sub_smul]
      apply sub_eq_sub_iff_add_eq_add.mpr
      rw [← h0, ← hf]
      abel
    have hh := congrArg (fun z : Model 2 => actualRelativeEndCutoffInChart G side s y • z) hd
    simpa only [actualRelativeEndConnectionCorrection, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, hcut, smul_eq_mul, smul_smul] using hh

/-- The G-only constructed relative connection satisfies the ORIGINAL full
plus-sign law for the ACTUAL T-gauged charts on their whole genuine overlap. -/
theorem actualRelativeEndCorrectedConnection_transition (G : Geometry d)
    (s t : Surface d) (y : Model 2)
    (hy : axisCoordinates y ∈ (actualRelativeGaugedNormalChart G s).chart.source)
    (hyt : (actualRelativeGaugedNormalChart G s).chart (axisCoordinates y) ∈
      (actualRelativeGaugedNormalChart G t).chart.target) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := G.surfaceCharts
    letI := G.surfaceManifold
    letI := actualNormalTotalTopology G
    letI := actualNormalFiberBundle G
    letI := actualNormalVectorBundle G
    letI := actualNormalContMDiffVectorBundle G
    let h := normalTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    let b := baseTransition G (actualRelativeGaugedNormalChart G s)
      (actualRelativeGaugedNormalChart G t)
    PositiveOrthogonal (h y) ∧ ∀ v w : Model 2,
      fderiv ℝ h y v w + actualRelativeEndCorrectedConnection G t (b y)
          (fderiv ℝ b y v) • normalQuarterTurn (h y w) =
        actualRelativeEndCorrectedConnection G s y v • h y (normalQuarterTurn w) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  letI := actualNormalTotalTopology G
  letI := actualNormalFiberBundle G
  letI := actualNormalVectorBundle G
  letI := actualNormalContMDiffVectorBundle G
  dsimp only
  let C := actualRelativeGaugedNormalChart G s
  let D := actualRelativeGaugedNormalChart G t
  let h := normalTransition G C D
  let b := baseTransition G C D
  have h0 := preferredNormalConnectionPullback_gauged_transition G s t y hy hyt
  refine ⟨h0.1, ?_⟩
  intro v w
  have hf := actualRelativeEndConnectionCorrection_transition G false s t y hy hyt v w
  have ht := actualRelativeEndConnectionCorrection_transition G true s t y hy hyt v w
  simp only [actualRelativeEndCorrectedConnection, ContinuousLinearMap.add_apply, add_smul]
  rw [hf, ht]
  have hh := congrArg (fun z : Model 2 => z +
      actualRelativeEndConnectionCorrection G false s y v • h y (normalQuarterTurn w) +
      actualRelativeEndConnectionCorrection G true s y v • h y (normalQuarterTurn w)) (h0.2 v w)
  simpa only [add_assoc] using hh

end KnotHolonomy.ContractRevision20261026.NativeActualRelativeEndFlatConnection
end

end

