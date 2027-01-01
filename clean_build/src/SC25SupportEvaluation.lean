import SC25TopEvaluation

/-! Literal support descent for the original SC22 integral.  No smoothing
inverse is used to assert that support has been preserved. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory Convexity
open scoped Manifold Simplicial ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace
open SC01 SC20Actual SC22 SC22R1 P009Applications
open AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem simplexCoefficient_zero_on_image (m k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋m⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋m⦌) s)
    (a : OmegaF x d n hn k)
    (hzero : ∀ w : StdSimplex ℝ (Fin (m+1)),
      a.val ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n))
        (Opposite.op ⦋m⦌) s) w) = 0) :
    EqOn (simplexCoefficient x d n hn m k s hs a) 0
      (IF01.coordinateSimplex m) := by
  letI := capFilledChartedSpace x d n hn
  intro z hz
  obtain ⟨p,U,hU,hzU,f,hf,hsrc,hread⟩ :=
    actual_local_affine_extension x d n hn m s hs z hz
  have hf' : ContDiffOn ℝ ∞ f U := fun y hy => (hf y hy).contDiffWithinAt
  rw [simplexCoefficient_readback x d n hn m k s hs a
    p U hU f hf' hsrc hread z hz hzU]
  dsimp only [nativeCoordinate]
  rw [hread z hz hzU, (extChartAt (𝓡∂4) p).left_inv (hsrc z hz hzU), hzero]
  rfl

theorem simplexIntegral_zero_on_image (k : ℕ)
    (s : (TopCat.toSSet.obj (TopCat.of (SC01.Filled x d n))).obj (Opposite.op ⦋k⦌))
    (hs : letI := capFilledChartedSpace x d n hn
      hasSmoothNeighborhood (𝓡∂4) (Opposite.op ⦋k⦌) s)
    (a : OmegaF x d n hn k)
    (hzero : ∀ w : StdSimplex ℝ (Fin (k+1)),
      a.val ((TopCat.toSSetObjEquiv (TopCat.of (SC01.Filled x d n))
        (Opposite.op ⦋k⦌) s) w) = 0) :
    simplexIntegral x d n hn k s hs a = 0 := by
  unfold simplexIntegral
  rw [coefficientIntegral_congr k _ _
    (simplexCoefficient_zero_on_image x d n hn k k s hs a hzero)]
  simp [coefficientIntegral]

def supportInclusion (O : Set (SC01.Filled x d n)) :
    (supported (filledSmoothSingular x d n hn) O).toSSet ⟶
      actualSmoothSingular x d n hn :=
  SSet.Subcomplex.homOfLE (fun _ _ h => h.1)

instance supportInclusion_mono (O : Set (SC01.Filled x d n)) :
    Mono (supportInclusion x d n hn O) := by
  unfold supportInclusion
  infer_instance

def supportPair (O : Set (SC01.Filled x d n)) : SSetPair.{0} :=
  SSetPair.of (supportInclusion x d n hn O)

theorem absoluteIntegration_support_zero (O : Set (SC01.Filled x d n))
    (k : ℕ) (a : OmegaF x d n hn k) (hzero : ∀ y ∈ O, a.val y = 0) :
    (SSet.chainComplexMap (supportInclusion x d n hn O) rationalCoeff).f k ≫
      absoluteIntegration x d n hn k a = 0 := by
  apply cochainOfValues_boundary_zero (supportPair x d n hn O)
  intro s
  apply simplexIntegral_zero_on_image x d n hn k
  intro w
  exact hzero _ (s.property.2 w)

def supportIntegral (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : OmegaF x d n hn k) (hzero : ∀ y ∈ O, a.val y = 0) :
    RelativeCochain (supportPair x d n hn O) k :=
  relativeDesc (supportPair x d n hn O) k (absoluteIntegration x d n hn k a)
    (absoluteIntegration_support_zero x d n hn O k a hzero)

theorem supportIntegral_forget (O : Set (SC01.Filled x d n)) (k : ℕ)
    (a : OmegaF x d n hn k) (hzero : ∀ y ∈ O, a.val y = 0) :
    relativeForget (supportPair x d n hn O) k (supportIntegral x d n hn O k a hzero) =
      absoluteIntegration x d n hn k a :=
  relativeDesc_forget _ _ _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
