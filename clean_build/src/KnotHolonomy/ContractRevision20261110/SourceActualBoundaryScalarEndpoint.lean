import KnotHolonomy.ContractRevision20261031.ActualBoundaryPathQuotient

/-! Literal real increments of the SAME original boundary scalar phase.
The original phase atlas and the original chosen finite path cover are
reused unchanged. The previously verified neutral finite transport is
used only as an algebraic encoding of real addition; no phase is reduced
modulo a period, and no new physical connection or input is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarEndpoint
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261031
open NativeLocalConeCoordinateReadout ActualBoundaryEndpointHomotopyGrid
open ActualBoundaryPathQuotient FixedRootAffineOverlap FixedRootEndpointTransport
open FixedRootEndpointGrid FixedRootPathSubdivision FixedRootSubdivisionMaxGrid

theorem scalarEndpoint_apply {X : Type*} (psi : X → ℝ)
    (x y : X) (v : Fin 3 → ℝ) (c : Fin 3) :
    rootEndpointTransport (fun _ => 0) (fun _ => psi) x y v c =
      v c + (psi y - psi x) := by
  fin_cases c <;> simp [rootEndpointTransport,rootPhaseRotate]

theorem scalarSubdivision_apply {X J : Type*} (gamma : I → X)
    (t : ℕ → I) (chart : ℕ → J) (psi : J → X → ℝ)
    (N : ℕ) (v : Fin 3 → ℝ) (c : Fin 3) :
    rootSubdivisionTransport gamma t chart (fun _ _ => 0) (fun a _ => psi a) N v c =
      v c + ∑ i ∈ Finset.range N,
        (psi (chart i) (gamma (t (i+1))) - psi (chart i) (gamma (t i))) := by
  induction N with
  | zero => simp [rootSubdivisionTransport,rootGridRow]
  | succ n ih =>
      change rootEndpointTransport (fun _ => 0) (fun _ => psi (chart n))
        (gamma (t n)) (gamma (t (n+1)))
        (rootSubdivisionTransport gamma t chart (fun _ _ => 0) (fun a _ => psi a) n v) c = _
      rw [scalarEndpoint_apply,ih,Finset.sum_range_succ]
      ring

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool)

/-- Equality of literal real increments on an actual connected overlap.
Both gradients are the same original boundary scalar coefficient. -/
theorem actualBoundaryScalar_increment_eq (hAb : AbelianBoundary S)
    (a b : Complement (ASDGeometry.endKnot (K := K) side)) (x y : Model 3)
    (hxy : JoinedIn
      ((actualBoundaryLocalPhaseData S hS anchor side hAb a).domain ∩
       (actualBoundaryLocalPhaseData S hS anchor side hAb b).domain) x y) :
    (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase y -
        (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase x =
      (actualBoundaryLocalPhaseData S hS anchor side hAb b).phase y -
        (actualBoundaryLocalPhaseData S hS anchor side hAb b).phase x := by
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb a
  let B := actualBoundaryLocalPhaseData S hS anchor side hAb b
  let W := pathComponentIn (A.domain ∩ B.domain) x
  have hWx : x ∈ W := mem_pathComponentIn_self hxy.source_mem
  have hWy : y ∈ W := hxy
  have hW : IsOpen W := (A.domain_isOpen.inter B.domain_isOpen).pathComponentIn x
  have hWconn : IsPreconnected W :=
    (isPathConnected_pathComponentIn hxy.source_mem).isConnected.isPreconnected
  have hWUV : W ⊆ A.domain ∩ B.domain := pathComponentIn_subset
  have hdA : DifferentiableOn ℝ A.phase W :=
    (A.phase_smooth.differentiableOn (by simp)).mono (hWUV.trans inter_subset_left)
  have hdB : DifferentiableOn ℝ B.phase W :=
    (B.phase_smooth.differentiableOn (by simp)).mono (hWUV.trans inter_subset_right)
  have hgrad (z : Model 3) (hz : z ∈ W) : fderiv ℝ A.phase z = fderiv ℝ B.phase z := by
    have he : (fderiv ℝ A.phase z).toLinearMap = (fderiv ℝ B.phase z).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      intro i
      exact (A.phase_gradient z (hWUV hz).1 i).trans (B.phase_gradient z (hWUV hz).2 i).symm
    ext v
    exact LinearMap.congr_fun he v
  have hzero : W.EqOn (fderiv ℝ (fun z => A.phase z - B.phase z)) 0 := by
    intro z hz
    change fderiv ℝ (fun z => A.phase z - B.phase z) z = 0
    rw [fderiv_fun_sub (hdA.differentiableAt (hW.mem_nhds hz))
      (hdB.differentiableAt (hW.mem_nhds hz)),hgrad z hz,sub_self]
  have hc := hW.is_const_of_fderiv_eq_zero hWconn (hdA.sub hdB) hzero hWy hWx
  change A.phase y - B.phase y = A.phase x - B.phase x at hc
  change A.phase y - A.phase x = B.phase y - B.phase x
  linarith

theorem actualBoundaryScalar_endpoint_compatibility (hAb : AbelianBoundary S)
    (a b : Complement (ASDGeometry.endKnot (K := K) side)) (x y : Model 3)
    (hxy : JoinedIn
      ((actualBoundaryLocalPhaseData S hS anchor side hAb a).domain ∩
       (actualBoundaryLocalPhaseData S hS anchor side hAb b).domain) x y) :
    rootEndpointTransport (fun _ => 0)
        (fun _ => (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase) x y =
      rootEndpointTransport (fun _ => 0)
        (fun _ => (actualBoundaryLocalPhaseData S hS anchor side hAb b).phase) x y := by
  funext v c
  rw [scalarEndpoint_apply,scalarEndpoint_apply,
    actualBoundaryScalar_increment_eq S hS anchor side hAb a b x y hxy]

/-- The existing internally selected cover, with literal real phase
increments. This is the positive integral convention for the original b. -/
def actualBoundaryScalarPathIntegral (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) : ℝ :=
  let d := actualBoundaryPathCoverData S hS anchor side hAb gamma
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  ∑ i ∈ Finset.range d.N,
    ((actualBoundaryLocalPhaseData S hS anchor side hAb (d.chart i)).phase
        (C (gamma (d.t (i+1)))) -
      (actualBoundaryLocalPhaseData S hS anchor side hAb (d.chart i)).phase
        (C (gamma (d.t i))))

def actualBoundaryScalarPathTransport (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y) :
    (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  let d := actualBoundaryPathCoverData S hS anchor side hAb gamma
  rootSubdivisionTransport
    (fun t => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor (gamma t))
    d.t d.chart (fun _ _ => 0)
    (fun a _ => (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase) d.N

theorem actualBoundaryScalarPathTransport_apply (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (v : Fin 3 → ℝ) (c : Fin 3) :
    actualBoundaryScalarPathTransport S hS anchor side hAb gamma v c =
      v c + actualBoundaryScalarPathIntegral S hS anchor side hAb gamma := by
  let d := actualBoundaryPathCoverData S hS anchor side hAb gamma
  exact scalarSubdivision_apply
    (fun t => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor (gamma t))
    d.t d.chart (fun a => (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase) d.N v c

theorem actualBoundaryScalarPathTransport_eq_subdivision (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chart : ℕ → Complement (ASDGeometry.endKnot (K := K) side))
    (hcover : ∀ i < N, MapsTo
      (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor (gamma s))
      (Icc (t i) (t (i+1)))
      (actualBoundaryLocalPhaseData S hS anchor side hAb (chart i)).domain) :
    actualBoundaryScalarPathTransport S hS anchor side hAb gamma =
      rootSubdivisionTransport
        (fun s => nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor (gamma s))
        t chart (fun _ _ => 0)
        (fun a _ => (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase) N := by
  let d := actualBoundaryPathCoverData S hS anchor side hAb gamma
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  have hC : Continuous C := (nativeConeModelCoordinates_isOpenEmbedding _ anchor).continuous
  exact rootSubdivisionTransport_eq_via_maxGrid (fun s => C (gamma s))
    (hC.comp gamma.continuous) (fun a => (A a).domain) (fun _ _ => 0)
    (fun a _ => (A a).phase)
    (actualBoundaryScalar_endpoint_compatibility S hS anchor side hAb)
    d.t d.zero d.monotone d.N d.one d.chart d.cover t ht0 ht N htN chart hcover

theorem actualBoundaryScalarPathIntegral_local (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (gamma : Path x y)
    (a : Complement (ASDGeometry.endKnot (K := K) side))
    (hlocal : ∀ t : I,
      nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor (gamma t) ∈
        (actualBoundaryLocalPhaseData S hS anchor side hAb a).domain) :
    actualBoundaryScalarPathIntegral S hS anchor side hAb gamma =
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor y) -
      (actualBoundaryLocalPhaseData S hS anchor side hAb a).phase
        (nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor x) := by
  let d := actualBoundaryPathCoverData S hS anchor side hAb gamma
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  have hC : Continuous C := (nativeConeModelCoordinates_isOpenEmbedding _ anchor).continuous
  have he := rootSubdivisionTransport_eq_oneChart (fun t => C (gamma t))
    (hC.comp gamma.continuous) (fun a => (A a).domain) (fun _ _ => 0)
    (fun a _ => (A a).phase)
    (actualBoundaryScalar_endpoint_compatibility S hS anchor side hAb)
    a hlocal d.t d.zero d.monotone d.N d.one d.chart d.cover
  have hv := congrArg (fun f => f (0 : Fin 3 → ℝ) 0) he
  change actualBoundaryScalarPathTransport S hS anchor side hAb gamma 0 0 = _ at hv
  rw [actualBoundaryScalarPathTransport_apply,scalarEndpoint_apply] at hv
  simpa only [Pi.zero_apply,zero_add,Path.source,Path.target] using hv

end KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarEndpoint
