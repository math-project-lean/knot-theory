import KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarEndpoint
import KnotHolonomy.ContractRevision20261031.FixedRootPathConcatenation

/-! The genuine additive real period of the SAME original boundary b.
All path subdivision and homotopy data are supplied from the retained
original phase atlas. The real increments are never exponentiated here.
The original fundamental-group multiplication order is respected. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriod
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 EndpointIndexContracts
open KnotHolonomy.ContractRevision20261031
open NativeLocalConeCoordinateReadout ActualBoundaryEndpointHomotopyGrid
open ActualBoundaryPathQuotient FixedRootEndpointTransport FixedRootEndpointGrid
open FixedRootPathSubdivision FixedRootEndpointHomotopyGrid FixedRootHomotopyBoundaryReadback
open FixedRootPathConcatenation SourceActualBoundaryScalarEndpoint

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (anchor : Circle) (side : Bool)

theorem actualBoundaryScalarPathTransport_homotopy (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p q : Path x y) (H : Path.Homotopy p q) :
    actualBoundaryScalarPathTransport S hS anchor side hAb p =
      actualBoundaryScalarPathTransport S hS anchor side hAb q := by
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  let F := fun a (_ : Fin 3) => (A a).phase
  let f : I × I → Model 3 := fun z => C (H (z.2,z.1))
  have hC : Continuous C := (nativeConeModelCoordinates_isOpenEmbedding _ anchor).continuous
  have hh : Continuous (fun z : I × I => H (z.2,z.1)) :=
    Continuous.comp (g := fun z : I × I => H z) (f := Prod.swap)
      H.toHomotopy.continuous continuous_swap
  have hf : Continuous f := hC.comp hh
  obtain ⟨t,ht0,ht,N,htN,cell,hcell⟩ := exists_rootEndpointCoverGrid f hf
    (fun a => (A a).domain) (fun a => (A a).domain_isOpen)
    (fun z => ⟨H (z.2,z.1),(A (H (z.2,z.1))).center_mem⟩)
  have hboundary := rootEndpointCoverGrid_fixedEnds f hf (fun a => (A a).domain)
    (fun _ _ => 0) F (actualBoundaryScalar_endpoint_compatibility S hS anchor side hAb)
    t ht0 ht N htN cell hcell
    (by intro s; simp only [f,Path.Homotopy.source])
    (by intro s; simp only [f,Path.Homotopy.target])
  have hpread (s : I) : f (s,t 0) = C (p s) := by
    change C (H (t 0,s)) = C (p s)
    rw [ht0]
    exact congrArg C (H.apply_zero s)
  have hqread (s : I) : f (s,t N) = C (q s) := by
    change C (H (t N,s)) = C (q s)
    rw [htN]
    exact congrArg C (H.apply_one s)
  have hpcover := rootCoverBoundary_cover f t cell (fun a => (A a).domain)
    ht hcell 0 (fun s => C (p s)) hpread
  have hqcover := rootCoverBoundary_cover f t cell (fun a => (A a).domain)
    ht hcell N (fun s => C (q s)) hqread
  have hp := actualBoundaryScalarPathTransport_eq_subdivision S hS anchor side hAb p
    t ht0 ht N htN (fun i => cell i 0) (fun i _ => hpcover i)
  have hq := actualBoundaryScalarPathTransport_eq_subdivision S hS anchor side hAb q
    t ht0 ht N htN (fun i => cell i N) (fun i _ => hqcover i)
  have hb := rootCoverBoundary_transport f t cell (fun _ _ => 0) F
    0 (fun s => C (p s)) hpread N
  have ht' := rootCoverBoundary_transport f t cell (fun _ _ => 0) F
    N (fun s => C (q s)) hqread N
  exact hp.trans (hb.symm.trans (hboundary.symm.trans (ht'.trans hq.symm)))

theorem actualBoundaryScalarPathIntegral_homotopy (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p q : Path x y) (H : Path.Homotopy p q) :
    actualBoundaryScalarPathIntegral S hS anchor side hAb p =
      actualBoundaryScalarPathIntegral S hS anchor side hAb q := by
  have he := congrArg (fun f => f (0 : Fin 3 → ℝ) 0)
    (actualBoundaryScalarPathTransport_homotopy S hS anchor side hAb p q H)
  simpa only [actualBoundaryScalarPathTransport_apply,Pi.zero_apply,zero_add] using he

theorem actualBoundaryScalarPathTransport_trans (hAb : AbelianBoundary S)
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path x y) (q : Path y z) :
    actualBoundaryScalarPathTransport S hS anchor side hAb (p.trans q) =
      actualBoundaryScalarPathTransport S hS anchor side hAb q ∘
        actualBoundaryScalarPathTransport S hS anchor side hAb p := by
  let A := actualBoundaryLocalPhaseData S hS anchor side hAb
  let C := nativeConeModelCoordinates (ASDGeometry.endKnot (K := K) side) anchor
  let F := fun a (_ : Fin 3) => (A a).phase
  have hC : Continuous C := (nativeConeModelCoordinates_isOpenEmbedding _ anchor).continuous
  let pg : Path (C x) (C y) := p.map hC
  let qg : Path (C y) (C z) := q.map hC
  let dp := actualBoundaryPathCoverData S hS anchor side hAb p
  let dq := actualBoundaryPathCoverData S hS anchor side hAb q
  let t := concatTime dp.t dq.t dp.N
  let chart := concatChart dp.chart dq.chart dp.N
  have hpath : (fun r : I => C ((p.trans q) r)) = (fun r : I => (pg.trans qg) r) := by
    change (((p.trans q).map hC) : I → Model 3) = _
    rw [Path.map_trans]
  have hd := concatSubdivision_cover pg qg (fun a => (A a).domain)
    dp.t dp.zero dp.monotone dp.N dp.one dp.chart dp.cover
    dq.t dq.zero dq.monotone dq.N dq.one dq.chart dq.cover
  have hcover : ∀ i < dp.N+dq.N, MapsTo (fun r => C ((p.trans q) r))
      (Icc (t i) (t (i+1))) (A (chart i)).domain := by
    intro i hi
    rw [hpath]
    exact hd.2.2.2 i hi
  rw [actualBoundaryScalarPathTransport_eq_subdivision S hS anchor side hAb
    (p.trans q) t hd.1 hd.2.1 (dp.N+dq.N) hd.2.2.1 chart hcover]
  change rootSubdivisionTransport (fun r => C ((p.trans q) r)) t chart
      (fun _ _ => 0) F (dp.N+dq.N) = _
  rw [hpath]
  exact concatSubdivision_transport pg qg dp.t dq.t dp.N dq.N dp.one dq.zero
    dp.chart dq.chart (fun _ _ => 0) F

theorem actualBoundaryScalarPathIntegral_trans (hAb : AbelianBoundary S)
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path x y) (q : Path y z) :
    actualBoundaryScalarPathIntegral S hS anchor side hAb (p.trans q) =
      actualBoundaryScalarPathIntegral S hS anchor side hAb p +
        actualBoundaryScalarPathIntegral S hS anchor side hAb q := by
  have he := congrArg (fun f => f (0 : Fin 3 → ℝ) 0)
    (actualBoundaryScalarPathTransport_trans S hS anchor side hAb p q)
  simpa only [Function.comp_apply,actualBoundaryScalarPathTransport_apply,Pi.zero_apply,zero_add] using he

theorem actualBoundaryScalarPathIntegral_refl (hAb : AbelianBoundary S)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryScalarPathIntegral S hS anchor side hAb (Path.refl x) = 0 := by
  have he := actualBoundaryScalarPathIntegral_local S hS anchor side hAb (Path.refl x) x
    (fun _ => (actualBoundaryLocalPhaseData S hS anchor side hAb x).center_mem)
  simpa only [sub_self] using he

def actualBoundaryScalarPathClassIntegral (hAb : AbelianBoundary S)
    (x y : Complement (ASDGeometry.endKnot (K := K) side)) :
    Path.Homotopic.Quotient x y → ℝ :=
  Quotient.lift (actualBoundaryScalarPathIntegral S hS anchor side hAb)
    (fun p q h => h.elim (fun H =>
      actualBoundaryScalarPathIntegral_homotopy S hS anchor side hAb p q H))

@[simp] theorem actualBoundaryScalarPathClassIntegral_mk (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)} (p : Path x y) :
    actualBoundaryScalarPathClassIntegral S hS anchor side hAb x y
      (Path.Homotopic.Quotient.mk p) = actualBoundaryScalarPathIntegral S hS anchor side hAb p := rfl

theorem actualBoundaryScalarPathClassIntegral_trans (hAb : AbelianBoundary S)
    {x y z : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    actualBoundaryScalarPathClassIntegral S hS anchor side hAb x z (p.trans q) =
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb x y p +
        actualBoundaryScalarPathClassIntegral S hS anchor side hAb y z q := by
  refine Quotient.inductionOn₂ p q ?_
  intro a b
  exact actualBoundaryScalarPathIntegral_trans S hS anchor side hAb a b

@[simp] theorem actualBoundaryScalarPathClassIntegral_refl (hAb : AbelianBoundary S)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x
      (Path.Homotopic.Quotient.refl x) = 0 :=
  actualBoundaryScalarPathIntegral_refl S hS anchor side hAb x

theorem actualBoundaryScalarPathClassIntegral_symm (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path.Homotopic.Quotient x y) :
    actualBoundaryScalarPathClassIntegral S hS anchor side hAb y x p.symm =
      -actualBoundaryScalarPathClassIntegral S hS anchor side hAb x y p := by
  have he := actualBoundaryScalarPathClassIntegral_trans S hS anchor side hAb p p.symm
  rw [Path.Homotopic.Quotient.trans_symm,actualBoundaryScalarPathClassIntegral_refl] at he
  linarith

/-- The actual literal period homomorphism, constructed from the same
original scalar connection, before any cap matching or hR input. -/
def actualBoundaryScalarPeriodHom (hAb : AbelianBoundary S)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) :
    FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x g)
  map_one' := by
    change actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x
      (Path.Homotopic.Quotient.refl x) = 0
    exact actualBoundaryScalarPathClassIntegral_refl S hS anchor side hAb x
  map_mul' g h := by
    change actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x (h.trans g) =
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x g +
        actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x h
    rw [actualBoundaryScalarPathClassIntegral_trans,add_comm]

theorem actualBoundaryScalarPeriodHom_path (hAb : AbelianBoundary S)
    (x : Complement (ASDGeometry.endKnot (K := K) side)) (p : Path x x) :
    Multiplicative.toAdd (actualBoundaryScalarPeriodHom S hS anchor side hAb x
      (FundamentalGroup.fromPath ⟦p⟧)) =
      actualBoundaryScalarPathIntegral S hS anchor side hAb p := rfl

private theorem changeBase_path_apply {X : Type*} [TopologicalSpace X]
    {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p g =
      ((Path.Homotopic.Quotient.mk p).symm.trans g).trans (Path.Homotopic.Quotient.mk p) := by
  refine Quotient.inductionOn g ?_
  intro gamma
  change ⟦p.symm.trans (gamma.trans p)⟧ = ⟦(p.symm.trans gamma).trans p⟧
  exact Quotient.sound (Path.Homotopic.trans_assoc p.symm gamma p).symm

theorem actualBoundaryScalarPeriodHom_basepoint (hAb : AbelianBoundary S)
    {x y : Complement (ASDGeometry.endKnot (K := K) side)}
    (p : Path x y) (g : FundamentalGroup (Complement (ASDGeometry.endKnot (K := K) side)) x) :
    actualBoundaryScalarPeriodHom S hS anchor side hAb y
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p g) =
        actualBoundaryScalarPeriodHom S hS anchor side hAb x g := by
  change Multiplicative.ofAdd
    (actualBoundaryScalarPathClassIntegral S hS anchor side hAb y y
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p g)) = _
  rw [changeBase_path_apply,actualBoundaryScalarPathClassIntegral_trans,
    actualBoundaryScalarPathClassIntegral_trans,actualBoundaryScalarPathClassIntegral_symm]
  change (-actualBoundaryScalarPathClassIntegral S hS anchor side hAb x y
      (Path.Homotopic.Quotient.mk p) +
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x g) +
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb x y
        (Path.Homotopic.Quotient.mk p) =
      actualBoundaryScalarPathClassIntegral S hS anchor side hAb x x g
  ring

end KnotHolonomy.ContractRevision20261110.SourceActualBoundaryScalarPeriod
