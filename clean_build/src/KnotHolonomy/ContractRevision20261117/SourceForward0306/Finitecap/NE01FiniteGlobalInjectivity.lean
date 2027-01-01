import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01RawNearInjectivity


noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
open Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01

open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance cp032GlobalAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp032GlobalAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp032GlobalAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp032GlobalAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp032GlobalAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp032GlobalAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

/-- Compact off-diagonal pairs of original bases have uniformly
separated actual ambient endpoint maps for two different retained
inverse patches, in small independent raw normal coordinates. -/
theorem actualNormalCompactRawFarSeparation
    (c c' : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (v' : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c')
    (Q : Set (Sigma × Sigma)) (hQ : IsCompact Q)
    (hsub : Q ⊆ (closure v.val.innerOpen ×ˢ closure v'.val.innerOpen))
    (hne : ∀ p ∈ Q, p.1 ≠ p.2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Q, ∀ w w' : V2,
      ‖w‖ < δ → ‖w'‖ < δ →
        actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c v (p.1,w) ≠
          actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c' v' (p.2,w') := by
  let E := actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c v
  let E' := actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c' v'
  let T := (V2 × V2) × (Sigma × Sigma)
  let f : T → (Sigma × V2) := fun z => (z.2.1,z.1.1)
  let g' : T → (Sigma × V2) := fun z => (z.2.2,z.1.2)
  let P₀ : (V2 × V2) → (Sigma × Sigma) → Prop := fun w p =>
    E (p.1,w.1) ≠ E' (p.2,w.2)
  have cf : Continuous f := by unfold f; fun_prop
  have cg : Continuous g' := by unfold g'; fun_prop
  have near : ∀ p ∈ Q, ∀ᶠ (z : T) in 𝓝 ((0 : V2 × V2),p), P₀ z.1 z.2 := by
    intro p hp
    have hz := actualNormalCompactSeedRawZero x d n S hn D7 P g D5 c v p.1 (hsub hp).1
    have hz' := actualNormalCompactSeedRawZero x d n S hn D7 P g D5 c' v' p.2 (hsub hp).2
    let z₀ : T := (0,p)
    have e0 : ContinuousAt E (f z₀) :=
      actualNormalCompactSeedRawEndpoint_continuousAt x d n S hn D7 P g D5 c v _ hz.1
    have e1 : ContinuousAt E' (g' z₀) :=
      actualNormalCompactSeedRawEndpoint_continuousAt x d n S hn D7 P g D5 c' v' _ hz'.1
    let F : T → X × X := fun q => (E (f q), E' (g' q))
    have cfz : ContinuousAt f z₀ := cf.continuousAt
    have cgz : ContinuousAt g' z₀ := cg.continuousAt
    have cF : ContinuousAt F z₀ :=
      (ContinuousAt.comp (f := f) (g := E) e0 cfz).prodMk
        (ContinuousAt.comp (f := g') (g := E') e1 cgz)
    have h0 : E (f z₀) ≠ E' (g' z₀) := by
      change E (p.1,0) ≠ E' (p.2,0)
      have hzEq : E (p.1,0) = p.1.val := hz.2
      have hzEq' : E' (p.2,0) = p.2.val := hz'.2
      exact fun h => hne p hp (Subtype.ext (hzEq.symm.trans (h.trans hzEq')))
    have hOpen : IsOpen {a : X × X | a.1 ≠ a.2} :=
      isClosed_diagonal.isOpen_compl
    exact cF.eventually (hOpen.mem_nhds h0)
  have allSmall : ∀ᶠ w : V2 × V2 in 𝓝 0, ∀ p ∈ Q, P₀ w p :=
    hQ.eventually_forall_of_forall_eventually near
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp allSmall
  refine ⟨δ,hδ,?_⟩
  intro p hp w w' hw hw'
  have hpair : (w,w') ∈ Metric.ball (0 : V2 × V2) δ := by
    change dist (w,w') ((0,0) : V2 × V2) < δ
    simpa only [Prod.dist_eq,dist_zero_right] using max_lt hw hw'
  exact hball hpair p hp

/-- The physically small inputs of the exact same two seed charts stay
separated throughout the compact complement of the genuine near pairs. -/
theorem actualNormalCompactSeedsPhysicalFarSeparation
    (centers : Finset Sigma)
    (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (hdiag : ∀ y : Sigma, (y,y) ∈ actualNormalPhysicalNearPairs x d n S hn D7 P g D5 centers patch)
    (c c' : Sigma) :
    let D := actualNormalPhysicalNearPairs x d n S hn D7 P g D5 centers patch
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ closure (patch c).val.innerOpen,
      ∀ y' ∈ closure (patch c').val.innerOpen, (y,y') ∉ D →
      ∀ (q : physicalNormalFiber x d n S y) (q' : physicalNormalFiber x d n S y'),
        actualNormalPhysicalSq x d n S hn D7 P g D5 y q < δ →
        actualNormalPhysicalSq x d n S hn D7 P g D5 y' q' < δ →
          actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c (patch c) y q ≠
            actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c' (patch c') y' q' := by
  intro D
  let v := patch c
  let v' := patch c'
  let U := closure v.val.innerOpen
  let U' := closure v'.val.innerOpen
  let Q := (U ×ˢ U') ∩ Dᶜ
  have hD : IsOpen D := actualNormalPhysicalNearPairs_open x d n S hn D7 P g D5 centers patch
  have hQ : IsCompact Q := (v.property.2.2.1.prod v'.property.2.2.1).inter_right hD.isClosed_compl
  have hne : ∀ p ∈ Q, p.1 ≠ p.2 := by
    intro p hp e
    have hd : (p.1,p.1) ∈ D := hdiag p.1
    have hp' : (p.1,p.2) ∈ D := by rw [← e]; exact hd
    exact hp.2 hp'
  obtain ⟨ε,hε,hsep⟩ := actualNormalCompactRawFarSeparation x d n S hn D7 P g D5 c c' v v'
    Q hQ (fun _ hp => hp.1) hne
  obtain ⟨m,hm,fa⟩ := actualNormalCompactSeedPhysicalSmallToRaw x d n S hn D7 P g D5 c v
  obtain ⟨m',hm',fb⟩ := actualNormalCompactSeedPhysicalSmallToRaw x d n S hn D7 P g D5 c' v'
  refine ⟨min (m*ε^2) (m'*ε^2),lt_min (mul_pos hm (pow_pos hε 2)) (mul_pos hm' (pow_pos hε 2)),?_⟩
  intro y hy y' hy' hyD q q' hq hq'
  let C := positiveFrameCover x d n S hn D7 P
  let w := C.frame v.val.frameIndex y q
  let w' := C.frame v'.val.frameIndex y' q'
  have hw : ‖w‖ < ε := fa ε hε y hy q (hq.trans_le (min_le_left _ _))
  have hw' : ‖w'‖ < ε := fb ε hε y' hy' q' (hq'.trans_le (min_le_right _ _))
  have hx : (y,y') ∈ Q := ⟨⟨hy,hy'⟩,hyD⟩
  have e := hsep (y,y') hx w w' hw hw'
  change actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c v (y,w) ≠
    actualNormalCompactSeedRawEndpoint x d n S hn D7 P g D5 c' v' (y',w') at e
  rw [actualNormalCompactSeedRawEndpoint_readback x d n S hn D7 P g D5 c v y q,
    actualNormalCompactSeedRawEndpoint_readback x d n S hn D7 P g D5 c' v' y' q'] at e
  exact e

/-- The exact original glued CP030 endpoint is globally injective on a
possibly smaller positive physical squared-radius tube, as a map on
the original dependent normal total space. Actual chosen patches and
their authentic inverse-coordinate readbacks remain available. -/
theorem actualNormalFinitePhysicalEndpoint_injective :
    ∃ (centers : Finset Sigma)
      (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
      (r δ : ℝ) (pick : Sigma → Sigma)
      (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X),
      0 < δ ∧ δ ≤ r ∧
      (∀ y : Sigma, pick y ∈ centers ∧ y ∈ (patch (pick y)).val.innerOpen) ∧
      (∀ (y : Sigma) (q : physicalNormalFiber x d n S y),
        endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 (pick y) (patch (pick y)) y q) ∧
      (∀ y : Sigma, endpoint y 0 = y.val) ∧
      (∀ c ∈ centers, ∀ y ∈ closure (patch c).val.innerOpen, ∀ q : physicalNormalFiber x d n S y,
        actualNormalPhysicalSq x d n S hn D7 P g D5 y q < r →
          let v := patch c
          let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
          let H := v.val.inverseChart
          endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q ∧
            z ∈ H.source ∧ H z ∈ H.target ∧ H.symm (H z) = z) ∧
      Set.InjOn (fun p : _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y) => endpoint p.1 p.2)
        {p | actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ} := by
  classical
  obtain ⟨centers,patch,r,pick,E,hr,hpick,hE,hzero,hlocal⟩ :=
    actualNormalFinitePhysicalEndpointGlue x d n S hn D7 P g D5
  let D := actualNormalPhysicalNearPairs x d n S hn D7 P g D5 centers patch
  have hdiag : ∀ y : Sigma, (y,y) ∈ D := by
    intro y
    have hp := hpick y
    change (y,y) ∈ ⋃ c ∈ centers, ((patch c).val.innerOpen ×ˢ (patch c).val.innerOpen)
    exact mem_iUnion.mpr ⟨pick y,mem_iUnion.mpr ⟨hp.1,⟨hp.2,hp.2⟩⟩⟩
  choose B hB hfar using (fun p : Sigma × Sigma =>
    actualNormalCompactSeedsPhysicalFarSeparation x d n S hn D7 P g D5 centers patch hdiag p.1 p.2)
  let T := centers.product centers
  have bound : ∃ a : ℝ, 0 < a ∧ ∀ p ∈ T, a ≤ B p := by
    by_cases h : T.Nonempty
    · obtain ⟨p,_,hmin⟩ := T.exists_min_image B h
      exact ⟨B p,hB p,hmin⟩
    · exact ⟨1,zero_lt_one,fun p hp => False.elim (h ⟨p,hp⟩)⟩
  obtain ⟨a,ha,hbound⟩ := bound
  let δ := min r a
  have leR : δ ≤ r := min_le_left _ _
  refine ⟨centers,patch,r,δ,pick,E,lt_min hr ha,leR,hpick,hE,hzero,hlocal,?_⟩
  rintro ⟨y,q⟩ hy ⟨y',q'⟩ hy' he
  change actualNormalPhysicalSq x d n S hn D7 P g D5 y q < δ at hy
  change actualNormalPhysicalSq x d n S hn D7 P g D5 y' q' < δ at hy'
  change E y q = E y' q' at he
  by_cases hh : (y,y') ∈ D
  · have hnear : (y,y') ∈ ⋃ c ∈ centers, ((patch c).val.innerOpen ×ˢ (patch c).val.innerOpen) := hh
    obtain ⟨c,hc'⟩ := mem_iUnion.mp hnear
    obtain ⟨hc,hW⟩ := mem_iUnion.mp hc'
    have hcl : y ∈ closure (patch c).val.innerOpen := subset_closure hW.1
    have hcl' : y' ∈ closure (patch c).val.innerOpen := subset_closure hW.2
    have h1 := hlocal c hc y hcl q (hy.trans_le leR)
    have h2 := hlocal c hc y' hcl' q' (hy'.trans_le leR)
    exact actualNormalCompactSeedEndpoint_injective x d n S hn D7 P g D5 c (patch c) y y' hcl hcl'
      q q' h1.2.1 h2.2.1 (h1.1.symm.trans (he.trans h2.1))
  · let c := pick y
    let c' := pick y'
    have hc : c ∈ centers ∧ y ∈ (patch c).val.innerOpen := hpick y
    have hc' : c' ∈ centers ∧ y' ∈ (patch c').val.innerOpen := hpick y'
    have hpair : (c,c') ∈ T := Finset.mem_product.mpr ⟨hc.1,hc'.1⟩
    have hb : δ ≤ B (c,c') := (min_le_right _ _).trans (hbound (c,c') hpair)
    have no := hfar (c,c') y (subset_closure hc.2) y' (subset_closure hc'.2) hh q q'
      (hy.trans_le hb) (hy'.trans_le hb)
    exact False.elim (no ((hE y q).symm.trans (he.trans (hE y' q'))))

#print axioms actualNormalCompactRawFarSeparation
#print axioms actualNormalCompactSeedsPhysicalFarSeparation
#print axioms actualNormalFinitePhysicalEndpoint_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
