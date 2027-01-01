import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01NondegenerateSmoothGate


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
local instance cp034InverseAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp034InverseAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp034InverseAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp034InverseAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp034InverseAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp034InverseAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

private theorem cp034_source
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    y ∈ (extChartAt (M := Sigma) I2 (i.1 : Sigma)).source := by
  let aσ : Sigma := i.1
  have hc : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi).1.1
  change y ∈ (extChartAt (M := Sigma) I2 aσ).source
  exact Eq.mpr (congrArg (fun U : Set Sigma => y ∈ U) (extChartAt_source I2 aσ)) hc

/-- Uniform physical shrink for the genuine old H: at every (including
nonzero) physical point covered by the bound, both forward H and the
same pre-existing H.symm are C∞ at their corresponding chart points. -/
theorem actualNormalCompactSeedPhysicalSmoothInverse
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) :
    ∃ b : ℝ, 0 < b ∧ ∀ y ∈ closure v.val.innerOpen,
      ∀ q : physicalNormalFiber x d n S y,
        actualNormalPhysicalSq x d n S hn D7 P g D5 y q < b →
          let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
          let H := v.val.inverseChart
          z ∈ H.source ∧ H z ∈ H.target ∧ H.symm (H z) = z ∧
          ContDiffAt ℝ ∞ (⇑H) z ∧ (fderiv ℝ (⇑H) z).IsInvertible ∧
          ContDiffAt ℝ ∞ (⇑H.symm) (H z) := by
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let α := extChartAt (M := Sigma) I2 (i.1 : Sigma)
  let H := v.val.inverseChart
  let Q := closure v.val.innerOpen
  obtain ⟨O,hO,hs,hzero,hF,hinv⟩ := actualNormalCompactSeedNondegenerateOpen x d n S hn D7 P g D5 c v
  let f : V2 × Sigma → V2 × V2 := fun p => (α p.2,p.1)
  let pred : V2 → Sigma → Prop := fun w y => (α y,w) ∈ O
  have near : ∀ y ∈ Q, ∀ᶠ p : V2 × Sigma in 𝓝 ((0 : V2),y), pred p.1 p.2 := by
    intro y hy
    have ha : ContinuousAt (fun y : Sigma => α y) y :=
      continuousAt_extChartAt' (cp034_source x d n S hn D7 P i y (v.property.2.2.2.1 hy))
    have hf : ContinuousAt f ((0 : V2),y) :=
      (ContinuousAt.comp (f := Prod.snd) (g := fun y : Sigma => α y) ha continuousAt_snd).prodMk
        continuousAt_fst
    exact hf.eventually (hO.mem_nhds (hzero y hy))
  have hQ : IsCompact Q := v.property.2.2.1
  have hAll : ∀ᶠ w : V2 in 𝓝 0, ∀ y ∈ Q, pred w y :=
    hQ.eventually_forall_of_forall_eventually near
  obtain ⟨ε,hε,hεO⟩ := Metric.mem_nhds_iff.mp hAll
  obtain ⟨m,hm,hraw⟩ := actualNormalCompactSeedPhysicalSmallToRaw x d n S hn D7 P g D5 c v
  refine ⟨m*ε^2,mul_pos hm (pow_pos hε 2),?_⟩
  intro y hy q hq
  let w := C.frame i y q
  let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
  have hw : ‖w‖ < ε := hraw ε hε y hy q hq
  have hwO : w ∈ Metric.ball (0 : V2) ε := by simpa only [Metric.mem_ball,dist_zero_right] using hw
  have hz : z ∈ O := hεO hwO y hy
  have hsrc : z ∈ H.source := hs hz
  have ht : H z ∈ H.target := H.map_source hsrc
  have e : H.symm (H z) = z := H.left_inv hsrc
  have hc : ContDiffAt ℝ ∞ (⇑H) z := (hF z hz).contDiffAt (hO.mem_nhds hz)
  have hI : (fderiv ℝ (⇑H) z).IsInvertible := hinv z hz
  have hInvCopy := hI
  obtain ⟨B,hB⟩ := hInvCopy
  have hd : HasFDerivAt (⇑H) B.toContinuousLinearMap (H.symm (H z)) := by
    rw [e,hB]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  have hi : ContDiffAt ℝ ∞ (⇑H) (H.symm (H z)) := e.symm ▸ hc
  have hcInv : ContDiffAt ℝ ∞ (⇑H.symm) (H z) := H.contDiffAt_symm ht hd hi
  exact ⟨hsrc,ht,e,hc,hI,hcInv⟩

/-- One common physical squared radius with exact existing CP032
global injectivity and the actual old local smooth inverse at
every applicable original chart coordinate over the compact closures.
This does not claim a bundle-topological global inverse theorem. -/
theorem actualNormalFinitePhysicalEndpoint_smoothInverseCharts :
    ∃ (centers : Finset Sigma)
      (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
      (δ : ℝ) (pick : Sigma → Sigma)
      (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X),
      0 < δ ∧
      (∀ y : Sigma, pick y ∈ centers ∧ y ∈ (patch (pick y)).val.innerOpen) ∧
      (∀ (y : Sigma) (q : physicalNormalFiber x d n S y),
        endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 (pick y) (patch (pick y)) y q) ∧
      (∀ y : Sigma, endpoint y 0 = y.val) ∧
      Set.InjOn (fun p : _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y) => endpoint p.1 p.2)
        {p | actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ} ∧
      ∀ c ∈ centers, ∀ y ∈ closure (patch c).val.innerOpen,
        ∀ q : physicalNormalFiber x d n S y,
          actualNormalPhysicalSq x d n S hn D7 P g D5 y q < δ →
            let v := patch c
            let z := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q
            let H := v.val.inverseChart
            endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q ∧
            z ∈ H.source ∧ H z ∈ H.target ∧ H.symm (H z) = z ∧
            ContDiffAt ℝ ∞ (⇑H) z ∧ (fderiv ℝ (⇑H) z).IsInvertible ∧
            ContDiffAt ℝ ∞ (⇑H.symm) (H z) := by
  classical
  obtain ⟨centers,patch,r,δ₀,pick,E,hδ₀,hδ₀r,hpick,hE,hzero,hlocal,hinj⟩ :=
    actualNormalFinitePhysicalEndpoint_injective x d n S hn D7 P g D5
  choose B hB hsm using (fun c : Sigma =>
    actualNormalCompactSeedPhysicalSmoothInverse x d n S hn D7 P g D5 c (patch c))
  obtain ⟨b,hb,hbound⟩ : ∃ b : ℝ, 0 < b ∧ ∀ c ∈ centers, b ≤ B c := by
    by_cases h : centers.Nonempty
    · obtain ⟨c,_,hmin⟩ := centers.exists_min_image B h
      exact ⟨B c,hB c,hmin⟩
    · exact ⟨1,zero_lt_one,fun c hc => False.elim (h ⟨c,hc⟩)⟩
  let δ := min δ₀ b
  have hsub : {p : _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y) |
    actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ} ⊆
      {p | actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ₀} :=
    by
      intro p hp
      change actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ at hp
      change actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ₀
      exact hp.trans_le (min_le_left _ _)
  refine ⟨centers,patch,δ,pick,E,lt_min hδ₀ hb,hpick,hE,hzero,hinj.mono hsub,?_⟩
  intro c hc y hy q hq
  have h₀ : actualNormalPhysicalSq x d n S hn D7 P g D5 y q < r :=
    hq.trans_le ((min_le_left _ _).trans hδ₀r)
  have h₁ : actualNormalPhysicalSq x d n S hn D7 P g D5 y q < B c :=
    hq.trans_le ((min_le_right _ _).trans (hbound c hc))
  exact ⟨(hlocal c hc y hy q h₀).1,hsm c y hy q h₁⟩

#print axioms actualNormalCompactSeedPhysicalSmoothInverse
#print axioms actualNormalFinitePhysicalEndpoint_smoothInverseCharts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
