import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.NE01FiniteSmoothInverseCharts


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
local instance cp035OpenImageAtlas1 : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance cp035OpenImageAtlas2 : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance cp035OpenImageAtlas3 : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


open P019NormalBundle P019NormalReceivers
local notation "Sigma" => OriginalSigma x d S.completion
local notation "X" => ActualTwoCapAttachment x d S.completion

local instance cp035OpenImageAtlas4 : IsManifold I4 ∞ X := by
  let m (C : ChartedSpace V4 X) : Prop :=
    @IsManifold ℝ _ V4 _ _ V4 _ (𝓘(ℝ, V4)) ∞ X
      (Geometry.GP02.quotientTopology x d S.completion) C
  have hh : m ((actualGP02 x d n S).ordinaryCharts) :=
    (actualGP02 x d n S).ordinaryManifold
  have he := congrArg m (P019AdoptedExact.atlas_eq x d n S)
  exact Eq.mp he hh

local instance cp035OpenImageAtlas5 : CompactSpace X := (actualGP02 x d n S).compact
local instance cp035OpenImageAtlas6 : T2Space X := (actualGP02 x d n S).hausdorff

variable (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
variable (D5 : GG05Data x d n S hn g D7.charts.beta)
















open GC03 GC04 Filter
open scoped Topology

private theorem cp035_surfaceSource
    (i : (positiveFrameCover x d n S hn D7 P).Index) (y : Sigma)
    (hi : y ∈ (positiveFrameCover x d n S hn D7 P).source i) :
    y ∈ (extChartAt (M := Sigma) I2 (i.1 : Sigma)).source := by
  let aσ : Sigma := i.1
  have hc : y ∈ (chartAt V2 aσ).source :=
    ((actualFrameCover x d n S hn D7 P).signedSource_subset
      (actualNormalForm x d n S hn D7 P) i.1 i.2 hi).1.1
  change y ∈ (extChartAt (M := Sigma) I2 aσ).source
  exact Eq.mpr (congrArg (fun U : Set Sigma => y ∈ U) (extChartAt_source I2 aσ)) hc

private theorem cp035_open_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) (inv : B → A) (D : Set A) (T : Set B)
    (hD : IsOpen D) (hT : IsOpen T)
    (hm : ∀ a ∈ D, f a ∈ T) (hl : ∀ a ∈ D, inv (f a) = a)
    (hr : ∀ b ∈ T, f (inv b) = b) (hc : ContinuousOn inv T) :
    IsOpen (f '' D) := by
  have he : f '' D = T ∩ inv ⁻¹' D := by
    ext b
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨hm a ha,?_⟩
      change inv (f a) ∈ D
      rwa [hl a ha]
    · rintro ⟨hb,ha⟩
      exact ⟨inv b,ha,hr b hb⟩
  rw [he,isOpen_iff_mem_nhds]
  rintro b ⟨hb,ha⟩
  exact Filter.inter_mem (hT.mem_nhds hb)
    (((hc b hb).continuousAt (hT.mem_nhds hb)).eventually (hD.mem_nhds ha))

/-- Decode coordinates via the exact original surface chart and the
original physical normal quotient's chosen frame, not an ambient surrogate. -/
def actualNormalCompactSeedDecode (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) (z : V2 × V2) :
    _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y) :=
  let i := v.val.frameIndex
  let y := (extChartAt (M := Sigma) I2 (i.1 : Sigma)).symm z.1
  ⟨y,((positiveFrameCover x d n S hn D7 P).frame i y).symm z.2⟩

/-- Raw coordinates of the genuine selected inverse, in the literal
original ambient chart and with exactly the retained H inverse. -/
def actualNormalCompactSeedInverseCoordinate (c : Sigma)
    (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c) (u : X) : V2 × V2 :=
  v.val.inverseChart.symm
    (actualNormalExpChartEncoding.symm ((extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)) u))

/-- One genuine coordinate patch image of the physical gate is open in
the original X. The explicit retained inverse lands in the correct
physical fibre over the original decoded base and retains its C∞ law. -/
theorem actualNormalCompactSeedEndpointImage_open_inverse
    (c : Sigma) (v : ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
    (δ : ℝ) (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X)
    (hlocal : ∀ y ∈ closure v.val.innerOpen, ∀ q : physicalNormalFiber x d n S y,
      actualNormalPhysicalSq x d n S hn D7 P g D5 y q < δ →
      endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 c v y q ∧
      actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q ∈ v.val.inverseChart.source ∧
      ContDiffAt ℝ ∞ (⇑v.val.inverseChart.symm)
        (v.val.inverseChart (actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v y q))) :
    let T := _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y)
    let F : T → X := fun p => endpoint p.1 p.2
    let L : Set T := {p | p.1 ∈ v.val.innerOpen ∧ actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ}
    let β := extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)
    IsOpen (F '' L) ∧ ∀ u ∈ F '' L,
      let b := actualNormalCompactSeedDecode x d n S hn D7 P g D5 c v
        (actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v u)
      u ∈ β.source ∧ b ∈ L ∧ F b = u ∧
        ContDiffAt ℝ ∞ (⇑v.val.inverseChart.symm) (actualNormalExpChartEncoding.symm (β u)) := by
  dsimp only
  let C := positiveFrameCover x d n S hn D7 P
  let i := v.val.frameIndex
  let aσ : Sigma := i.1
  let a : X := i.1.val
  let α := extChartAt (M := Sigma) I2 aσ
  let β := extChartAt (M := X) I4 a
  let H := v.val.inverseChart
  let e := actualNormalExpChartEncoding
  let W := v.val.innerOpen
  let T := _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y)
  let F : T → X := fun p => endpoint p.1 p.2
  let L : Set T := {p | p.1 ∈ W ∧ actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ}
  let decode := actualNormalCompactSeedDecode x d n S hn D7 P g D5 c v
  let coord := actualNormalCompactSeedCoordinate x d n S hn D7 P g D5 c v
  let D : Set (V2 × V2) := {z | z.1 ∈ α.target ∧ decode z ∈ L}
  let U := H '' D
  let V := e '' U
  let J := β.symm '' V
  have hW : IsOpen W := v.property.1
  have hα : IsOpen α.target := isOpen_extChartAt_target (I := I2) (M := Sigma) aσ
  have hβ : IsOpen β.source := by
    change IsOpen (extChartAt (M := X) I4 a).source
    rw [extChartAt_source]
    exact (chartAt V4 a).open_source
  have hC : IsOpen (C.source i ×ˢ (univ : Set V2)) := (C.source_open i).prod isOpen_univ
  let B : Sigma × V2 → ℝ :=
    fun p => actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 ((C.frame i p.1).symm p.2)
  have hB : ContinuousOn B (C.source i ×ˢ (univ : Set V2)) :=
    actualNormalPhysicalSq_positiveChart_continuousOn x d n S hn D7 P g D5 i
  have hD : IsOpen D := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzα : z.1 ∈ α.target := hz.1
    have hzy : α.symm z.1 ∈ W := hz.2.1
    have hzC : (α.symm z.1,z.2) ∈ C.source i ×ˢ (univ : Set V2) :=
      ⟨v.property.2.2.2.1 (subset_closure hzy),mem_univ _⟩
    let t : V2 × V2 → Sigma × V2 := fun p => (α.symm p.1,p.2)
    have ht₁ : ContinuousAt (fun p : V2 × V2 => α.symm p.1) z :=
      ContinuousAt.comp (f := Prod.fst) (g := ⇑α.symm)
        (continuousAt_extChartAt_symm'' hzα) continuousAt_fst
    have ht : ContinuousAt t z := ht₁.prodMk continuousAt_snd
    have hBt : ContinuousAt (fun p => B (t p)) z :=
      ContinuousAt.comp (f := t) (g := B) ((hB _ hzC).continuousAt (hC.mem_nhds hzC)) ht
    have hzB : B (t z) < δ := hz.2.2
    exact Filter.inter_mem (continuousAt_fst.eventually (hα.mem_nhds hzα))
      (Filter.inter_mem (ht₁.eventually (hW.mem_nhds hzy))
        (hBt.eventually (isOpen_Iio.mem_nhds hzB)))
  have hcoord : ∀ z ∈ D, coord (decode z).1 (decode z).2 = z := by
    intro z hz
    change (α (α.symm z.1), (C.frame i (α.symm z.1)) ((C.frame i (α.symm z.1)).symm z.2)) = z
    exact Prod.ext (α.right_inv hz.1) ((C.frame i (α.symm z.1)).apply_symm_apply z.2)
  have hdecode : ∀ p ∈ L, decode (coord p.1 p.2) = p := by
    rintro ⟨y,q⟩ hp
    have hy : y ∈ W := hp.1
    have hs := cp035_surfaceSource x d n S hn D7 P i y (v.property.2.2.2.1 (subset_closure hy))
    have hbase : α.symm (α y) = y := α.left_inv hs
    change (⟨α.symm (α y), ((C.frame i (α.symm (α y))).symm (C.frame i y q))⟩ : T) = ⟨y,q⟩
    exact (congrArg (fun y' : Sigma => (⟨y', (C.frame i y').symm (C.frame i y q)⟩ : T)) hbase).trans
      (congrArg (_root_.Sigma.mk y) ((C.frame i y).symm_apply_apply q))
  have hcoordmem : ∀ p ∈ L, coord p.1 p.2 ∈ D := by
    intro p hp
    have hs := cp035_surfaceSource x d n S hn D7 P i p.1 (v.property.2.2.2.1 (subset_closure hp.1))
    exact ⟨α.map_source hs, (hdecode p hp).symm ▸ hp⟩
  have hLs : ∀ p ∈ L, F p = β.symm (e (H (coord p.1 p.2))) ∧
      coord p.1 p.2 ∈ H.source ∧ ContDiffAt ℝ ∞ (⇑H.symm) (H (coord p.1 p.2)) := by
    intro p hp
    exact hlocal p.1 (subset_closure hp.1) p.2 hp.2
  have hDs : ∀ z ∈ D, z ∈ H.source := by
    intro z hz
    have h := (hLs (decode z) hz.2).2.1
    rw [hcoord z hz] at h
    exact h
  have hVβ : ∀ b ∈ V, b ∈ β.target := by
    rintro b ⟨u,hu,rfl⟩
    rcases hu with ⟨z,hz,rfl⟩
    obtain ⟨_,he⟩ := v.property.2.2.2.2.2
    exact he.2.2.2.2.2.2.2.1 (H.map_source (hDs z hz))
  have hU : IsOpen U := cp035_open_image (⇑H) (⇑H.symm) D H.target hD H.symm.open_source
    (fun z hz => H.map_source (hDs z hz)) (fun z hz => H.left_inv (hDs z hz))
    (fun u hu => H.right_inv hu) H.symm.continuousOn_toFun
  have hV : IsOpen V := cp035_open_image (⇑e) (⇑e.symm) U univ hU isOpen_univ
    (fun _ _ => mem_univ _) (fun z _ => e.symm_apply_apply z)
    (fun u _ => e.apply_symm_apply u) e.symm.continuous.continuousOn
  have hβC : ContinuousOn (⇑β) β.source :=
    fun u hu => (continuousAt_extChartAt' hu).continuousWithinAt
  have hJ : IsOpen J := cp035_open_image (⇑β.symm) (⇑β) V β.source hV hβ
    (fun b hb => β.symm.map_source (hVβ b hb)) (fun b hb => β.right_inv (hVβ b hb))
    (fun u hu => β.left_inv hu) hβC
  have hEq : F '' L = J := by
    ext u
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e (H (coord p.1 p.2)),⟨H (coord p.1 p.2),⟨coord p.1 p.2,hcoordmem p hp,rfl⟩,rfl⟩,
        (hLs p hp).1.symm⟩
    · rintro ⟨b,⟨t,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      have h := (hLs (decode z) hz.2).1
      rw [hcoord z hz] at h
      exact ⟨decode z,hz.2,h⟩
  change IsOpen (F '' L) ∧ ∀ u ∈ F '' L, _
  refine ⟨hEq.symm ▸ hJ,?_⟩
  intro u hu
  have huJ : u ∈ J := hEq ▸ hu
  rcases huJ with ⟨b,⟨t,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  have hmem : e (H z) ∈ V := ⟨H z,⟨z,hz,rfl⟩,rfl⟩
  have hβT := hVβ _ hmem
  have hr : e.symm (β (β.symm (e (H z)))) = H z :=
    (congrArg (fun t : V4 => e.symm t) (β.right_inv hβT)).trans (e.symm_apply_apply _)
  have hraw : actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v (β.symm (e (H z))) = z := by
    change H.symm (e.symm (β (β.symm (e (H z))))) = z
    exact (congrArg (fun t : Coord 4 => H.symm t) hr).trans (H.left_inv (hDs z hz))
  have hoff := hLs (decode z) hz.2
  rw [hcoord z hz] at hoff
  change β.symm (e (H z)) ∈ β.source ∧
    decode (actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v (β.symm (e (H z)))) ∈ L ∧
    F (decode (actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v (β.symm (e (H z))))) =
      β.symm (e (H z)) ∧ ContDiffAt ℝ ∞ (⇑H.symm) (e.symm (β (β.symm (e (H z)))))
  rw [hraw,hr]
  exact ⟨β.symm.map_source hβT,hz.2,hoff.1,hoff.2.2⟩

/-- One exact original open tubular image and a genuine inverse on it.
On each of the retained original open patches that inverse has a
literal alias in terms of the same original smooth local H inverse.
No bundle topology or orientation is assumed, and no new endpoint is chosen. -/
theorem actualNormalFinitePhysicalEndpoint_openImageInverse :
    ∃ (centers : Finset Sigma)
      (patch : ∀ c : Sigma, ActualNormalCompactInverseSeed x d n S hn D7 P g D5 c)
      (δ : ℝ) (pick : Sigma → Sigma)
      (endpoint : ∀ y : Sigma, physicalNormalFiber x d n S y → X),
      let T := _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y)
      let F : T → X := fun p => endpoint p.1 p.2
      let D : Set T := {p | actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ}
      let Q := F '' D
      let L : Sigma → Set T := fun c => {p | p.1 ∈ (patch c).val.innerOpen ∧ p ∈ D}
      0 < δ ∧
      (∀ y : Sigma, pick y ∈ centers ∧ y ∈ (patch (pick y)).val.innerOpen) ∧
      (∀ (y : Sigma) (q : physicalNormalFiber x d n S y),
        endpoint y q = actualNormalCompactSeedEndpoint x d n S hn D7 P g D5 (pick y) (patch (pick y)) y q) ∧
      (∀ y : Sigma, endpoint y 0 = y.val) ∧ Set.InjOn F D ∧ IsOpen Q ∧
      ∃ inv : Q → T,
        (∀ u : Q, inv u ∈ D ∧ F (inv u) = u.val) ∧
        (∀ p (hp : p ∈ D), inv ⟨F p,⟨p,hp,rfl⟩⟩ = p) ∧
        ∀ c ∈ centers, IsOpen (F '' L c) ∧
          ∀ (u : Q), u.val ∈ F '' L c →
            let v := patch c
            let β := extChartAt (M := X) I4 (v.val.frameIndex.1.val : X)
            u.val ∈ β.source ∧ inv u =
              actualNormalCompactSeedDecode x d n S hn D7 P g D5 c v
                (actualNormalCompactSeedInverseCoordinate x d n S hn D7 P g D5 c v u.val) ∧
            ContDiffAt ℝ ∞ (⇑v.val.inverseChart.symm) (actualNormalExpChartEncoding.symm (β u.val)) := by
  classical
  obtain ⟨centers,patch,δ,pick,E,hδ,hpick,hE,hzero,hinj,hlocal⟩ :=
    actualNormalFinitePhysicalEndpoint_smoothInverseCharts x d n S hn D7 P g D5
  let T := _root_.Sigma (fun y : Sigma => physicalNormalFiber x d n S y)
  let F : T → X := fun p => E p.1 p.2
  let D : Set T := {p | actualNormalPhysicalSq x d n S hn D7 P g D5 p.1 p.2 < δ}
  let Q := F '' D
  let L : Sigma → Set T := fun c => {p | p.1 ∈ (patch c).val.innerOpen ∧ p ∈ D}
  have hpatch := fun c (hc : c ∈ centers) =>
    actualNormalCompactSeedEndpointImage_open_inverse x d n S hn D7 P g D5 c (patch c) δ E
      (fun y hy q hq => let h := hlocal c hc y hy q hq; ⟨h.1,h.2.1,h.2.2.2.2.2.2⟩)
  have hunion : Q = ⋃ c ∈ centers, F '' L c := by
    ext u
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact mem_iUnion.2 ⟨pick p.1, mem_iUnion.2 ⟨(hpick p.1).1,
        ⟨p,⟨(hpick p.1).2,hp⟩,rfl⟩⟩⟩
    · intro hu
      rcases mem_iUnion.1 hu with ⟨c,hc⟩
      rcases mem_iUnion.1 hc with ⟨_,p,hp,he⟩
      exact ⟨p,hp.2,he⟩
  have hQ : IsOpen Q := by
    rw [hunion]
    exact isOpen_iUnion (fun c => isOpen_iUnion (fun hc => (hpatch c hc).1))
  have hpre : ∀ u : Q, ∃ p : T, p ∈ D ∧ F p = u.val := fun u => u.property
  let inv : Q → T := fun u => Classical.choose (hpre u)
  have hInv : ∀ u : Q, inv u ∈ D ∧ F (inv u) = u.val := fun u => Classical.choose_spec (hpre u)
  refine ⟨centers,patch,δ,pick,E,hδ,hpick,hE,hzero,hinj,hQ,inv,hInv,?_,?_⟩
  · intro p hp
    exact hinj (hInv _).1 hp (hInv _).2
  · intro c hc
    have h := hpatch c hc
    refine ⟨h.1,?_⟩
    intro u hu
    obtain ⟨hs,hL,he,hsm⟩ := h.2 u.val hu
    exact ⟨hs,hinj (hInv u).1 hL.2 ((hInv u).2.trans he.symm),hsm⟩

#print axioms actualNormalCompactSeedEndpointImage_open_inverse
#print axioms actualNormalFinitePhysicalEndpoint_openImageInverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NE01
