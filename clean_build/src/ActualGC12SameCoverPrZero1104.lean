import OriginalGC12PrefixLength1104
import OriginalGC12CollarMetricProjection1104
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07SignedDomainCriterion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology Bundle
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC01 GC02 GC03 GC06 GC07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

section Ball
universe u
variable {E E' M B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace B] [ChartedSpace E' B] [IsManifold 𝓘(ℝ,E') ∞ B] [CompactSpace B] [T2Space B]
variable {m : ℕ}
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,E')
local notation "V" => Coord m

/-- Uses the very radius from IsNativeBallAt and the actual projected
PiecewiseLength witness to return a point to the same ball. -/
theorem originalSelectedBallPrZero1104
    (e : OrdinaryChart (M:=M) I m)
    (C : SignedProductCollarData (M:=M) (B:=B) I J)
    (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (hB : FibreTensor (M:=B) J)
    (pull : ∀ q ∈ C.toProduct.source,
      G q = genericSignedCollarProductPullback I J C.toProduct hB q)
    (R S : Set M) (oR : IsOpen R) (re : R ⊆ e.chart.source)
    (rΦ : R ⊆ C.toProduct.source) (st : MapsTo (prZero1102 C.toProduct) R R)
    (p : M) (pR : p ∈ R) (fixp : prZero1102 C.toProduct p = p)
    (ball : IsNativeBallAt I G e p S) (sR : S ⊆ R) :
    MapsTo (prZero1102 C.toProduct) S S := by
  obtain ⟨_D0,_B0,r,_w,_hr,_hw,_strong,fit,read⟩ := ball
  let c := e.chart
  let Φ := C.toProduct
  let O := c.target
  let K := c '' R
  let g := nativeChartMatrix I G c
  let Q := originalCoordinatePrZero1104 c Φ
  let z₀ := c p
  obtain ⟨_oK,kO,qm,qs,hsq⟩ := originalCollarCoordinateMetric1104 e C G hB pull R oR re rΦ st
  have sq (z : V) (hz : z ∈ K) (v : V) :
      metricSquare g (Q z) (fderiv ℝ Q z v) ≤ metricSquare g z v := by
    have h : metricSquare g (Q z) (fderiv ℝ Q z v) +
        (fderiv ℝ (originalCoordinateHeight1104 c Φ) z v)^2 = metricSquare g z v := hsq z hz v
    linarith [sq_nonneg (fderiv ℝ (originalCoordinateHeight1104 c Φ) z v)]
  have gu (z : V) (hz : z ∈ O) (i j : Fin m) : ContinuousAt (fun w => g w i j) z :=
    (native_matrix_smooth I G sm c e.inverse z hz i j).continuousAt
  have intoK : pathBall g O z₀ r ⊆ K := by
    intro z hz
    have ins : c.symm z ∈ S := by
      rw [read]
      exact ⟨z,hz,rfl⟩
    exact ⟨c.symm z,sR ins,c.right_inv (fit hz)⟩
  have fixz : Q z₀ = z₀ := by
    change c (prZero1102 Φ (c.symm (c p))) = c p
    rw [c.left_inv (re pR),fixp]
  intro x hx
  have xs : x ∈ c.source := re (sR hx)
  have ux : c x ∈ pathBall g O z₀ r := by
    have hx' := hx
    rw [read] at hx'
    obtain ⟨z,hz,hx0⟩ := hx'
    rw [←hx0,c.right_inv (fit hz)]
    exact hz
  obtain ⟨ℓ,small,witness⟩ := ux
  have all := originalVisitedFits1104 (u:=c x) gu small intoK
  obtain ⟨ℓ',len,proj⟩ := originalProjectedPiecewise1104 gu Q
    (fun _ h => kO (qm h)) qs sq witness all
  have hq : Q (c x) ∈ pathBall g O z₀ r := ⟨ℓ',len.trans_lt small,fixz ▸ proj⟩
  rw [read]
  refine ⟨Q (c x),hq,?_⟩
  change c.symm (c (prZero1102 Φ (c.symm (c x)))) = prZero1102 Φ x
  rw [c.left_inv xs,c.left_inv (re (st (sR hx)))]

end Ball

section SameFields
universe u
variable {E M B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace B]
local notation "I" => 𝓘(ℝ,E)

def SameChosenCoverWithPrZero1104 {m : ℕ} (G : FibreTensor (M:=M) I)
    (F : Set M) (e : F → OrdinaryChart (M:=M) I m) (L : F → Set M)
    (U : Set M) (Φ : OpenPartialHomeomorph M (B×ℝ)) : Prop :=
  ∃ (S : F → Set M) (a : Finset F),
    (∀ p, IsNativeBallAt I G (e p) p.val (S p) ∧ IsOpen (S p) ∧ p.val ∈ S p ∧ closure (S p) ⊆ L p) ∧
    F ⊆ ⋃ p ∈ a,S p ∧
    (∀ J : Set F, J.Nonempty → GeodesicBallLaws (m:=m) I G (⋂ p ∈ J,S p)) ∧
    ∃ P : GC10Data F (↥a) (fun i => S i.val) (ContMDiff I 𝓘(ℝ,ℝ) ∞),
      (∀ i : P.labels, tsupport (P.weight i.val) ⊆ S (P.index i).val) ∧
      (∀ y ∈ F, ∑ p ∈ P.labels, P.weight p y = 1) ∧
      ∀ (p : F), p ∈ a → p.val ∉ U → MapsTo (prZero1102 Φ) (S p) (S p)

end SameFields

section Actual
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem capProjectionAtlasClasses1104 {x : TargetSpectralPoint}
    {d : SourceWorkingDisk x} {n : ℕ} {hn : 0<n}
    (W : GC01Data x d n hn) :
    (letI := W.atlas; IsManifold DoubleModel ∞ (ActualAuxiliaryDouble x d n hn)) ∧
    CompactSpace (ActualAuxiliaryDouble x d n hn) ∧ T2Space (ActualAuxiliaryDouble x d n hn) := by
  have H := W.certificate
  unfold ActualDoubleCertificate at H
  dsimp only at H
  obtain ⟨_,_,_,_,_,_,_,_,_,hA,_,hK,hT,_⟩ := H
  exact ⟨hA,hK,hT⟩

universe u
theorem actualCapSameCoverPrZero1104
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (capProjectionAtlasClasses1104 W).1
    letI := (capProjectionAtlasClasses1104 W).2.1
    letI := (capProjectionAtlasClasses1104 W).2.2
    letI := actualBoundaryChartedSpace x d n hn
    letI := actualBoundary_smoothAtlas x d n hn
    letI := SourceCapFilledCompact.capFilled_compactSpace x d n hn
    letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
    letI : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
    ∃ (C : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
      (γ : CapFilledCarrier x d n × ℝ → CapFilledCarrier x d n)
      (hdim : Module.finrank ℝ DoubleCoordinates = 2 ∨ Module.finrank ℝ DoubleCoordinates = 4),
      let D := buildGC02 DoubleModel BoundaryModel hdim (some C) gphysical
      ∃ (C' : SignedProductCollarData (M:=M) (B:=B) DoubleModel BoundaryModel)
        (hB : FibreTensor (M:=B) BoundaryModel),
        (∀ b : B, γ (b.val,0) = b.val) ∧ C'.radius = C.radius / 2 ∧
        C'.toProduct.target = (univ : Set B) ×ˢ Ioo (-C'.radius) C'.radius ∧
        (∀ (b : B) (side : Bool) (t : ℝ), t ∈ Ico 0 C'.radius →
          C'.toProduct (inclusion B side (γ (b.val,t))) = (b,signedNormal side t)) ∧
        (∀ z ∈ C'.toProduct.target, C'.toProduct.symm z =
          inclusion B (if 0 ≤ z.2 then true else false) (γ (z.1.val,|z.2|))) ∧
        (∀ q ∈ C'.toProduct.source,
          D.metric q = genericSignedCollarProductPullback DoubleModel BoundaryModel C'.toProduct hB q) ∧
        D.retainedPhysical = gphysical ∧
        let F := range (inclusion B true)
        let U := range (actualInteriorInclusion x d n hn)
        ∃ (L₄ : DoubleCoordinates ≃L[ℝ] Coord 4) (L : F → Set M),
          (∀ p : F, IsOpen (L p) ∧ p.val ∈ L p ∧
            L p ⊆ (ordinaryManifoldChart L₄ p.val).chart.source ∧
            (p.val ∈ U → L p ⊆ U) ∧
            (p.val ∉ U → L p ⊆ C'.toProduct.source ∩
              (fun y => (C'.toProduct y).1) ⁻¹' (chartAt BoundaryCoordinates (C'.toProduct p.val).1).source ∧
              MapsTo (prZero1102 C'.toProduct) (L p) (L p))) ∧
          SameChosenCoverWithPrZero1104 D.metric F (fun p => ordinaryManifoldChart L₄ p.val) L U C'.toProduct := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := W.atlas
  let := (capProjectionAtlasClasses1104 W).1
  let := (capProjectionAtlasClasses1104 W).2.1
  let := (capProjectionAtlasClasses1104 W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,selected⟩ :=
    actualCapSameCoverGC10_1102 x d n hn gphysical
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F : Set M := range (inclusion B true)
  let U : Set M := range (actualInteriorInclusion x d n hn)
  let Φ := C'.toProduct
  obtain ⟨S,a,balls,cover,inter,P,sub,unity⟩ := selected
  have ueq : U = inclusion B true '' Bᶜ := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,fun h => h p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,Classical.not_not.mp hp⟩,rfl⟩
  refine ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,?_⟩
  refine ⟨S,a,balls,cover,inter,P,sub,unity,?_⟩
  intro p _ hp
  obtain ⟨oR,pR,re,_interior,boundary⟩ := win p
  obtain ⟨slab,st⟩ := boundary hp
  have rΦ : L p ⊆ Φ.source := fun _ h => (slab h).1
  have signed := signed_domain_criterion B C'.radius γ Φ tar hzero read inv p.val (rΦ pR)
  have nonneg : 0 ≤ (Φ p.val).2 := signed.1.mp p.property
  have notpos : ¬ 0 < (Φ p.val).2 := by
    intro pos
    apply hp
    change p.val ∈ U
    rw [ueq]
    exact signed.2.mpr pos
  have t0 : (Φ p.val).2 = 0 := le_antisymm (le_of_not_gt notpos) nonneg
  have fixed : prZero1102 Φ p.val = p.val := by
    unfold prZero1102
    have eq : ((Φ p.val).1,(0:ℝ)) = Φ p.val := Prod.ext rfl t0.symm
    rw [eq,Φ.left_inv (rΦ pR)]
  exact originalSelectedBallPrZero1104 (ordinaryManifoldChart L₄ p.val) C' D.metric
    D.metric_smooth hB pull (L p) (S p) oR re rΦ st p.val pR fixed
    (balls p).1 (subset_closure.trans (balls p).2.2.2)

#print axioms originalSelectedBallPrZero1104
#print axioms actualCapSameCoverPrZero1104
end Actual
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open Lean Lean.Elab.Command in
elab "#gc12_exact_projection_owners" : command => do
  let env ← getEnv
  for (decl,owner) in #[
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12.actualCapSameCoverGC10_1102,
      `Joint1102GC12SameCoverGC10),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12.originalProjectedPiecewise1104,
      `OriginalGC12PrefixLength1104),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12.originalCollarCoordinateMetric1104,
      `OriginalGC12CollarMetricProjection1104),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC10Data.ofOrdinary,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06.PiecewiseLength,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ActualRadialCurve),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06.Visits,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06LeavingCost),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06.pathBall,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06ShellCost),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06.metricSquare,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06FromUniformLog),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.nativeChartMatrix,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalMetricChartTransition),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02.genericSignedCollarProductPullback_apply,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC02GenericSignedCollarPullback)
  ] do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing pinned declaration {decl}"
    let src := env.header.modules[idx.toNat]!.module
    unless src == owner do throwError "Unexpected original owner for {decl}: {src}"
    logInfo m!"EXACT_GC12_PROJECTION_OWNER {decl} {owner}"

#gc12_exact_projection_owners
