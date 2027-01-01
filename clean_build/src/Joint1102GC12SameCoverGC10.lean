import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ExactCapZeroCollarMetric
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC11OriginalActualBoundaryPoint
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OrdinaryManifoldChart
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology Bundle
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC01 GC02 GC03 GC06 GC07 GC11
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

section Rectangles
variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]

def prZero1102 (Φ : OpenPartialHomeomorph M (B × ℝ)) (y : M) : M :=
  Φ.symm ((Φ y).1,0)

/-- A genuine open rectangle in the same collar, at the actual zero height,
not a stability claim for a geodesic ball. -/
theorem originalRectangle1102 (Φ : OpenPartialHomeomorph M (B × ℝ))
    (A : Set M) (oA : IsOpen A) (p : M) (hp : p ∈ Φ.source ∩ A)
    (b : B) (he : Φ p = (b,0)) :
    ∃ R : Set M, IsOpen R ∧ p ∈ R ∧ R ⊆ Φ.source ∩ A ∧ MapsTo (prZero1102 Φ) R R := by
  let T := Φ '' (Φ.source ∩ A)
  have oT : IsOpen T := Φ.isOpen_image_of_subset_source (Φ.open_source.inter oA) inter_subset_left
  have hT : (b,(0:ℝ)) ∈ T := ⟨p,hp,he⟩
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp (oT.mem_nhds hT)
  obtain ⟨U',hU'sub,oU',hb⟩ := mem_nhds_iff.mp hU
  obtain ⟨r,hr,hV'⟩ := Metric.mem_nhds_iff.mp hV
  let Z := U' ×ˢ Metric.ball (0:ℝ) r
  have sZT : Z ⊆ T := fun _ hz => sub ⟨hU'sub hz.1,hV' hz.2⟩
  have sZtarget : Z ⊆ Φ.target := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := sZT hz
    exact Φ.map_source hy.1
  let R := Φ.source ∩ Φ ⁻¹' Z
  have openR : IsOpen R :=
    Φ.continuousOn_toFun.isOpen_inter_preimage Φ.open_source (oU'.prod Metric.isOpen_ball)
  refine ⟨R,openR,⟨hp.1,?_⟩,?_,?_⟩
  · change Φ p ∈ Z
    rw [he]
    exact ⟨hb,Metric.mem_ball_self hr⟩
  · intro q hq
    obtain ⟨y,hy,eq⟩ := sZT hq.2
    exact Φ.injOn hy.1 hq.1 eq ▸ hy
  · intro q hq
    have hz : ((Φ q).1,(0:ℝ)) ∈ Z := ⟨hq.2.1,Metric.mem_ball_self hr⟩
    have hzt := sZtarget hz
    refine ⟨Φ.map_target hzt,?_⟩
    change Φ (Φ.symm ((Φ q).1,0)) ∈ Z
    rw [Φ.right_inv hzt]
    exact hz

end Rectangles

section Partition
universe u
variable {E M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "I" => 𝓘(ℝ,E)

def SameChosenCoverPartition1102 {m : ℕ} (G : FibreTensor (M:=M) I)
    (F : Set M) (e : F → OrdinaryChart (M:=M) I m) (L : F → Set M) : Prop :=
  ∃ (S : F → Set M) (a : Finset F),
    (∀ p, IsNativeBallAt I G (e p) p.val (S p) ∧ IsOpen (S p) ∧ p.val ∈ S p ∧ closure (S p) ⊆ L p) ∧
    F ⊆ ⋃ p ∈ a,S p ∧
    (∀ J : Set F, J.Nonempty → GeodesicBallLaws (m:=m) I G (⋂ p ∈ J,S p)) ∧
    ∃ P : GC10Data F (↥a) (fun i => S i.val) (ContMDiff I 𝓘(ℝ,ℝ) ∞),
      (∀ i : P.labels, tsupport (P.weight i.val) ⊆ S (P.index i).val) ∧
      (∀ y ∈ F, ∑ p ∈ P.labels, P.weight p y = 1)

/-- There is only one S,a selection. The accepted canonical ordinary GC10
constructor is applied literally to its subtype indexed open cover. -/
theorem sameChosenCoverPartition1102 {m : ℕ} (G : FibreTensor (M:=M) I)
    (sm : ChartSmoothTensorOn I G univ) (symm : ∀ q u v, G q u v = G q v u)
    (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (F : Set M) (hF : IsCompact F) (e : F → OrdinaryChart (M:=M) I m)
    (he : ∀ p, p.val ∈ (e p).chart.source)
    (L : F → Set M) (lo : ∀ p, IsOpen (L p)) (lp : ∀ p, p.val ∈ L p) :
    SameChosenCoverPartition1102 G F e L := by
  obtain ⟨S,a,balls,cover,inter⟩ := finite_global_native_cover I G sm symm pos F hF e he L lo lp
  let A : GC10Shared1082.OpenCover M F (↥a) :=
    ⟨fun i => S i.val,fun i => (balls i.val).2.1,by
      intro y hy
      obtain ⟨p,hp⟩ := mem_iUnion.mp (cover hy)
      obtain ⟨ha,hs⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨⟨p,ha⟩,hs⟩⟩
  obtain ⟨P⟩ := GC10Data.ofOrdinary (E:=E) A hF.isClosed
  exact ⟨S,a,balls,cover,inter,P,P.subordinate,P.unity⟩

end Partition

section ActualCap
open SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem capAtlasClasses1102 {x : TargetSpectralPoint}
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

/-- Exact original physical cap joint, not GC12Data or an ordinary relative
chain contraction. The selected S,a and its GC10 weights are in one witness. -/
theorem actualCapSameCoverGC10_1102
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (capAtlasClasses1102 W).1
    letI := (capAtlasClasses1102 W).2.1
    letI := (capAtlasClasses1102 W).2.2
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
          SameChosenCoverPartition1102 D.metric F (fun p => ordinaryManifoldChart L₄ p.val) L := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := W.atlas
  let := (capAtlasClasses1102 W).1
  let := (capAtlasClasses1102 W).2.1
  let := (capAtlasClasses1102 W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  classical
  obtain ⟨C,γ,hd,C',hB,hzero,rad,_src,tar,read,inv,_fin,pull,phys⟩ :=
    originalCap_exact_with_boundary_zero x d n hn (originalBoundaryAxisPoint x d n hn) gphysical
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F : Set M := range (inclusion B true)
  let U : Set M := range (actualInteriorInclusion x d n hn)
  let L₄ : DoubleCoordinates ≃L[ℝ] Coord 4 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [DoubleCoordinates,Coord,Module.finrank_prod])
  let e := fun p : F => ordinaryManifoldChart L₄ p.val
  let Φ := C'.toProduct
  let slab := fun p : F =>
    Φ.source ∩ (fun y => (Φ y).1) ⁻¹' (chartAt BoundaryCoordinates (Φ p.val).1).source
  have win (p : F) : ∃ R : Set M, IsOpen R ∧ p.val ∈ R ∧ R ⊆ (e p).chart.source ∧
      (p.val ∈ U → R ⊆ U) ∧
      (p.val ∉ U → R ⊆ slab p ∧ MapsTo (prZero1102 Φ) R R) := by
    have he : p.val ∈ (e p).chart.source := ordinaryManifoldChart_center L₄ p.val
    by_cases hp : p.val ∈ U
    · have oU : IsOpen U := actualInteriorInclusion_open_range x d n hn
      exact ⟨(e p).chart.source ∩ U,(e p).chart.open_source.inter oU,
        ⟨he,hp⟩,inter_subset_left,fun _ => inter_subset_right,fun h => (h hp).elim⟩
    · obtain ⟨z,eq⟩ := p.property
      have zb : z ∈ B := by
        intro nB
        exact hp ⟨⟨z,nB⟩,eq⟩
      let b : B := ⟨z,zb⟩
      have ht : (b,(0:ℝ)) ∈ Φ.target := by
        change (b,(0:ℝ)) ∈ C'.toProduct.target
        rw [tar]
        exact ⟨mem_univ _,by simpa using C'.radius_pos,C'.radius_pos⟩
      have ez : Φ.symm (b,0) = inclusion B true z :=
        by simpa only [Φ,le_refl,ite_true,abs_zero,hzero b] using inv (b,0) ht
      have ep : Φ.symm (b,0) = p.val := ez.trans eq
      have hs : p.val ∈ Φ.source := ep ▸ Φ.map_target ht
      have hz : Φ p.val = (b,0) := by rw [←ep]; exact Φ.right_inv ht
      have oSlab : IsOpen (slab p) :=
        Φ.continuousOn_toFun.fst.isOpen_inter_preimage Φ.open_source (chartAt BoundaryCoordinates _).open_source
      have pSlab : p.val ∈ slab p := ⟨hs,mem_chart_source BoundaryCoordinates (Φ p.val).1⟩
      obtain ⟨R,oR,mp,sub,stable⟩ :=
        originalRectangle1102 Φ ((e p).chart.source ∩ slab p)
          ((e p).chart.open_source.inter oSlab) p.val ⟨hs,he,pSlab⟩ b hz
      exact ⟨R,oR,mp,fun y hy => (sub hy).2.1,fun h => (hp h).elim,
        fun _ => ⟨fun y hy => (sub hy).2.2,stable⟩⟩
  choose L lo lp le lu ls using win
  have hF : IsCompact F := isCompact_range (inclusion_continuous B true)
  have matched := sameChosenCoverPartition1102 D.metric D.metric_smooth D.metric_symm D.metric_pos
    F hF e (fun p => ordinaryManifoldChart_center L₄ p.val) L lo lp
  exact ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,
    fun p => ⟨lo p,lp p,le p,lu p,ls p⟩,matched⟩

#print axioms originalRectangle1102
#print axioms sameChosenCoverPartition1102
#print axioms actualCapSameCoverGC10_1102

end ActualCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open Lean Lean.Elab.Command in
elab "#exact_gc12_first_joint_owners" : command => do
  let env ← getEnv
  for (decl,owner) in #[
    (`KnotHolonomy.FullContracts20261013.ASDSetup.Raw,
      `KnotHolonomy.FullContracts20261013.ASDSetup),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06Data,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06Data.strong_balls,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02.originalCap_exact_with_boundary_zero,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07ExactCapZeroCollarMetric),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.finite_global_native_cover,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07GlobalNativeCover),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.IsNativeBallAt,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeBallWitness),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.native_strong_ball_inneighborhood,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeStrongBallBasis),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC10Data.ofOrdinary,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10)
  ] do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing source declaration {decl}"
    let resolved := env.header.modules[idx.toNat]!.module
    unless resolved == owner do throwError "Wrong source module for {decl}: {resolved}"
    logInfo m!"GC12_EXACT_JOINT_OWNER {decl} {owner}"

#exact_gc12_first_joint_owners
