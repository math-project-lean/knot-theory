import OriginalGC12NormalConnector1106
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeGeodesicSignedHeight

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Manifold Topology Bundle
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
open GC01 GC02 GC03 GC04 GC05 GC06 GC07

section GeometricPair
universe u
variable {E M B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace B] [ChartedSpace (Coord 3) B] [IsManifold 𝓘(ℝ,Coord 3) ∞ B]
  [CompactSpace B] [T2Space B]
local notation "I" => 𝓘(ℝ,E)
local notation "Jb" => 𝓘(ℝ,Coord 3)

/-- A face-preserving, not face-pointwise-fixed, homotopy of the actual
clipped subset. The original radius and curve are exposed in the witness. -/
def OriginalBoundaryIntersectionH1106
    (G : FibreTensor (M:=M) I) (F U : Set M) (Φ : OpenPartialHomeomorph M (B×ℝ))
    (e : F → OrdinaryChart (M:=M) I 4) (S : F → Set M) (a : Finset F) : Prop :=
  ∀ J : Set F, J.Nonempty → J ⊆ (↑a : Set F) → (∀ p ∈ J, p.val ∉ U) →
    let V := ⋂ p ∈ J, S p
    let W := V ∩ F
    W.Nonempty →
    ∃ (x₀ : ↥W) (p₀ : F), p₀ ∈ J ∧
    ∃ b : ↥W, b.val = prZero1102 Φ x₀.val ∧ b.val ∈ F \ U ∧
      let E₀ := e p₀
      let O := E₀.chart.target
      let z₀ := E₀.chart p₀.val
      let g := nativeChartMatrix I G E₀.chart
      ∃ (D₀ : GC03Data g {z₀} O O) (B₀ : GC05Data D₀) (r w : ℝ),
        0 < r ∧ 0 < w ∧ StrongNormalBall B₀ O z₀ r w ∧
        pathBall g O z₀ r ⊆ O ∧ S p₀ = E₀.chart.symm '' pathBall g O z₀ r ∧
        ∃ H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W b),
          (∀ q : unitInterval × ↥W, (H q).val = originalNormalArc1106 I G E₀ B₀ q.2.val b.val q.1.val) ∧
          (∀ x : ↥W, NativeGeo (m:=4) I G (originalNormalArc1106 I G E₀ B₀ x.val b.val)) ∧
          (∀ q : unitInterval × ↥W, (Φ (H q).val).2 = (1-q.1.val)*(Φ q.2.val).2) ∧
          (∀ q : unitInterval × ↥W, q.2.val ∈ F \ U → (H q).val ∈ F \ U) ∧
          ∀ t : unitInterval, H (t,b) = b

/-- The existing geometry and signed carrier criterion supply only this
selected boundary intersection's ordinary continuous homotopy. -/
theorem originalBoundaryIntersectionH1106
    (G : FibreTensor (M:=M) I) (sm : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (C : SignedProductCollarData (M:=M) (B:=B) I Jb) (hB : FibreTensor (M:=B) Jb)
    (pull : ∀ q ∈ C.toProduct.source, G q = genericSignedCollarProductPullback I Jb C.toProduct hB q)
    (F U : Set M) (rule : ∀ y ∈ C.toProduct.source,
       (y ∈ F ↔ 0 ≤ (C.toProduct y).2) ∧ (y ∈ U ↔ 0 < (C.toProduct y).2))
    (e : F → OrdinaryChart (M:=M) I 4) (S : F → Set M) (a : Finset F)
    (balls : ∀ p, IsNativeBallAt I G (e p) p.val (S p))
    (slab : ∀ p, p.val ∉ U → ∀ y ∈ S p,
      y ∈ C.toProduct.source ∧ (C.toProduct y).1 ∈ (chartAt (Coord 3) (C.toProduct p.val).1).source)
    (inter : ∀ J : Set F, J.Nonempty → GeodesicBallLaws (m:=4) I G (⋂ p ∈ J, S p))
    (project : ∀ p, p ∈ a → p.val ∉ U → MapsTo (prZero1102 C.toProduct) (S p) (S p)) :
    OriginalBoundaryIntersectionH1106 G F U C.toProduct e S a := by
  intro J nonj finj onlyj
  dsimp only
  let V : Set M := ⋂ p ∈ J, S p
  let W : Set M := V ∩ F
  let Φ := C.toProduct
  intro nonw
  obtain ⟨x₀,hx₀⟩ := nonw
  obtain ⟨p₀,hp₀⟩ := nonj
  have xW : x₀ ∈ W := hx₀
  let b := prZero1102 Φ x₀
  have sameBall (y : M) (hy : y ∈ V) : y ∈ S p₀ := mem_iInter₂.mp hy p₀ hp₀
  have fits (y : M) (hy : y ∈ V) :
      y ∈ Φ.source ∧ (Φ y).1 ∈ (chartAt (Coord 3) (Φ p₀.val).1).source :=
    slab p₀ (onlyj p₀ hp₀) y (sameBall y hy)
  have bV : b ∈ V := mem_iInter₂.mpr fun p hp =>
    project p (finj hp) (onlyj p hp) (mem_iInter₂.mp xW.1 p hp)
  have btarget : ((Φ x₀).1,(0:ℝ)) ∈ Φ.target := by
    change ((Φ x₀).1,(0:ℝ)) ∈ C.toProduct.target
    rw [C.target_eq]
    change |(0:ℝ)| < C.radius
    simpa only [abs_zero] using C.radius_pos
  have bz : (Φ b).2 = 0 := congrArg Prod.snd (Φ.right_inv btarget)
  have dom (y : M) (hy : y ∈ V) : (y ∈ F ↔ 0 ≤ (Φ y).2) ∧ (y ∈ U ↔ 0 < (Φ y).2) :=
    rule y (fits y hy).1
  have bF : b ∈ F := (dom b bV).1.mpr (by simpa only [bz] using (le_refl (0:ℝ)))
  have bE : b ∈ F \ U := ⟨bF,fun hb => (not_lt_of_ge bz.le) ((dom b bV).2.mp hb)⟩
  let bW : ↥W := ⟨b,bV,bF⟩
  let E₀ := e p₀
  let c := E₀.chart
  let g := nativeChartMatrix I G c
  let O := c.target
  let z₀ := c p₀.val
  obtain ⟨D₀,B₀,r,w,hr,hw,nb,fit,read⟩ := balls p₀
  have src : ({z₀} : Set (Coord 4)) ⊆ O := singleton_subset_iff.mpr (fit nb.center)
  let A₀ := buildGC04 D₀ src c.open_target Subset.rfl
    (native_matrix_smooth I G sm c E₀.inverse)
    (fun q hq => (native_matrix_positive I G sym pos c E₀.inverse E₀.smooth q hq).det_pos.ne')
  have inc : V ⊆ c.symm '' pathBall g O z₀ r := by
    intro y hy
    change y ∈ E₀.chart.symm '' pathBall g O z₀ r
    rw [←read]
    exact sameBall y hy
  let arc := fun x : M => originalNormalArc1106 I G E₀ B₀ x b
  obtain ⟨family,diag,con⟩ :=
    fixedOriginalNormalFamily1106 I G E₀ sm sym pos A₀ B₀ nb fit V inc (inter J ⟨p₀,hp₀⟩) b bV
  have normal (x : M) (hx : x ∈ V) :
      arc x 0 = x ∧ arc x 1 = b ∧ NativeGeo (m:=4) I G (arc x) ∧
        MapsTo (arc x) (Icc 0 1) V := family x hx
  have height (x : M) (hx : x ∈ V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (Φ (arc x t)).2 = (1-t)*(Φ x).2 := by
    have n := normal x hx
    have q := native_geodesic_signed_height (m:=3) I C (Φ p₀.val).1 G sm sym pos hB pull
      (arc x) n.2.2.1 (fun s hs => fits _ (n.2.2.2 hs)) t ht
    change (Φ (arc x t)).2 = (1-t)*(Φ (arc x 0)).2 + t*(Φ (arc x 1)).2 at q
    rw [n.1,n.2.1,bz,mul_zero,add_zero] at q
    exact q
  have stay (x : M) (hx : x ∈ W) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      arc x t ∈ W := by
    have mv := (normal x hx.1).2.2.2 ht
    refine ⟨mv,(dom _ mv).1.mpr ?_⟩
    rw [height x hx.1 t ht]
    exact mul_nonneg (sub_nonneg.mpr ht.2) ((dom x hx.1).1.mp hx.2)
  have onFace (x : M) (hx : x ∈ W) (he : x ∈ F \ U) (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) : arc x t ∈ F \ U := by
    have hx0 : (Φ x).2 = 0 := le_antisymm (le_of_not_gt (fun hp => he.2 ((dom x hx.1).2.mpr hp)))
      ((dom x hx.1).1.mp hx.2)
    have hs := stay x hx t ht
    refine ⟨hs.2,?_⟩
    intro hu
    have p := (dom _ hs.1).2.mp hu
    rw [height x hx.1 t ht,hx0,mul_zero] at p
    exact (lt_irrefl (0:ℝ)) p
  let intoV : ↥W → ↥V := fun x => ⟨x.val,x.property.1⟩
  have contInto : Continuous intoV := continuous_subtype_val.subtype_mk _
  let intoProduct : unitInterval × ↥W → unitInterval × ↥V := fun q => (q.1,intoV q.2)
  have contProd : Continuous intoProduct :=
    continuous_fst.prodMk (contInto.comp continuous_snd)
  have contArc : Continuous (fun q : unitInterval × ↥W => arc q.2.val q.1.val) := by
    have cc : Continuous ((fun q : unitInterval × ↥V => arc q.2.val q.1.val) ∘ intoProduct) :=
      con.comp contProd
    exact cc
  let H : (ContinuousMap.id ↥W).Homotopy (ContinuousMap.const ↥W bW) :=
    { toFun := fun q => ⟨arc q.2.val q.1.val,stay q.2.val q.2.property q.1.val q.1.property⟩
      continuous_toFun := contArc.subtype_mk _
      map_zero_left := fun x => Subtype.ext (normal x.val x.property.1).1
      map_one_left := fun x => Subtype.ext (normal x.val x.property.1).2.1 }
  exact ⟨⟨x₀,xW⟩,p₀,hp₀,bW,rfl,bE,D₀,B₀,r,w,hr,hw,nb,fit,read,H,
    fun _ => rfl,fun x => (normal x.val x.property.1).2.2.1,
    fun q => height q.2.val q.2.property.1 q.1.val q.1.property,
    fun q hq => onFace q.2.val q.2.property hq q.1.val q.1.property,
    fun t => Subtype.ext (diag t.val t.property)⟩

end GeometricPair

section SameCover
universe u
variable {E M B : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace B]
local notation "I" => 𝓘(ℝ,E)

def SameChosenCoverWithGeometryH1106 (G : FibreTensor (M:=M) I)
    (F : Set M) (e : F → OrdinaryChart (M:=M) I 4) (L : F → Set M)
    (U : Set M) (Φ : OpenPartialHomeomorph M (B×ℝ)) : Prop :=
  ∃ (S : F → Set M) (a : Finset F),
    (∀ p, IsNativeBallAt I G (e p) p.val (S p) ∧ IsOpen (S p) ∧ p.val ∈ S p ∧ closure (S p) ⊆ L p) ∧
    F ⊆ ⋃ p ∈ a,S p ∧
    (∀ J : Set F, J.Nonempty → GeodesicBallLaws (m:=4) I G (⋂ p ∈ J,S p)) ∧
    ∃ P : GC10Data F (↥a) (fun i => S i.val) (ContMDiff I 𝓘(ℝ,ℝ) ∞),
      (∀ i : P.labels, tsupport (P.weight i.val) ⊆ S (P.index i).val) ∧
      (∀ y ∈ F, ∑ p ∈ P.labels, P.weight p y = 1) ∧
      (∀ (p : F), p ∈ a → p.val ∉ U → MapsTo (prZero1102 Φ) (S p) (S p)) ∧
      OriginalBoundaryIntersectionH1106 G F U Φ e S a

end SameCover

section ActualH
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SphereIntegration

private theorem capHAtlasClasses1106 {x : TargetSpectralPoint}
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

theorem actualCapSameCoverGeometryH1106
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (gphysical : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{u} d.disk n x.omega) :
    let W := actualGC01Data x d n hn
    let B := actualBoundary x d n hn
    let M := ActualAuxiliaryDouble x d n hn
    letI := W.atlas
    letI := (capHAtlasClasses1106 W).1
    letI := (capHAtlasClasses1106 W).2.1
    letI := (capHAtlasClasses1106 W).2.2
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
          SameChosenCoverWithGeometryH1106 D.metric F (fun p => ordinaryManifoldChart L₄ p.val) L U C'.toProduct := by
  dsimp only
  let W := actualGC01Data x d n hn
  let B := actualBoundary x d n hn
  let M := ActualAuxiliaryDouble x d n hn
  let := W.atlas
  let := (capHAtlasClasses1106 W).1
  let := (capHAtlasClasses1106 W).2.1
  let := (capHAtlasClasses1106 W).2.2
  let := actualBoundaryChartedSpace x d n hn
  let := actualBoundary_smoothAtlas x d n hn
  let := SourceCapFilledCompact.capFilled_compactSpace x d n hn
  let := SourceCapFilledHausdorff.capFilled_t2Space x d n
  let : CompactSpace B := isCompact_iff_compactSpace.mp (actualBoundary_closed x d n hn).isCompact
  obtain ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,selected⟩ :=
    actualCapSameCoverPrZero1104 x d n hn gphysical
  let D := buildGC02 DoubleModel BoundaryModel hd (some C) gphysical
  let F : Set M := range (inclusion B true)
  let U : Set M := range (actualInteriorInclusion x d n hn)
  let Φ := C'.toProduct
  let e := fun p : F => ordinaryManifoldChart L₄ p.val
  obtain ⟨S,a,balls,cover,inter,P,sub,unity,proj⟩ := selected
  have ueq : U = inclusion B true '' Bᶜ := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,fun h => h p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,Classical.not_not.mp hp⟩,rfl⟩
  have domain (q : M) (hq : q ∈ Φ.source) : (q ∈ F ↔ 0 ≤ (Φ q).2) ∧ (q ∈ U ↔ 0 < (Φ q).2) := by
    have h := signed_domain_criterion B C'.radius γ Φ tar hzero read inv q hq
    refine ⟨h.1,?_⟩
    rw [ueq]
    exact h.2
  have slab (p : F) (hp : p.val ∉ U) (q : M) (hq : q ∈ S p) :
      q ∈ Φ.source ∧ (Φ q).1 ∈ (chartAt (Coord 3) (Φ p.val).1).source :=
    ((win p).2.2.2.2 hp).1 ((balls p).2.2.2 (subset_closure hq))
  have geometry := originalBoundaryIntersectionH1106 D.metric D.metric_smooth D.metric_symm D.metric_pos
    C' hB pull F U domain e S a (fun p => (balls p).1) slab inter proj
  exact ⟨C,γ,hd,C',hB,hzero,rad,tar,read,inv,pull,phys,L₄,L,win,
    S,a,balls,cover,inter,P,sub,unity,proj,geometry⟩

#print axioms originalBoundaryIntersectionH1106
#print axioms actualCapSameCoverGeometryH1106
end ActualH
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open Lean Lean.Elab.Command in
elab "#exact_original_gc12_pair_h_owners" : command => do
  let env ← getEnv
  for (decl,owner) in #[
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12.actualCapSameCoverPrZero1104,
      `ActualGC12SameCoverPrZero1104),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12.fixedOriginalNormalFamily1106,
      `OriginalGC12NormalConnector1106),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.native_geodesic_signed_height,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeGeodesicSignedHeight),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06.normalPath_laws,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06UniformInterpolation),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.NativeGeo,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07IntrinsicGeodesic),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.native_ball_laws,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeBallLaws),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC04.buildGC04,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC04),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC03.spray_zero,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC03MetricSpray),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07.signed_domain_criterion,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07SignedDomainCriterion),
    (`KnotHolonomy.ContractRevision20261117.SourceForward0306.GC10Data.ofOrdinary,
      `KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC10)
  ] do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing pinned declaration {decl}"
    let src := env.header.modules[idx.toNat]!.module
    unless src == owner do throwError "Unexpected module owner for {decl}: {src}"
    logInfo m!"EXACT_GC12_PAIR_H_OWNER {decl} {owner}"

#exact_original_gc12_pair_h_owners
